/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Canvas
import PILean.Path.Morph
import PILean.Picture.Basic

/-!
# Between two drawings

A drawing is a list of items (`Item`): paths with their fill and their line. `tweens` pairs the
items of two drawings and gives for each pair a `Tween`: data from which `Tween.at` makes the shape
at each fraction of the change. The baked frames use `Tween.at`; a writer of an animated file reads
the data: the two outlines of a `Tween.shape` have the same commands (`PILean.Morph.Pair`), so
their `d` attributes, their colors and their widths can be interpolated as they are. The points of
a tween with a turn go on arcs, so a writer samples `Tween.at` for it.

## The pairs

* Items with one name are paired, then items of one kind (a fill, a line) in their order, then the
  others. An item without a partner takes the shape of the nearest item of the other drawing as it
  fades.
* For a formula (`Picture.MorphKind.formula`), the leaves of the two texts are paired: those that
  `keys` names (equal glyphs first), then those of the largest groups with the same source text,
  then those with the same glyph. Two outlines are the same glyph when one is the other moved and scaled
  (`Morph.similar?`). The leaves of the first formula without a partner fade out in the first half
  of the change, and those of the second fade in in the second half.

## Main definitions

* `Item`, `Look`, `Tween`, `Tween.at`.
* `tweens`: the tweens of a change. `between`: its shapes at a fraction.
* `written`: a drawing of which a fraction is written, stroke by stroke.

At 0 and at 1 a caller draws the two drawings themselves. Everything between them is an
illustration, like the outlines of `PILean.Path.Morph`.
-/

namespace PILean.Morph

open PILean Canvas Picture

/-! ### Items -/

/-- A piece of the text of a formula that an item is in: the piece itself or a group around it. -/
structure PartName where
  /-- The id (`TextPiece.id`). -/
  id : String
  /-- The tag. -/
  tag : Option String := none
  /-- The source text. -/
  text : Option String := none
  deriving BEq, Inhabited, Repr

/-- True if the name `n` of a part names the piece: by its id, its tag or its source text. -/
def PartName.matches (p : PartName) (n : String) : Bool :=
  p.id == n || p.tag == some n || p.text == some n

/-- A drawn thing: a path, or a group that is drawn as a whole. -/
structure Item where
  /-- The shape. -/
  shape : Shape
  /-- The name of its element, empty for none. -/
  name : String := ""
  /-- For a leaf of a text: the leaf and the groups around it, from the inside out. -/
  parts : List PartName := []
  /-- The width of the pen that writes a fill. -/
  pen : Float := 0.5
  deriving Inhabited

/-- How a path is painted. -/
structure Look where
  /-- The fill. -/
  fill : Option Fill := none
  /-- The line. -/
  line : Option Line := none
  /-- The opacity. -/
  opacity : Float := 1
  deriving Inhabited

/-- A color at an opacity. -/
def fade (c : Rgba) (o : Float) : Rgba :=
  { c with a := (c.a.toNat.toFloat * max 0 (min 1 o)).round.toUInt8 }

/-- The color at the fraction `t` of the way from `a` to `b`, each channel by itself in sRGB, as a
browser interpolates two colors. -/
def lerpColor (a b : Rgba) (t : Float) : Rgba :=
  let f := fun (x y : UInt8) =>
    (x.toNat.toFloat + t * (y.toNat.toFloat - x.toNat.toFloat)).round.toUInt8
  ⟨f a.r b.r, f a.g b.g, f a.b b.b, f a.a b.a⟩

/-- The number at the fraction `t` of the way from `a` to `b`. -/
def lerp (a b t : Float) : Float := a + t * (b - a)

/-- The fill at another opacity. -/
def fadeFill (o : Float) : Fill → Fill
  | .solid c => .solid (fade c o)
  | .paint p =>
    let stops := fun (ss : Array Raster.Stop) => ss.map fun s => { s with color := fade s.color o }
    match p with
    | .solid c => .paint (.solid (fade c o))
    | .linear a b ss => .paint (.linear a b (stops ss))
    | .radial c r ss => .paint (.radial c r (stops ss))

/-- The fill between two fills; `none` when they are gradients of two kinds, or with two numbers
of stops. A color is a gradient whose stops have that color. -/
def lerpFill? (a b : Fill) (t : Float) : Option Fill :=
  let color? : Fill → Option Rgba
    | .solid c => some c
    | .paint (.solid c) => some c
    | _ => none
  let flat := fun (c : Rgba) (ss : Array Raster.Stop) => ss.map fun s => { s with color := c }
  let stops := fun (xs ys : Array Raster.Stop) => xs.zipWith (fun x y =>
    ({ offset := lerp x.offset y.offset t, color := lerpColor x.color y.color t } : Raster.Stop)) ys
  let mix : Raster.Paint → Raster.Paint → Option Fill
    | .linear p q xs, .linear r s ys =>
      if xs.size == ys.size then some (.paint (.linear (p.lerp r t) (q.lerp s t) (stops xs ys)))
      else none
    | .radial c r xs, .radial d s ys =>
      if xs.size == ys.size then some (.paint (.radial (c.lerp d t) (lerp r s t) (stops xs ys)))
      else none
    | _, _ => none
  let like (c : Rgba) : Raster.Paint → Raster.Paint
    | .linear p q ss => .linear p q (flat c ss)
    | .radial p r ss => .radial p r (flat c ss)
    | p => p
  match color? a, color? b, a, b with
  | some c, some d, _, _ => some (.solid (lerpColor c d t))
  | some c, none, _, .paint q => mix (like c q) q
  | none, some d, .paint p, _ => mix p (like d p)
  | _, _, .paint p, .paint q => mix p q
  | _, _, _, _ => none

/-- The line between two lines: its color, its width, its dashes (a solid line is one without
gaps) and its miter limit; its caps and its joins change in the middle. -/
def lerpLine (a b : Line) (t : Float) : Line :=
  let solid := fun (ds : Array Float) =>
    (List.range ds.size).toArray.map fun i =>
      if i % 2 == 0 then ds[i]! + ds[i + 1]?.getD 0 else 0
  let dash :=
    if a.dash.size == b.dash.size then a.dash.zipWith (lerp · · t) b.dash
    else if a.dash.isEmpty then (solid b.dash).zipWith (lerp · · t) b.dash
    else if b.dash.isEmpty then a.dash.zipWith (lerp · · t) (solid a.dash)
    else if t < 0.5 then a.dash else b.dash
  { ink := lerpColor a.ink b.ink t, width := lerp a.width b.width t
    cap := if t < 0.5 then a.cap else b.cap
    join := if t < 0.5 then a.join else b.join
    dash, dashOffset := lerp a.dashOffset b.dashOffset t
    miterLimit := some (lerp (a.miterLimit.getD 4) (b.miterLimit.getD 4) t) }

/-- The look at the fraction `t` of the way from `a` to `b`: a fill or a line that only one of the
two has fades. -/
def Look.lerp (a b : Look) (t : Float) : Look where
  fill := match a.fill, b.fill with
    | some f, some g => (lerpFill? f g t).orElse fun _ => some (if t < 0.5 then f else g)
    | some f, none => some (fadeFill (1 - t) f)
    | none, some g => some (fadeFill t g)
    | none, none => none
  line := match a.line, b.line with
    | some l, some m => some (lerpLine l m t)
    | some l, none => some { l with ink := fade l.ink (1 - t) }
    | none, some m => some { m with ink := fade m.ink t }
    | none, none => none
  opacity := Morph.lerp a.opacity b.opacity t

/-! ### Tweens -/

/-- What is drawn for an item, or for two items, between two drawings. -/
inductive Tween where
  /-- A path whose outline goes from `pair.src` to `pair.dst` and whose look goes from `src` to
  `dst`. The points go on arcs of `turn` of a full turn (`Pair.at`), or, with `carried`, the
  center of the outline does and the outline does not turn (`Pair.carriedAt`). -/
  | shape (pair : Pair) (src dst : Look) (turn : Turn := 0) (carried : Bool := false)
  /-- Two groups that are clipped to outlines: the outline goes from `pair.src` to `pair.dst`, and
  in it `src` fades out as `dst` fades in. -/
  | window (pair : Pair) (src dst : Array Shape) (turn : Turn := 0)
  /-- A shape that fades in (`enters`) or out, in the part of the change from `start` to `stop`.
  Its box is `own`; it comes from the box `other`, or goes to it, on an arc of `turn` of a full
  turn. -/
  | carry (shape : Shape) (enters : Bool) (own other : Box) (start stop : Rat) (turn : Turn := 0)
  /-- Tweens drawn together at an opacity that goes from `src` to `dst`. -/
  | group (src dst : Float) (children : Array Tween)
  deriving Inhabited

/-- The map of the box `own` to the box at the fraction `t` of the way to `other`; the center goes
along an arc (`arcPoint`). A side of length zero is not stretched. -/
def boxMap (own other : Box) (p : Rat) (turn : Turn) : Affine :=
  let t := arcPoint.toFloat p
  let ratio := fun (a b : Float) => if a > 1e-6 then lerp 1 (b / a) t else 1
  let center := fun (b : Box) => (⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩ : Point)
  let c := center own
  let d := arcPoint p turn c (center other)
  let sx := ratio own.width other.width
  let sy := ratio own.height other.height
  { a := sx, d := sy, e := d.x - sx * c.x, f := d.y - sy * c.y }

/-- The shape of the tween at the fraction `p` of the change. -/
partial def Tween.at (p : Rat) : Tween → Shape
  | .shape pair src dst turn carried =>
    let look := src.lerp dst (arcPoint.toFloat p)
    let o := if carried then pair.carriedAt p turn else pair.at p turn
    .path o look.fill look.line look.opacity pair.rule
  | .window pair src dst turn =>
    let t := arcPoint.toFloat p
    .group #[.group src {} (1 - t), .group dst {} t] {} 1 (some (pair.at p turn)) pair.rule
  | .carry s enters own other start stop turn =>
    let q := if stop ≤ start then 1 else max 0 (min 1 ((p - start) / (stop - start)))
    -- an entering shape moves backward from its own place, so its arc is turned the other way
    if enters then .group #[s] (boxMap own other (1 - p) (-turn)) (arcPoint.toFloat q)
    else .group #[s] (boxMap own other p turn) (1 - arcPoint.toFloat q)
  | .group src dst children =>
    .group (children.map (Tween.at p)) {} (lerp src dst (arcPoint.toFloat p))

/-! ### The items of a shape -/

/-- The box of the outlines of a shape, without the widths of its lines. -/
partial def shapeBox : Shape → Option Box
  | .path p .. => p.bounds
  | .text _ at_ .. => some (Box.ofPoint at_)
  | .tagged _ c => shapeBox c
  | .group cs m _ clip _ =>
    let inner := match clip with
      | some c => c.bounds
      | none => boxOf cs
    inner.bind fun b => Box.ofPoints #[m.apply ⟨b.x0, b.y0⟩, m.apply ⟨b.x1, b.y0⟩,
      m.apply ⟨b.x1, b.y1⟩, m.apply ⟨b.x0, b.y1⟩]
where
  /-- The box of several shapes. -/
  boxOf (cs : Array Shape) : Option Box := cs.foldl (init := none) fun acc c =>
    match acc, shapeBox c with
    | some a, some b => some (a.union b)
    | a, none => a
    | none, b => b

/-- The box of the items. -/
def itemsBox (is : Array Item) : Option Box := shapeBox.boxOf (is.map (·.shape))

/-- The items of a shape under the map `m` at the opacity `o`: its paths, and its clipped groups as
wholes. The opacity of a group is given to each of its items. -/
partial def itemsOf (it : Item) (m : Affine := {}) (o : Float := 1) : Array Item :=
  match it.shape with
  | .path p fill line op rule =>
    -- the width of a line and the lengths of its dashes are those of the page
    let k := m.maxScale
    let line := if m == {} then line else line.map fun l =>
      { l with width := k * l.width, dash := l.dash.map (k * ·), dashOffset := k * l.dashOffset }
    let fill := if m == {} then fill else fill.map fun f => match f with
      | .paint (.linear a b ss) => .paint (.linear (m.apply a) (m.apply b) ss)
      | .paint (.radial c r ss) => .paint (.radial (m.apply c) (k * r) ss)
      | f => f
    #[{ it with shape := .path (if m == {} then p else p.transform m) fill line (op * o) rule }]
  | .tagged _ c => itemsOf { it with shape := c } m o
  | .group cs t op none _ =>
    cs.flatMap fun c => itemsOf { it with shape := c } (m.comp t) (o * op)
  | .group cs t op (some clip) rule =>
    #[{ it with shape := .group cs (m.comp t) (o * op) (some clip) rule }]
  | s => #[{ it with shape := if m == {} && o == 1 then s else .group #[s] m o }]

/-! ### Two items -/

/-- True if the item has a fill, and true if it has a line. -/
def Item.kind (i : Item) : Bool × Bool :=
  match i.shape with
  | .path _ fill line .. => (fill.isSome, line.isSome)
  | _ => (false, false)

/-- The box of the item. -/
def Item.box (i : Item) : Box := (shapeBox i.shape).getD ⟨0, 0, 0, 0⟩

/-- The tween of a shape that fades out as it goes to the box `other`, and of one that fades in as
it comes from there. -/
def carryPair (a b : Item) (turn : Turn) : Array Tween :=
  #[.carry a.shape false a.box b.box 0 1 turn, .carry b.shape true b.box a.box 0 1 turn]

/-- The tweens of two items: the shape between the two when they are paths, the clip between the
two when they are clipped groups, and else the one fading into the other. `ghost` says which of
the two is only the shape that the other takes or leaves, and is not seen itself. `carried` is
that of `Tween.shape`. -/
def pairTweens (turn : Turn) (a b : Item) (ghostA ghostB carried : Bool := false) :
    Array Tween :=
  let single := if ghostA then #[.carry b.shape true b.box a.box 0 1 turn]
    else if ghostB then #[.carry a.shape false a.box b.box 0 1 turn]
    else carryPair a b turn
  match a.shape, b.shape with
  | .path p f l o r, .path q g m u s =>
    match match? ⟨p, f.isSome, r⟩ ⟨q, g.isSome, s⟩ with
    | none => single
    | some pair =>
      let src : Look := ⟨f, l, o⟩
      let dst : Look := ⟨g, m, u⟩
      if ghostA then #[.shape pair { dst with opacity := 0 } dst turn carried]
      else if ghostB then #[.shape pair src { src with opacity := 0 } turn carried]
      else match f, g with
        | some x, some y =>
          if (lerpFill? x y 0).isSome then #[.shape pair src dst turn carried]
          else
            -- two gradients that have no gradient between them: the one fades over the other
            #[.shape pair { src with line := none } ⟨none, none, o⟩ turn carried,
              .shape pair ⟨none, l, o⟩ dst turn carried]
        | _, _ => #[.shape pair src dst turn carried]
  | .group xs mx o (some c) r, .group ys my u (some d) s =>
    if ghostA || ghostB then single
    else match match? ⟨c.transform mx, true, r⟩ ⟨d.transform my, true, s⟩ with
      | some pair =>
        #[.window pair #[.group xs mx o] #[.group ys my u] turn]
      | none => single
  | _, _ => single

/-! ### Pairs of items -/

/-- The square of the distance of the centers of two items. -/
def Item.apart (a b : Item) : Float :=
  let (p, q) := (a.box, b.box)
  dist2 ⟨(p.x0 + p.x1) / 2, (p.y0 + p.y1) / 2⟩ ⟨(q.x0 + q.x1) / 2, (q.y0 + q.y1) / 2⟩

/-- The pairs of the items of two drawings: by name, then by kind, in order. The items of the
longer list that have no partner are left out. -/
def pairs (as bs : Array Item) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut left := (List.range as.size).toArray
  let mut right := (List.range bs.size).toArray
  -- by name and kind, by name, by kind, and then the others
  let same : List (Item → Item → Bool) :=
    [fun a b => !a.name.isEmpty && a.name == b.name && a.kind == b.kind,
     fun a b => !a.name.isEmpty && a.name == b.name,
     fun a b => a.kind == b.kind,
     fun _ _ => true]
  for eq in same do
    for i in left do
      let some j := right.find? fun j => eq as[i]! bs[j]! | continue
      out := out.push (i, j)
      left := left.filter (· != i)
      right := right.filter (· != j)
  return out

/-- The index of the item of `is` that is nearest to `a`, first among those of its kind. -/
def nearest? (a : Item) (is : Array Item) : Option Nat :=
  let pick := fun (ks : List Nat) => ks.foldl (init := (none : Option Nat)) fun acc k =>
    match acc with
    | some l => if a.apart is[k]! < a.apart is[l]! then some k else acc
    | none => some k
  let all := List.range is.size
  (pick (all.filter fun k => is[k]!.kind == a.kind)).or (pick all)

/-- The tweens of two lists of items, in an order that keeps the order of each list as far as the
pairs allow. `one` gives the tweens of a pair (`pairTweens`). -/
def listTweens (as bs : Array Item)
    (one : Item → Item → Bool → Bool → Array Tween) : Array Tween := Id.run do
  let ps := pairs as bs
  let mut keyed : Array (Float × Array Tween) := #[]
  let place := fun (i n : Nat) => (i.toFloat + 0.5) / (max n 1).toFloat
  for (i, j) in ps do
    keyed := keyed.push (place i as.size + place j bs.size, one as[i]! bs[j]! false false)
  let alone := fun (a : Item) (enters : Bool) => #[Tween.carry a.shape enters a.box a.box 0 1]
  for i in [0:as.size] do
    if ps.all (·.1 != i) then
      keyed := keyed.push (2 * place i as.size, match nearest? as[i]! bs with
        | some j => one as[i]! bs[j]! false true
        | none => alone as[i]! false)
  for j in [0:bs.size] do
    if ps.all (·.2 != j) then
      keyed := keyed.push (2 * place j bs.size, match nearest? bs[j]! as with
        | some i => one as[i]! bs[j]! true false
        | none => alone bs[j]! true)
  let sorted := keyed.zipIdx.qsort fun x y => x.1.1 < y.1.1 || (x.1.1 == y.1.1 && x.2 < y.2)
  return sorted.flatMap (·.1.2)

/-! ### Formulas -/

/-- The outline of the item when it is a path. -/
def Item.outline? (i : Item) : Option Outline :=
  match i.shape with
  | .path p .. => some p
  | _ => none

/-- True if the two items have the same outline, moved and scaled. -/
def Item.like (a b : Item) : Bool :=
  match a.outline?, b.outline? with
  | some p, some q => a.kind == b.kind && (similar? p q 0.02).isSome
  | _, _ => false

/-- The groups of the leaves `is`, and the leaves themselves, each with its name and the indices of
its leaves in order, a larger group first. -/
def groupsOf (is : Array Item) : Array (PartName × Array Nat) := Id.run do
  let mut out : Array (PartName × Array Nat) := #[]
  for i in [0:is.size] do
    for n in is[i]!.parts do
      match out.findIdx? fun g => g.1.id == n.id with
      | some k => out := out.modify k fun g => (g.1, g.2.push i)
      | none => out := out.push (n, #[i])
  return (out.zipIdx.qsort fun x y =>
    x.1.2.size > y.1.2.size || (x.1.2.size == y.1.2.size && x.2 < y.2)).map (·.1)

/-- The tweens of two formulas (see the module docstring). -/
def formulaTweens (keys : List (String × String)) (turn : Turn) (as bs : Array Item) :
    Array Tween := Id.run do
  let ga := groupsOf as
  let gb := groupsOf bs
  let mut usedA := Array.replicate as.size false
  let mut usedB := Array.replicate bs.size false
  -- the tweens, each with the place of its item in the second formula
  let mut out : Array (Float × Array Tween) := #[]
  let one := fun (a b : Item) => pairTweens turn a b (carried := true)
  let place := fun (i n : Nat) => (i.toFloat + 0.5) / (max n 1).toFloat
  for (x, y) in keys do
    let free := fun (used : Array Bool) (gs : Array (PartName × Array Nat)) (n : String) =>
      gs.find? fun g => g.1.matches n && g.2.all fun i => !used[i]!
    if let (some (_, is), some (_, js)) := (free usedA ga x, free usedB gb y) then
      -- first the leaves with one glyph, then the others in order; the rest fades
      for eq in [Item.like, fun _ _ => true] do
        for j in js do
          if usedB[j]! then continue
          let some i := is.find? fun i => !usedA[i]! && eq as[i]! bs[j]! | continue
          out := out.push (place j bs.size, one as[i]! bs[j]!)
          usedA := usedA.set! i true
          usedB := usedB.set! j true
  -- the largest groups with the same source text and the same glyphs
  for (n, js) in gb do
    if n.text.isNone && js.size > 1 || js.any (usedB[·]!) then continue
    let some (_, is) := ga.find? fun (m, is) => (js.size == 1 || m.text == n.text) &&
      is.size == js.size && is.all (!usedA[·]!) &&
      (is.zip js).all fun (i, j) => as[i]!.like bs[j]!
      | continue
    for (i, j) in is.zip js do
      out := out.push (place j bs.size, one as[i]! bs[j]!)
      usedA := usedA.set! i true
      usedB := usedB.set! j true
  -- the rules of fractions and of roots have no source text: they are stretched
  let rule := fun (i : Item) => ((i.parts.head?.map (·.text)).getD none).isNone &&
    ((i.outline?.map fun o => o.cmds.size ≤ 6 && o.cmds.all fun c =>
      !(c matches .cubic .. | .quad ..)).getD false)
  for j in [0:bs.size] do
    if usedB[j]! || !rule bs[j]! then continue
    let some i := (List.range as.size).find? fun i => !usedA[i]! && rule as[i]! | continue
    out := out.push (place j bs.size, one as[i]! bs[j]!)
    usedA := usedA.set! i true
    usedB := usedB.set! j true
  for i in [0:as.size] do
    if !usedA[i]! then
      let a := as[i]!
      out := out.push (place i as.size, #[.carry a.shape false a.box a.box 0 (1 / 2)])
  for j in [0:bs.size] do
    if !usedB[j]! then
      out := out.push (place j bs.size, #[.carry bs[j]!.shape true bs[j]!.box bs[j]!.box (1 / 2) 1])
  let sorted := out.zipIdx.qsort fun x y => x.1.1 < y.1.1 || (x.1.1 == y.1.1 && x.2 < y.2)
  return sorted.flatMap (·.1.2)

/-! ### The change of a drawing -/

/-- The shape of the items without a group that holds them all, with the opacity of that group. -/
partial def peel (is : Array Item) (o : Float := 1) : Array Item × Float :=
  match is with
  | #[it] => match it.shape with
    | .group cs m op none _ =>
      if m == {} then peel (cs.map fun c => { it with shape := c }) (o * op) else (is, o)
    | _ => (is, o)
  | _ => (is, o)

/-- The tweens of the change `how` of the drawing `as` into the drawing `bs`. -/
def tweens (how : Morphing) (as bs : Array Item) : Array Tween :=
  let whole := fun (is : Array Item) => ({ shape := .group (is.map (·.shape)) } : Item)
  match how.kind with
  | .fade =>
    if as.isEmpty || bs.isEmpty then listTweens as bs fun a b _ _ => carryPair a b how.turn
    else carryPair (whole as) (whole bs) how.turn
  | kind =>
    -- an opacity of the whole of a drawing stays an opacity of the whole
    let (as, o) := peel as
    let (bs, u) := peel bs
    let as := as.flatMap itemsOf
    let bs := bs.flatMap itemsOf
    let ts := match kind with
      | .formula keys => formulaTweens keys how.turn as bs
      | .pieces => listTweens as bs fun a b ghostA ghostB =>
        if ghostA then #[.carry b.shape true b.box a.box 0 1 how.turn]
        else if ghostB then #[.carry a.shape false a.box b.box 0 1 how.turn]
        else carryPair a b how.turn
      | _ => listTweens as bs (pairTweens how.turn · · · ·)
    if o == 1 && u == 1 then ts else #[.group o u ts]

/-- The shapes at the fraction `p` of the change `how` of the drawing `as` into the drawing `bs`:
the shapes of `as` at 0 and those of `bs` at 1. -/
def between (how : Morphing) (as bs : Array Item) (p : Rat) : Array Shape :=
  if p == 0 then as.map (·.shape)
  else if p == 1 then bs.map (·.shape)
  else (tweens how as bs).map (Tween.at p)

/-! ### Writing -/

/-- The outline from its start to the fraction `t` of its length. Its contours are drawn one after
the other. -/
def drawnPart (o : Outline) (t : Float) : Outline := Id.run do
  if t ≥ 1 then return o
  let ss := Curve.subs o
  let total := ss.foldl (fun acc s => acc + s.length) 0
  let mut left := t * total
  let mut out : Array Curve.Sub := #[]
  for s in ss do
    if !(left > 0) then break
    let l := s.length
    out := out.push (if l ≤ left then s else s.cut 0 left)
    left := left - l
  return Curve.ofSubs out

/-- An item of which the fraction `q` is written: the border of a fill is drawn in the first half,
and in the second half the fill comes as the border goes; a line is drawn from its start to its
end. -/
def writtenItem (i : Item) (q : Rat) : Array Shape :=
  let t := arcPoint.toFloat q
  if q ≤ 0 then #[]
  else if q ≥ 1 then #[i.shape]
  else match i.shape with
    | .path p (some fill) line o rule =>
      let ink := match fill with
        | .solid c | .paint (.solid c) => c
        | .paint (.linear _ _ ss) | .paint (.radial _ _ ss) => (ss[0]?.map (·.color)).getD default
      let border := fun (w : Float) =>
        line.getD { ink, width := w * i.pen, cap := "round", join := "round" }
      if t < 0.5 then #[.path (drawnPart p (2 * t)) none (some (border 1)) o]
      else #[.path p (some (fadeFill (2 * t - 1) fill)) (some (border (2 - 2 * t))) o rule]
    | .path p none line o rule => #[.path (drawnPart p t) none line o rule]
    | s => #[.group #[s] {} t]

/-- True if the two outlines have the same pieces, whatever commands write them. -/
def samePieces (p q : Outline) : Bool :=
  let (xs, ys) := (Curve.subs p, Curve.subs q)
  xs.size == ys.size && (xs.zip ys).all fun (x, y) =>
    x.closed == y.closed && x.pieces.size == y.pieces.size &&
      (x.pieces.zip y.pieces).all fun (a, b) =>
        a.pts.size == b.pts.size && (a.pts.zip b.pts).all fun (u, v) => (u - v).norm < 1e-6

/-- The items with a fill and the line around it, which follow each other, as one item. -/
def joinBorders (is : Array Item) : Array Item :=
  is.foldl (init := #[]) fun acc i =>
    match acc.back?.map (·.shape), i.shape with
    | some (.path p (some f) none o r), .path q none (some l) u _ =>
      if o == u && samePieces p q then
        acc.pop.push { i with shape := .path p (some f) (some l) o r }
      else acc.push i
    | _, _ => acc.push i

/-- The drawing of which the fraction `p` is written: its items one after the other, each starting
before the one before it has ended. A path with several contours that are not holes of each other,
as a text of an engine without pieces is, is written contour by contour. -/
def written (is : Array Item) (p : Rat) : Array Shape :=
  if p ≤ 0 then #[]
  else if p ≥ 1 then is.map (·.shape)
  else
    let is := joinBorders (is.flatMap itemsOf)
    let n := is.size
    let lag : Rat := min (4 / ((n : Rat) + 1)) (1 / 5)
    let total : Rat := 1 + ((n : Rat) - 1) * lag
    is.zipIdx.flatMap fun (i, k) => writtenItem i (max 0 (min 1 (p * total - (k : Rat) * lag)))

end PILean.Morph
