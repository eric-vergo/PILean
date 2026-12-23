/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Canvas
import PILean.Path.Morph
import PILean.Picture.Basic
import PILean.Picture.TeXParts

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
* For a formula (`Picture.MorphKind.formula`), the leaves of the two texts are paired
  (`formulaPairs`): those that the keys name; then the most leaves that keep their order of
  reading, so that as much as possible stays where it is; then, for terms that change their place,
  the largest groups with one source text and the leaves with one glyph, each with the nearest one.
  Two outlines are the same glyph when one is the other moved and scaled (`Morph.similar?`). The
  leaves of the first formula without a partner fade out in the first half of the change, and those
  of the second fade in in the second half. In a cancellation (`x + 3 - 3 = 7 - 3` to `x = 7 - 3`)
  the canceled terms fade and the others stay in order.
* A dashed line starts its dashes where its own outline starts them (`lineTweens`).

## Main definitions

* `Item`, `Look`, `Tween`, `Tween.at`.
* `tweens`: the tweens of a change. `tweensOf`: the same, with the matchings that are known.
  `between`: its shapes at a fraction.
* `formulaPairs`, `keyFaults`: the pairs of the leaves of two formulas, and what is wrong with the
  keys.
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
  /-- The number of the piece among those with its source text, from 1 in reading order. -/
  occurrence : Nat := 0
  deriving BEq, Inhabited, Repr

/-- True if the name `n` of a part names the piece: by its id, by its tag, or by its source text,
where spaces do not count. A name with a number (`3#2`) is that occurrence of the text, the first
one for 1, and a name without a number is every occurrence. -/
def PartName.matches (p : PartName) (n : String) : Bool :=
  p.id == n || p.tag == some n ||
    match readPart n, p.text with
    | .source ts k, some text => tokens text == ts && (k.getD p.occurrence) == p.occurrence
    | _, _ => false

/-- A drawn thing: a path, or a group that is drawn as a whole. -/
structure Item where
  /-- The shape. -/
  shape : Shape
  /-- The name of its element, empty for none. -/
  name : String := ""
  /-- For a leaf of a text: the leaf and the groups around it, from the inside out. -/
  parts : List PartName := []
  /-- For a leaf of a text: its place in the order of reading. -/
  index : Nat := 0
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
      { l with width := k * l.width, dash := l.dash.map (k * ·), dashOffset := k * l.dashOffset
               part := l.part.map fun p => { p with whole := p.whole.transform m } }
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

/-- The tweens of the lines `a` and `b` on the outlines `p` and `q`, whose points go as `pair` says,
with the opacities `o` and `u`. The dashes of a line start where its outline starts, and a pair has
other starts, so a dashed line goes on the pair with the starts of its own outline
(`Pair.startedAs`). When both lines are dashed and their dashes do not go to each other on one
outline, the one fades into the other. -/
def lineTweens (pair : Pair) (p q : Outline) (a b : Option Line) (o u : Float) (turn : Turn)
    (carried : Bool) : Array Tween :=
  let look := fun (l : Option Line) (o : Float) => (⟨none, l, o⟩ : Look)
  let dashed := fun (l : Option Line) => l.any fun l => !l.dash.isEmpty
  match dashed a, dashed b with
  | false, false => #[.shape pair (look a o) (look b u) turn carried]
  | true, false => #[.shape (pair.startedAs p true) (look a o) (look b u) turn carried]
  | false, true => #[.shape (pair.startedAs q false) (look a o) (look b u) turn carried]
  | true, true =>
    let first := pair.startedAs p true
    let second := pair.startedAs q false
    let size := fun (l : Option Line) => (l.map (·.dash.size)).getD 0
    if first == second && size a == size b then #[.shape first (look a o) (look b u) turn carried]
    else
      -- each line keeps its own dashes, caps and joins, and has the width and the ink between
      let with_ := fun (l m : Option Line) => l.bind fun l => m.map fun m =>
        { l with ink := m.ink, width := m.width, miterLimit := m.miterLimit }
      #[.shape first (look a o) (look (with_ a b) 0) turn carried,
        .shape second (look (with_ b a) 0) (look b u) turn carried]

/-- The tweens of two paths, in the looks `src` and `dst`; `none` when their outlines have no
matching. The fill and the line go together, but for a line that is matched by itself
(`Pair.fillOnly`), for dashes, and for two gradients that have no gradient between them. -/
def pathTweens (p q : Outline) (r s : Raster.FillRule) (src dst : Look) (turn : Turn)
    (carried : Bool) : Matching (Option (Array Tween)) := do
  let dashed := (src.line.any fun l => !l.dash.isEmpty) || dst.line.any fun l => !l.dash.isEmpty
  let some pair ← matched?
    { outline := p, filled := src.fill.isSome, rule := r, cutAtStart := dashed }
    { outline := q, filled := dst.fill.isSome, rule := s, cutAtStart := dashed } | return none
  let lined := src.line.isSome || dst.line.isSome
  let mixed := match src.fill, dst.fill with
    | some x, some y => (lerpFill? x y 0).isSome
    | _, _ => true
  if mixed && !(lined && (dashed || pair.fillOnly)) then
    return some #[.shape pair src dst turn carried]
  -- the parts are drawn at full opacity in a group with the opacity of the path
  let fills : Array Tween := match src.fill, dst.fill with
    | none, none => #[]
    | f, g =>
      if mixed then #[.shape pair ⟨f, none, 1⟩ ⟨g, none, 1⟩ turn carried]
      else #[.shape pair ⟨f, none, 1⟩ ⟨none, none, 1⟩ turn carried,
        .shape pair ⟨none, none, 1⟩ ⟨g, none, 1⟩ turn carried]
  let lines ← if !lined then pure #[] else do
    let own ← if !pair.fillOnly then pure (some pair) else
      matched? { outline := p, filled := false, cutAtStart := dashed }
        { outline := q, filled := false, cutAtStart := dashed }
    pure <| match own with
      | some m => lineTweens m p q src.line dst.line 1 1 turn carried
      | none => #[]
  let all := fills ++ lines
  return some (if src.opacity == 1 && dst.opacity == 1 then all
    else #[.group src.opacity dst.opacity all])

/-- The tweens of two items: the shape between the two when they are paths, the clip between the
two when they are clipped groups, and else the one fading into the other. `ghostA` and `ghostB` say
which of the two is only the shape that the other takes or leaves, and is not seen itself.
`carried` is that of `Tween.shape`. -/
def pairTweens (turn : Turn) (a b : Item) (ghostA ghostB carried : Bool := false) :
    Matching (Array Tween) := do
  let single := if ghostA then #[.carry b.shape true b.box a.box 0 1 turn]
    else if ghostB then #[.carry a.shape false a.box b.box 0 1 turn]
    else carryPair a b turn
  match a.shape, b.shape with
  | .path p f l o r, .path q g m u s =>
    -- a line between two lines is no part of either of them
    let src : Look := ⟨f, l.map ({ · with part := none }), o⟩
    let dst : Look := ⟨g, m.map ({ · with part := none }), u⟩
    let (src, dst) := if ghostA then ({ dst with opacity := 0 }, dst)
      else if ghostB then (src, { src with opacity := 0 }) else (src, dst)
    return (← pathTweens p q r s src dst turn carried).getD single
  | .group xs mx o (some c) r, .group ys my u (some d) s =>
    if ghostA || ghostB then return single
    match ← matched? { outline := c.transform mx, rule := r }
        { outline := d.transform my, rule := s } with
    | some pair => return #[.window pair #[.group xs mx o] #[.group ys my u] turn]
    | none => return single
  | _, _ => return single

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
    (one : Item → Item → Bool → Bool → Matching (Array Tween)) : Matching (Array Tween) := do
  let ps := pairs as bs
  let mut keyed : Array (Float × Array Tween) := #[]
  let place := fun (i n : Nat) => (i.toFloat + 0.5) / (max n 1).toFloat
  for (i, j) in ps do
    keyed := keyed.push (place i as.size + place j bs.size, ← one as[i]! bs[j]! false false)
  let alone := fun (a : Item) (enters : Bool) => #[Tween.carry a.shape enters a.box a.box 0 1]
  for i in [0:as.size] do
    if ps.all (·.1 != i) then
      let ts ← match nearest? as[i]! bs with
        | some j => one as[i]! bs[j]! false true
        | none => pure (alone as[i]! false)
      keyed := keyed.push (2 * place i as.size, ts)
  for j in [0:bs.size] do
    if ps.all (·.2 != j) then
      let ts ← match nearest? bs[j]! as with
        | some i => one as[i]! bs[j]! true false
        | none => pure (alone bs[j]! true)
      keyed := keyed.push (2 * place j bs.size, ts)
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

/-- True if the item is the bar of a fraction or of a root: it has no source text, and its outline
is a few lines. -/
def Item.isRule (i : Item) : Bool :=
  ((i.parts.head?.map (·.text)).getD none).isNone &&
    ((i.outline?.map fun o => o.cmds.size ≤ 6 && o.cmds.all fun c =>
      !(c matches .cubic .. | .quad ..)).getD false)

/-- A number for the glyph of each item: two items have one number when one outline is the other
moved and scaled (`Item.like`). The bars of fractions and of roots have the number 0. -/
def glyphNumbers (is : Array Item) : Array Nat := Id.run do
  let mut seen : Array Item := #[]
  let mut out : Array Nat := #[]
  for i in is do
    if i.isRule then out := out.push 0
    else match seen.findIdx? (·.like i) with
      | some k => out := out.push (k + 1)
      | none =>
        seen := seen.push i
        out := out.push seen.size
  return out

/-- The symbols of relations: they keep the two sides of a formula apart. -/
def relations : List (List Token) :=
  ["=", "<", ">", "\\le", "\\leq", "\\ge", "\\geq", "\\ne", "\\neq", "\\to", "\\mapsto",
    "\\equiv", "\\approx", "\\sim", "\\simeq", "\\cong", "\\in", "\\subset", "\\subseteq",
    "\\implies", "\\iff", "\\Rightarrow", "\\rightarrow", ":"].map tokens

/-- The signs that mean nothing by themselves: one that is left alone does not go to the other side
of a relation. -/
def signs : List (List Token) :=
  ["+", "-", "\\pm", "\\mp", "\\cdot", "\\times", "\\div", "/", "*", "(", ")", "[", "]", "|",
    ",", ".", ";", "!"].map tokens ++ relations

/-- What the matching of formulas reads of one of them. -/
structure Reading where
  /-- The leaves, in the order of reading. -/
  leaves : Array Item
  /-- The number of the glyph of each leaf. -/
  glyphs : Array Nat
  /-- The groups and the leaves, a larger one first: the name, the tokens of the source text and
  the leaves. -/
  groups : Array (PartName × List Token × Array Nat)
  /-- The box of the leaves. -/
  box : Box
  deriving Inhabited

/-- The readings of two formulas. -/
def readings (as bs : Array Item) : Reading × Reading :=
  let glyphs := glyphNumbers (as ++ bs)
  let read := fun (is : Array Item) (glyphs : Array Nat) =>
    { leaves := is, glyphs, box := (itemsBox is).getD ⟨0, 0, 1, 1⟩
      groups := (groupsOf is).map fun (n, js) => (n, (n.text.map tokens).getD [], js) }
  (read as (glyphs.extract 0 as.size), read bs (glyphs.extract as.size glyphs.size))

/-- The distance of the centers of two sets of leaves, as a part of the width of the formulas. -/
def movement (a b : Reading) (is js : Array Nat) : Float :=
  let center := fun (r : Reading) (is : Array Nat) =>
    let b := (itemsBox (is.map (r.leaves[·]!))).getD ⟨0, 0, 0, 0⟩
    (⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩ : Point)
  let size := max 1e-9 (max (max a.box.width b.box.width) (max a.box.height b.box.height))
  (center a is - center b js).norm / size

/-- The pairs of leaves that the keys give, and what is wrong with the keys: a key pairs the parts
that its two names name, those that are nearest to each other first, and in two parts the leaves
with one glyph first, then the others in order. A key whose name is no part of its formula, or only
parts that another key has, is a fault. -/
def keyPairs (keys : List (String × String)) (a b : Reading) :
    Array (Nat × Nat) × List String := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut faults : List String := []
  for (x, y) in keys do
    let named := fun (r : Reading) (n : String) => r.groups.filter fun g => g.1.matches n
    let xs := (named a x).filter fun g => g.2.2.all fun i => out.all (·.1 != i)
    let ys := (named b y).filter fun g => g.2.2.all fun j => out.all (·.2 != j)
    let fault := fun (r : Reading) (n which : String) =>
      if (named r n).isEmpty then
        s!"the {which} formula of a matching morph has no part {n}, which a key names"
      else s!"the part {n} of the {which} formula of a matching morph is in two keys"
    if xs.isEmpty then faults := faults ++ [fault a x "first"]
    if ys.isEmpty then faults := faults ++ [fault b y "second"]
    for (k, l) in assign xs.size ys.size fun k l => movement a b xs[k]!.2.2 ys[l]!.2.2 do
      let (is, js) := (xs[k]!.2.2, ys[l]!.2.2)
      for same in [true, false] do
        for j in js do
          if out.any (·.2 == j) then continue
          let some i := is.find? fun i => out.all (·.1 != i) &&
            (!same || a.glyphs[i]! == b.glyphs[j]!) | continue
          out := out.push (i, j)
  return (out, faults)

/-- For each leaf of `a` in a group that `b` has too, with the same source text and the same glyphs:
the source text of the largest such group, the place of the leaf in it and the number of the group.
Such a leaf goes only with its whole group. `free` says which leaves of the two are not paired
yet. -/
def anchors (a b : Reading) (freeA freeB : Nat → Bool) :
    Array (Option (List Token × Nat × Nat)) := Id.run do
  let mut out := Array.replicate a.leaves.size none
  for ((_, ts, is), k) in a.groups.zipIdx do
    if ts.isEmpty || is.size < 2 || is.any (fun i => (out[i]!).isSome) || !is.all freeA then
      continue
    let glyphs := is.map (a.glyphs[·]!)
    if b.groups.any fun (_, us, js) => us == ts && js.size == is.size && js.all freeB &&
        js.map (b.glyphs[·]!) == glyphs then
      for (i, l) in is.zipIdx do out := out.set! i (some (ts, l, k))
  return out

/-- The pairs of the leaves `is` and `js` that keep their order and are the most: pairs that follow
each other in both lists count more, then pairs that move less. `worth` is the worth of a pair,
`none` for two leaves that are not one symbol, and `move` its movement. -/
def orderedPairs (is js : Array Nat) (worth : Nat → Nat → Option Float)
    (move : Nat → Nat → Float) : Array (Nat × Nat) := Id.run do
  let (n, m) := (is.size, js.size)
  let w := m + 1
  let slight := 0.05 / (max 1 (min n m)).toFloat
  -- the best sum for the first leaves of the two lists, and the best one that ends with their pair
  let mut best : Array Float := Array.replicate ((n + 1) * w) 0
  let mut last : Array Float := Array.replicate ((n + 1) * w) (-1)
  for i in [1:n + 1] do
    for j in [1:m + 1] do
      let mut most := max best[(i - 1) * w + j]! best[i * w + j - 1]!
      if let some v := worth is[i - 1]! js[j - 1]! then
        let before := (i - 1) * w + j - 1
        let v := v - slight * min 1 (move is[i - 1]! js[j - 1]!) +
          max best[before]! (if last[before]! ≥ 0 then last[before]! + 0.1 else 0)
        last := last.set! (i * w + j) v
        most := max most v
      best := best.set! (i * w + j) most
  let mut out : Array (Nat × Nat) := #[]
  let mut i := n
  let mut j := m
  -- true when the pair of `i` and `j` has to be taken: the pair after it counts it as its neighbor
  let mut must := false
  for _ in [0:n + m] do
    if i == 0 || j == 0 then break
    let here := i * w + j
    if must || (last[here]! ≥ 0 && last[here]! ≥ best[here]!) then
      out := out.push (is[i - 1]!, js[j - 1]!)
      let before := (i - 1) * w + j - 1
      must := last[before]! ≥ 0 && last[before]! + 0.1 ≥ best[before]!
      i := i - 1
      j := j - 1
    else if best[(i - 1) * w + j]! ≥ best[i * w + j - 1]! then i := i - 1
    else j := j - 1
  return out.reverse

/-- The pairs of the leaves of two formulas: those that the keys give; then the most leaves that
keep their order, the leaves of a group that both formulas have only together; then the groups and
the leaves that are left, the largest first and each with the nearest one. A sign that is left goes
to no other side of a relation. -/
def formulaPairs (keys : List (String × String)) (a b : Reading) : Array (Nat × Nat) := Id.run do
  let mut out := (keyPairs keys a b).1
  let freeIn := fun (out : Array (Nat × Nat)) (n : Nat) =>
    let used := out.foldl (init := Array.replicate n false) fun acc p => acc.set! p.1 true
    fun (i : Nat) => !(used[i]?.getD true)
  let flip := fun (out : Array (Nat × Nat)) => out.map fun (i, j) => (j, i)
  let freeA := freeIn out a.leaves.size
  let freeB := freeIn (flip out) b.leaves.size
  let (xs, ys) := (anchors a b freeA freeB, anchors b a freeB freeA)
  let is := (List.range a.leaves.size).toArray.filter freeA
  let js := (List.range b.leaves.size).toArray.filter freeB
  let texts := fun (r : Reading) => r.leaves.map fun i =>
    ((i.parts.head?.bind (·.text)).map tokens).getD []
  let (textA, textB) := (texts a, texts b)
  let centers := fun (r : Reading) => r.leaves.map fun i =>
    (⟨(i.box.x0 + i.box.x1) / 2, (i.box.y0 + i.box.y1) / 2⟩ : Point)
  let (ca, cb) := (centers a, centers b)
  let size := max 1e-9 (max a.box.width b.box.width)
  let place := fun (x : Option (List Token × Nat × Nat)) => x.map fun (ts, k, _) => (ts, k)
  let related := textA.map relations.contains
  let first := orderedPairs is js
    (fun i j => if a.glyphs[i]! == b.glyphs[j]! && place xs[i]! == place ys[j]! then
        some (if related[i]! then 2 else 1) else none)
    fun i j => (ca[i]! - cb[j]!).norm / size
  -- a group that is not paired as a whole is left for the next step
  for (i, j) in first do
    let whole : Bool := match xs[i]!, ys[j]! with
      | some (_, _, k), some (_, _, l) =>
        (first.filter fun (i', j') => (xs[i']!.map (·.2.2)) == some k &&
          (ys[j']!.map (·.2.2)) == some l).size == a.groups[k]!.2.2.size
      | _, _ => true
    if whole then out := out.push (i, j)
  -- the number of paired relations before a leaf
  let marks := out.filter fun (i, _) => related[i]!
  let sideA := fun (i : Nat) => (marks.filter (·.1 < i)).size
  let sideB := fun (j : Nat) => (marks.filter (·.2 < j)).size
  for (_, ts, js) in b.groups do
    let freeA := freeIn out a.leaves.size
    let freeB := freeIn (flip out) b.leaves.size
    if (ts.isEmpty && js.size > 1) || !js.all freeB then continue
    let glyphs := js.map (b.glyphs[·]!)
    let alike := fun (r : Reading) (free : Nat → Bool) => r.groups.filterMap fun (_, us, is) =>
      if is.size == js.size && (js.size == 1 || us == ts) && is.all free &&
        is.map (r.glyphs[·]!) == glyphs then some is else none
    let (gs, hs) := (alike a freeA, alike b freeB)
    let sign := js.size == 1 && glyphs != #[0] &&
      (textB[js[0]!]!.isEmpty || signs.contains textB[js[0]!]!)
    let cost := fun (k l : Nat) => movement a b gs[k]! hs[l]! +
      if sign && sideA gs[k]![0]! != sideB hs[l]![0]! then 1e9 else 0
    for (k, l) in assign gs.size hs.size cost do
      if cost k l < 1e8 then out := out ++ gs[k]!.zip hs[l]!
  return out

/-- The items of a formula in the order of reading. -/
def inOrder (is : Array Item) : Array Item :=
  (is.zipIdx.qsort fun x y => x.1.index < y.1.index || (x.1.index == y.1.index && x.2 < y.2)).map
    (·.1)

/-- The tweens of two formulas (see the module docstring). -/
def formulaTweens (keys : List (String × String)) (turn : Turn) (as bs : Array Item) :
    Matching (Array Tween) := do
  let (as, bs) := (inOrder as, inOrder bs)
  let (a, b) := readings as bs
  let pairs := formulaPairs keys a b
  -- the tweens, each with the place of its item in the second formula
  let mut out : Array (Float × Array Tween) := #[]
  let place := fun (i n : Nat) => (i.toFloat + 0.5) / (max n 1).toFloat
  for (i, j) in pairs do
    out := out.push (place j bs.size, ← pairTweens turn as[i]! bs[j]! (carried := true))
  for i in [0:as.size] do
    if pairs.all (·.1 != i) then
      let a := as[i]!
      out := out.push (place i as.size, #[.carry a.shape false a.box a.box 0 (1 / 2)])
  for j in [0:bs.size] do
    if pairs.all (·.2 != j) then
      let b := bs[j]!
      out := out.push (place j bs.size, #[.carry b.shape true b.box b.box (1 / 2) 1])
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

/-- The items of a drawing as a change reads them, and the opacity of the whole of it. -/
def itemsIn (is : Array Item) : Array Item × Float :=
  let (is, o) := peel is
  (is.flatMap itemsOf, o)

/-- The tweens of the change `how` of the drawing `as` into the drawing `bs`, with the matchings of
the outlines that are known (`matched?`). -/
def tweensOf (how : Morphing) (as bs : Array Item) : Matching (Array Tween) := do
  let whole := fun (is : Array Item) => ({ shape := .group (is.map (·.shape)) } : Item)
  match how.kind with
  | .fade =>
    if as.isEmpty || bs.isEmpty then
      listTweens as bs fun a b _ _ => pure (carryPair a b how.turn)
    else return carryPair (whole as) (whole bs) how.turn
  | kind =>
    -- an opacity of the whole of a drawing stays an opacity of the whole
    let (as, o) := itemsIn as
    let (bs, u) := itemsIn bs
    let ts ← match kind with
      | .formula keys => formulaTweens keys how.turn as bs
      | .pieces => listTweens as bs fun a b ghostA ghostB => pure <|
        if ghostA then #[.carry b.shape true b.box a.box 0 1 how.turn]
        else if ghostB then #[.carry a.shape false a.box b.box 0 1 how.turn]
        else carryPair a b how.turn
      | _ => listTweens as bs (pairTweens how.turn · · · ·)
    return if o == 1 && u == 1 then ts else #[.group o u ts]

/-- The tweens of the change `how` of the drawing `as` into the drawing `bs`. -/
def tweens (how : Morphing) (as bs : Array Item) : Array Tween :=
  (tweensOf how as bs).run' ({}, {})

/-- What is wrong with the keys of a change of formulas: `keyPairs`. Nothing for a change without
keys, and for texts of an engine that names no parts. -/
def keyFaults (how : Morphing) (as bs : Array Item) : List String :=
  match how.kind with
  | .formula (k :: ks) =>
    let (as, bs) := (inOrder (itemsIn as).1, inOrder (itemsIn bs).1)
    if as.all (·.parts.isEmpty) || bs.all (·.parts.isEmpty) then []
    else let (a, b) := readings as bs; (keyPairs (k :: ks) a b).2
  | _ => []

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

/-- The line `l` of the shape number `k` with the outline `o`, drawn up to the fraction `t` of its
length, with the note that it is that part. -/
def lineInPart (k : Nat) (o : Outline) (t : Float) (l : Line) : Line :=
  { l with part := some { sub := k, layer := 3, whole := o, hi := t, trimmed := true } }

/-- The item number `k` of a drawing, of which the fraction `q` is written: the border of a fill is
drawn in the first half, and in the second half the fill comes as the border goes; a line is drawn
from its start to its end. -/
def writtenItem (k : Nat) (i : Item) (q : Rat) : Array Shape :=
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
      if t < 0.5 then
        #[.path (drawnPart p (2 * t)) none (some (lineInPart k p (2 * t) (border 1))) o]
      else #[.path p (some (fadeFill (2 * t - 1) fill))
        (some (lineInPart k p 1 (border (2 - 2 * t)))) o rule]
    | .path p none line o rule =>
      #[.path (drawnPart p t) none (line.map (lineInPart k p t)) o rule]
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
before the one before it has ended, and each with its names. A path with several contours that are
not holes of each other, as a text of an engine without pieces is, is written contour by contour. -/
def writtenItems (is : Array Item) (p : Rat) : Array Item :=
  if p ≤ 0 then #[]
  else if p ≥ 1 then is
  else
    let is := joinBorders (is.flatMap itemsOf)
    let n := is.size
    let lag : Rat := min (4 / ((n : Rat) + 1)) (1 / 5)
    let total : Rat := 1 + ((n : Rat) - 1) * lag
    is.zipIdx.flatMap fun (i, k) =>
      (writtenItem k i (max 0 (min 1 (p * total - (k : Rat) * lag)))).map fun shape =>
        { i with shape }

/-- The shapes of the drawing of which the fraction `p` is written (`writtenItems`). -/
def written (is : Array Item) (p : Rat) : Array Shape := (writtenItems is p).map (·.shape)

end PILean.Morph
