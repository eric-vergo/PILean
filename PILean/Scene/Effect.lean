/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Resolve
import PILean.Scene.Basic
import PILean.Scene.Near

/-!
# The drawing of effects

An effect (`Scene.Effect`) draws attention to an object for the time of a clip. This module gives
what it adds to the picture at a progress, as elements of the picture core, and the shape that a
wave gives an object. Every element that an effect adds, and every shape of a wave, is declared an
illustration with the reason `effectWhy`.

Four effects draw over the object. The drawing is a scope beside the object, so it takes the
object's box from a copy of the object that is not drawn, under the same moves: the box is on the
page, with the measured size of a text and of a turned shape. The passing flash is a copy of the
object's outline of which a short part is drawn.

A wave displaces the points of the outline: each straight segment is cut into parts and each
curve is replaced by a line through points of it, and each point is moved by the pulse at its
place. A node rides the pulse as a whole, with its text. A curve given by the names of other
elements, and the outline of another element, keep their shape.

## Main definitions

* `coordPt?`, `coordPts?`: the points of coordinates that are given by points alone.
* `effectWhy`: the reason of the illustrations.
* `segHull`, `Elem.hull`: points around an element.
* `Elem.wave`: the shape inside a wave.
* `Effect.overlay`: the elements that an effect adds.
-/

namespace PILean.Scene

open Picture Vec

variable {K : Type} [Scalar K]

/-! ### Points of coordinates -/

/-- The point of a coordinate that is given by points alone. -/
def coordPt? : Coord K → Option (K × K)
  | .pt p => some p
  | .shift c v => (coordPt? c).map (vadd · v)
  | .corner a b =>
    match coordPt? a, coordPt? b with
    | some p, some q => some (p.1, q.2)
    | _, _ => none
  | .between a b t =>
    match coordPt? a, coordPt? b with
    | some p, some q => some (vlerp p q t)
    | _, _ => none
  | _ => none

/-- The points of a list of coordinates that are all given by points. -/
def coordPts? : List (Coord K) → Option (List (K × K))
  | [] => some []
  | c :: cs =>
    match coordPt? c, coordPts? cs with
    | some p, some ps => some (p :: ps)
    | _, _ => none

omit [Scalar K] in
/-- True if the coordinate has a corner of two others, which is by the axes of the page. -/
def hasCorner : Coord K → Bool
  | .corner .. => true
  | .pt _ | .anchor .. | .meet .. | .along .. => false
  | .shift c _ | .nudge c _ | .polar c _ _ | .border _ c => hasCorner c
  | .between a b _ => hasCorner a || hasCorner b
  | .foot p a b => hasCorner p || hasCorner a || hasCorner b
  | .lineMeet a b c d => hasCorner a || hasCorner b || hasCorner c || hasCorner d

omit [Scalar K] in
mutual

/-- True if a place of the element is given by a corner (`hasCorner`). -/
def cornered : Elem K → Bool
  | .leaf (.path _ p ..) => p.coords.any hasCorner
  | .leaf (.node _ c ..) | .leaf (.coord _ c) => hasCorner c
  | .leaf (.raster _ lo hi _) => hasCorner lo || hasCorner hi
  | .leaf _ => false
  | .scope _ body => corneredList body

/-- True if a place of an element is given by a corner (`cornered`). -/
def corneredList : List (Elem K) → Bool
  | [] => false
  | e :: es => cornered e || corneredList es

end

/-- The reason that the picture core lists for the elements of an effect. -/
def effectWhy : String := "an effect that draws attention to an object"

/-! ### Names -/

/-- The segments of an id, between its points. The kernel can compute it, unlike `String.splitOn`.
-/
def segmentsOf (id : String) : List String :=
  let (last, segs) := id.toList.foldr (fun c (cur, segs) =>
    if c == '.' then ([], String.ofList cur :: segs) else (c :: cur, segs)) ([], [])
  String.ofList last :: segs

omit [Scalar K] in
mutual

/-- The names that the element uses, each with the id of the named scope in which it uses it;
`scope` is the id of the named scope around the element. -/
def usedNames (scope : String) : Elem K → List (String × String)
  | .leaf (.path _ p ..) =>
    (p.coords.flatMap Coord.nameRefs ++ outlines p).map (scope, ·)
  | .leaf (.node _ pos ..) => pos.nameRefs.map (scope, ·)
  | .leaf (.coord _ c) => c.nameRefs.map (scope, ·)
  | .leaf (.fit _ around ..) => around.map (scope, ·)
  | .leaf (.raster _ lo hi _) => (lo.nameRefs ++ hi.nameRefs).map (scope, ·)
  | .leaf (.annot _ a _) => (a.coords.flatMap Coord.nameRefs).map (scope, ·)
  | .leaf (.misused ..) => []
  | .scope s body =>
    (stepNames s.xform.steps).map (scope, ·) ++
      usedNamesList (if validSegment s.name then joinId scope s.name else scope) body
where
  /-- The named elements whose outlines the path takes. -/
  outlines : Picture.Path (Coord K) → List String
    | .segs .. => []
    | .ofName n => [n]
    | .op _ p q => outlines p ++ outlines q
  /-- The names in the coordinates of the steps. -/
  stepNames (ss : List (Xform.Step K)) : List String :=
    ss.flatMap fun
      | .origin c => c.nameRefs
      | _ => []

/-- The names that the elements use (`usedNames`). -/
def usedNamesList (scope : String) : List (Elem K) → List (String × String)
  | [] => []
  | e :: es => usedNames scope e ++ usedNamesList scope es

end

omit [Scalar K] in
mutual

/-- The names that the element and the elements inside it have. -/
def givenNames : Elem K → List String
  | .leaf l => if validSegment l.name then [l.name] else []
  | .scope s body => (if validSegment s.name then [s.name] else []) ++ givenNamesList body

/-- The names of the elements (`givenNames`). -/
def givenNamesList : List (Elem K) → List String
  | [] => []
  | e :: es => givenNames e ++ givenNamesList es

end

/-- True if the name is the text `pre` and then a digit and more. -/
def numbered (pre name : String) : Bool :=
  pre.toList.isPrefixOf name.toList &&
    ((name.toList.drop pre.length).head?.any Char.isDigit)

/-- The first of the texts `base`, `base-`, `base--`, … that is not taken; at most `fuel` signs are
added. -/
def freshName (base : String) (taken : String → Bool) : Nat → String
  | 0 => base
  | fuel + 1 => if taken base then freshName (base ++ "-") taken fuel else base

/-! ### Points around an element -/

/-- Four points around the circle about `o` through `c`: the corners of a square
around it, or, when the point is beside the center or above it, the four points of the circle on
the axes, whose box is the box of the circle. -/
def circleHull (o c : Coord K) : List (Coord K) :=
  match coordPt? o, coordPt? c with
  | some p, some q =>
    let d := vsub q p
    let e := vperp d
    let (d, e) := if Scalar.isZero d.1 || Scalar.isZero d.2 then (d, e) else (vadd d e, vsub e d)
    [.pt (vadd p d), .pt (vadd p e), .pt (vsub p d), .pt (vsub p e)]
  | _, _ =>
    match c with
    | .shift _ v => [.shift o v, .shift o (vperp v), .shift o (vneg v), .shift o (vneg (vperp v))]
    | c => [o, c]

/-- Points whose box contains the box of the segments, as far as their coordinates give them: the
points and the control points, and four points around each circle and each arc. `cur` is the current
point. -/
def segHull : List (Seg (Coord K)) → Coord K → List (Coord K)
  | [], _ => []
  | .circle o c _ :: ss, _ => circleHull o c ++ segHull ss c
  | .arc o c _ :: ss, cur => circleHull o cur ++ c :: segHull ss c
  | .arcBy o _ :: ss, cur => circleHull o cur ++ segHull ss cur
  | .ellipse o a b :: ss, _ =>
    (match coordPt? o, coordPt? a, coordPt? b with
      | some o, some a, some b =>
        let (d, e) := (vsub a o, vsub b o)
        [.pt (vadd a e), .pt (vsub a e), .pt (vsub (vsub o d) e), .pt (vadd (vsub o d) e)]
      | _, _, _ => [o, a, b]) ++ segHull ss a
  | .bend c by_ :: ss, cur =>
    (match coordPt? cur, coordPt? c with
      | some p, some q =>
        [.pt (vadd (vlerp p q (1 / 2)) (vsmul (Scalar.ofRat (2 * by_)) (vperp (vsub q p)))), c]
      | _, _ => [c]) ++ segHull ss c
  | s :: ss, cur => s.coords ++ segHull ss (s.coords.getLast?.getD cur)

/-- Points around the path (`segHull`); none for the outline of a named
element. -/
def pathHull : Picture.Path (Coord K) → List (Coord K)
  | .segs ss _ => segHull ss (.pt origin)
  | .ofName _ => []
  | .op _ p q => pathHull p ++ pathHull q

omit [Scalar K] in
/-- The style of an element that is not drawn. -/
def unseen (st : StyleDelta) : StyleDelta := { st with opacity := some 0, shadow := none }

omit [Scalar K] in
/-- The id of the element `n` of the scope with the id `pre`. -/
def under (pre n : String) : String := if pre.isEmpty then n else pre ++ "." ++ n

mutual

/-- The element as it is placed, not drawn, with a name for each of its paths, nodes and
coordinates: the element, their ids (under the id `pre` of the scope around), and the first number
after `k` that no name uses. A new name is `h` and a number. A frame placed around these ids is
around the element as it is drawn, whatever moves the element has: the box of a path is that of its
outline. -/
def Elem.hull (h pre : String) (k : Nat) : Elem K → Elem K × List String × Nat
  | .leaf (.path n p st _) =>
    let n' := if validSegment n then n else s!"{h}{k}"
    (.leaf (.path n' p (unseen st) []), [under pre n'], k + 1)
  | .leaf (.node n pos t a st _ ps) =>
    let n' := if validSegment n then n else s!"{h}{k}"
    (.leaf (.node n' pos t a (unseen st) [] ps), [under pre n'], k + 1)
  | .leaf (.coord n c) =>
    let n' := if validSegment n then n else s!"{h}{k}"
    (.leaf (.coord n' c), [under pre n'], k + 1)
  | .leaf (.fit n around sep st) =>
    let n' := if validSegment n then n else s!"{h}{k}"
    (.leaf (.fit n' around sep (unseen st)), [under pre n'], k + 1)
  | .leaf (.raster _ lo hi _) =>
    (.scope { wrapper := true } [.leaf (.coord s!"{h}{k}" lo), .leaf (.coord s!"{h}{k + 1}" hi)],
      [under pre s!"{h}{k}", under pre s!"{h}{k + 1}"], k + 2)
  | .leaf _ => (.scope {} [], [], k)
  | .scope s body =>
    let pre := if validSegment s.name then under pre s.name else pre
    let (body, ids, k) := Elem.hullList h pre k body
    (.scope { s with clip := none } body, ids, k)

/-- The elements as they are placed, not drawn (`Elem.hull`). -/
def Elem.hullList (h pre : String) (k : Nat) : List (Elem K) → List (Elem K) × List String × Nat
  | [] => ([], [], k)
  | e :: es =>
    let (e, ids, k) := Elem.hull h pre k e
    let (es, ids', k) := Elem.hullList h pre k es
    (e :: es, ids ++ ids', k)

end

omit [Scalar K] in
mutual

/-- The outlines of the element alone, in the style that `f` gives: no label, no image and no
mark of geometry. The names stay, so that references inside the element hold. -/
def Elem.outlines (f : StyleDelta → StyleDelta) : Elem K → Elem K
  | .leaf (.path n p st _) => .leaf (.path n p (f st) [])
  | .leaf (.node n pos t a st _ ps) =>
    .leaf (.node n pos t a (f { st with shape := some (st.shape.getD .rect) }) [] ps)
  | .leaf (.fit n around sep st) => .leaf (.fit n around sep (f st))
  | .leaf (.coord n c) => .leaf (.coord n c)
  | .leaf _ => .scope {} []
  | .scope s body => .scope s (Elem.outlinesList f body)

/-- The outlines of the elements (`Elem.outlines`). -/
def Elem.outlinesList (f : StyleDelta → StyleDelta) : List (Elem K) → List (Elem K)
  | [] => []
  | e :: es => Elem.outlines f e :: Elem.outlinesList f es

end

omit [Scalar K] in
mutual

/-- The element with its styles marked as those of elements of every kind (`StyleDelta.general`). -/
def Elem.markGeneral : Elem K → Elem K
  | .leaf l => .leaf (leaf l)
  | .scope s body => .scope s (Elem.markGeneralList body)
where
  /-- The same for a leaf. -/
  leaf : Leaf K → Leaf K
    | .path n p st ls => .path n p { st with general := true } ls
    | .node n pos t a st ls ps => .node n pos t a { st with general := true } ls ps
    | .fit n around sep st => .fit n around sep { st with general := true }
    | .annot n a st => .annot n a { st with general := true }
    | .misused what l => .misused what (leaf l)
    | l => l

/-- The elements with their styles marked (`Elem.markGeneral`). -/
def Elem.markGeneralList : List (Elem K) → List (Elem K)
  | [] => []
  | e :: es => Elem.markGeneral e :: Elem.markGeneralList es

end

omit [Scalar K] in
mutual

/-- The element with the elements inside it whose ids are among `ids` marked (`Elem.markGeneral`).
`pre` is the id of the scope around it, with a dot after it. -/
def Elem.markGeneralAt (ids : List String) (pre : String) (e : Elem K) : Elem K :=
  if !e.name.isEmpty && ids.contains (pre ++ e.name) then Elem.markGeneral e else
  match e with
  | .leaf l => .leaf l
  | .scope s body =>
    let pre := if s.name.isEmpty then pre else pre ++ s.name ++ "."
    .scope s (Elem.markGeneralAtList ids pre body)

/-- The elements with those of the ids `ids` marked (`Elem.markGeneralAt`). -/
def Elem.markGeneralAtList (ids : List String) (pre : String) : List (Elem K) → List (Elem K)
  | [] => []
  | e :: es => Elem.markGeneralAt ids pre e :: Elem.markGeneralAtList ids pre es

end

/-! ### A wave -/

/-- The parts into which a wave cuts a segment. -/
def waveParts : Nat := 24

/-- The height of the pulse of a wave of the share `w` at the progress `p` and at the fraction `u`
of the width of the object: `(1 - s²)²`, where `s` is the distance from the middle of the pulse
over `w`, and 0 farther away. The middle goes from `-w` to `1 + w`. -/
def pulseAt (w p : Rat) (u : K) : K :=
  let s : K := (u - Scalar.ofRat (p * (1 + 2 * w) - w)) / Scalar.ofRat w
  let r := one - s * s
  if Scalar.pos r then r * r else zero

/-- What a wave does at a progress: the displacement of a point at a fraction of the width, and
the range of the first coordinates of the object. -/
structure WaveAt (K : Type) where
  /-- The displacement at the fraction `u` of the width. -/
  lift : K → K × K
  /-- The least first coordinate of the object. -/
  lo : K
  /-- The greatest first coordinate of the object. -/
  hi : K

/-- The point `p` displaced by the wave. -/
def WaveAt.move (w : WaveAt K) (p : K × K) : K × K :=
  let u := if keq w.lo w.hi then Scalar.ofRat (1 / 2) else (p.1 - w.lo) / (w.hi - w.lo)
  vadd p (w.lift u)

/-- The coordinate `c` displaced by the wave: by its place when points give it, else as a point at
the fraction `u` of the width. -/
def WaveAt.moveCoord (w : WaveAt K) (u : Rat) (c : Coord K) : Coord K :=
  match coordPt? c with
  | some p => .pt (w.move p)
  | none => .shift c (w.lift (Scalar.ofRat u))

/-- The straight segments `ss` cut into parts and displaced by the wave: `cur` and `start` are the
current point and the start of the subpath, and `i` is the number of the segment of `n`. -/
def waveLines (w : WaveAt K) (n : Nat) : List (Seg (Coord K)) → Coord K → Coord K → Nat →
    List (Seg (Coord K))
  | [], _, _, _ => []
  | .move c :: ss, _, _, i =>
    .move (w.moveCoord ((i : Rat) / (n : Rat)) c) :: waveLines w n ss c c i
  | s :: ss, cur, start, i =>
    let c := s.coords.getLast?.getD start
    let part (j : Nat) : Seg (Coord K) :=
      let t : Rat := ((j + 1 : Nat) : Rat) / (waveParts : Rat)
      .line (w.moveCoord (((i : Rat) + t) / (n : Rat)) (.between cur c t))
    (List.range waveParts).map part ++ (if s.coords.isEmpty then [.close] else []) ++
      waveLines w n ss c start (i + 1)

/-- The segments of one subpath of points as a line through displaced points of its pieces. -/
def waveCurve (w : WaveAt K) (ss : List (Seg (K × K))) : List (Seg (Coord K)) :=
  let closed := ss.any fun
    | .close | .circle .. | .ellipse .. => true
    | _ => false
  let points := (Near.pieces ss origin origin).flatMap fun q =>
    (List.range (waveParts + 1)).map fun (j : Nat) =>
      Coord.pt (w.move (q.point ((j : Rat) / (waveParts : Rat))))
  match points with
  | [] => []
  | c :: cs => .move c :: cs.map .line ++ if closed then [.close] else []

/-- The path displaced by the wave. A curve that names place, and the outline of a named element,
are unchanged. -/
def wavePath (w : WaveAt K) : Picture.Path (Coord K) → Picture.Path (Coord K)
  | .segs ss rule =>
    let straight := ss.all fun
      | .move _ | .line _ | .close => true
      | _ => false
    if straight then
      let n := (ss.filter fun | .move _ => false | _ => true).length
      .segs (waveLines w (max n 1) ss (.pt origin) (.pt origin) 0) rule
    else match (Picture.Path.segs ss rule).traverse coordPt? with
      | some q => .segs (q.subpaths.flatMap (waveCurve w)) rule
      | none => .segs ss rule
  | .ofName n => .ofName n
  | .op o p q => .op o (wavePath w p) (wavePath w q)

mutual

/-- The points of the coordinates of an element that are given by points, without those inside a
scope that has a transformation. -/
def Elem.points : Elem K → List (K × K)
  | .leaf (.path _ p ..) => (pathHull p).filterMap coordPt?
  | .leaf (.node _ pos ..) => (coordPt? pos).toList
  | .leaf (.coord _ c) => (coordPt? c).toList
  | .leaf (.raster _ lo hi _) => [lo, hi].filterMap coordPt?
  | .leaf _ => []
  | .scope s body => if s.xform.steps.isEmpty then Elem.pointsList body else []

/-- The points of the coordinates of the elements (`Elem.points`). -/
def Elem.pointsList : List (Elem K) → List (K × K)
  | [] => []
  | e :: es => Elem.points e ++ Elem.pointsList es

end

/-- The wave with the lift `lift` on an object with the points `ps`; `none` for no point. -/
def waveOn (lift : K → K × K) : List (K × K) → Option (WaveAt K)
  | [] => none
  | p :: ps =>
    let (lo, hi) := ps.foldl (fun (lo, hi) q =>
      (if klt q.1 lo then q.1 else lo, if klt hi q.1 then q.1 else hi)) (p.1, p.1)
    some { lift, lo, hi }

mutual

/-- The element displaced by the wave `w`. Inside a scope with a transformation, the wave is on the
points of that scope. -/
def Elem.waved (w : WaveAt K) : Elem K → Elem K
  | .leaf (.path n p st ls) => .leaf (.path n (wavePath w p) st ls)
  | .leaf (.node n pos t a st ls ps) =>
    .leaf (.node n (w.moveCoord (1 / 2) pos) t a st ls ps)
  | .leaf (.coord n c) => .leaf (.coord n (w.moveCoord (1 / 2) c))
  | .leaf (.raster n lo hi image) =>
    let v := match coordPt? lo, coordPt? hi with
      | some a, some b =>
        let m := vlerp a b (1 / 2)
        vsub (w.move m) m
      | _, _ => w.lift (Scalar.ofRat (1 / 2))
    .leaf (.raster n (.shift lo v) (.shift hi v) image)
  | .leaf l => .leaf l
  | .scope s body =>
    let w := if s.xform.steps.isEmpty then w
      else (waveOn w.lift (Elem.pointsList body)).getD w
    .scope s (Elem.wavedList w body)

/-- The elements displaced by the wave (`Elem.waved`). -/
def Elem.wavedList (w : WaveAt K) : List (Elem K) → List (Elem K)
  | [] => []
  | e :: es => Elem.waved w e :: Elem.wavedList w es

end

/-- The element inside a wave along `v` of the share `share` at the progress `p`, declared an
illustration. -/
def Elem.wave (v : Rat × Rat) (share p : Rat) (e : Elem K) : Elem K :=
  let lift (u : K) : K × K :=
    vsmul (pulseAt share p u) (Scalar.ofRat v.1, Scalar.ofRat v.2)
  let w : WaveAt K := (waveOn lift (Elem.points e)).getD { lift, lo := zero, hi := zero }
  (Elem.waved w e).illustration effectWhy

/-! ### The elements that an effect adds -/

/-- The elements that the effect draws at the progress `p`, for the object whose shape is `shape`
and whose moves are `pose`: none for a wave, which changes the object itself. -/
def Effect.overlay (e : Effect) (p : Rat) (pose : Elem K → Elem K) (shape : Elem K) :
    List (Elem K) :=
  -- the names of the copy and of what is drawn around it are none that the shape has or uses
  let names := givenNames shape ++ (usedNames "" shape).map fun (_, n) => (segmentsOf n).headD ""
  let new (base : String) : String := freshName base (fun n => names.contains n) names.length
  let (box', line) := (new "box", new "line")
  let (copy, ids, _) :=
    Elem.hull (freshName "h" (fun h => names.any (numbered h)) names.length) "" 0 shape
  let around (body : List (Elem K)) : List (Elem K) := if ids.isEmpty then [] else pose copy :: body
  let box : Elem K := .leaf (.fit box' ids 0 { opacity := some 0 })
  let disk (r : Rat) (st : StyleDelta) : Elem K :=
    let c : Coord K := .anchor box' .center
    .leaf (.path "" (.circle c (.shift c (Scalar.ofRat r, zero))) st)
  match e with
  | .circumscribe role round sep =>
    let part : Rat × Rat := if p ≤ 1 / 2 then (0, 2 * p) else (2 * p - 1, 1)
    around [.leaf (.fit line ids sep
      { stroke := some (.role role), width := some 2, trim := some part
        shape := some (if round then .ellipse else .rect) })]
  | .focus role radius depth =>
    around [box, disk (radius * (1 - p))
      { stroked := some false, fill := some (.flat (.role role) true)
        opacity := some (depth * p) }]
  | .passingFlash role share =>
    let hi := p * (1 + share)
    let part : Rat × Rat := (max 0 (hi - share), min 1 hi)
    [pose (Elem.outlines (fun st => { st with
      stroke := some (.role role), stroked := some true, width := some 3, trim := some part
      fillOpacity := some 0, textOpacity := some 0, tips := some {}, shadow := none
      general := true }) shape)]
  | .wave .. => []
  | .broadcast role count radius =>
    -- circle `i` runs for half of the clip and starts at `i / (2 (count - 1))` of it
    let gap : Rat := if count ≤ 1 then 0 else 1 / (2 * ((count - 1 : Nat) : Rat))
    around (box :: (List.range count).filterMap fun (i : Nat) =>
      let q := 2 * (p - gap * (i : Rat))
      if q ≤ 0 || 1 ≤ q then none
      else some (disk (radius * q)
        { stroke := some (.role role), width := some 2, opacity := some (1 - q) }))

/-- The element `drawn` of the object `name`, with what the effects `es` draw over it, each at its
progress: `shape` is the shape of the object and `pose` its moves. -/
def withEffects (name : String) (es : List (Effect × Rat)) (pose : Elem K → Elem K)
    (shape drawn : Elem K) : Elem K :=
  if es.isEmpty then drawn
  else .scope {} (drawn :: es.zipIdx.filterMap fun ((e, p), i) =>
    match e.overlay p pose shape with
    | [] => none
    | body => some (.scope { name := s!"{name}-effect{i}", illustration := some effectWhy } body))

/-- The element with the waves among the effects `es`, each at its progress. -/
def withWaves (es : List (Effect × Rat)) (e : Elem K) : Elem K :=
  es.foldl (fun e (f, p) => match f with
    | .wave v share => Elem.wave v share p e
    | _ => e) e

end PILean.Scene
