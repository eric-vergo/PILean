/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Resolve
import PILean.Picture.Build

/-!
# The exact marks of a picture, and what is read back from them

`Picture.marks pic m` is the picture resolved and flattened: one `Mark` for each drawable, in the
order of the picture, with its id, its shape over resolved locations, its inherited change of
style (the roles of the theme are not resolved), its layer and the transformation of its scopes.
`Picture.drawOrder` is the marks in the order of drawing: by layer, and in the order of the
picture inside a layer.

The read-backs give what a name stands for: `center?`, `anchor?`, `box?`, `pathOf?`, `textOf?`,
`mark?`. They are defined for a plan and for a resolved picture alike (`ResolvedOf`), so a
statement for every measure is read from the plan.

`Picture.inexact` lists the floating parts of a picture with their reasons. It is a function of
the plan, defined by structural recursion, so the kernel evaluates `pic.inexact = []`.

`Picture.find?` and `Picture.modify` reach one element by its id.

## Main definitions

* `Picture.marks`, `Picture.problems`, `Picture.ids`, `Picture.drawOrder`.
* `ResolvedOf.entry?`, `center?`, `pathOf?`, `textOf?`, `mark?`; `Plan.anchor?`,
  `Resolved.anchor?`, `Resolved.box?`.
* `MarkOf.inexact`, `Picture.inexact`, `Picture.MarksExactly`, `Picture.SameDrawing`.
* `Picture.viewTransform?`: the exact map to the page of a picture with a view.
* `Picture.find?`, `Picture.modify`, `Picture.replace`.

## Implementation notes

`Resolved.box?` is exact for a node and a named coordinate, and for a path of straight segments
whose points are world points. It is `none` for a path with a curved segment: the box of a curve
is the renderer's.
-/

namespace PILean.Picture

open Vec Geo Impl

/-! ### Read-backs -/

namespace ResolvedOf

variable {P B K : Type}

/-- What the id `id` stands for. -/
def entry? (r : ResolvedOf P B K) (id : String) : Option (EntryOf P B K) :=
  r.names.find? (keyOf id)

/-- The center of the node, or the point of the coordinate, with the id `id`. -/
def center? (r : ResolvedOf P B K) (id : String) : Option (LocOf P K) :=
  match r.entry? id with
  | some (.node c ..) => some c
  | some (.coord c) => some c
  | _ => none

/-- The resolved path with the id `id`. -/
def pathOf? (r : ResolvedOf P B K) (id : String) : Option (Path (LocOf P K)) :=
  match r.entry? id with
  | some (.path p) => some p
  | _ => none

/-- The text of the node with the id `id`. -/
def textOf? (r : ResolvedOf P B K) (id : String) : Option String :=
  match r.entry? id with
  | some (.node _ _ _ t) => some t
  | _ => none

/-- The mark with the id `id`. -/
def mark? (r : ResolvedOf P B K) (id : String) : Option (MarkOf P B K) :=
  r.marks.find? (·.id == id)

end ResolvedOf

/-- The anchor `a` of the node with the id `id` in a plan, when its center is exact and its box
gives the anchor. -/
def Plan.anchor? {K : Type} (r : Plan K) (id : String) (a : Anchor) : Option (SPos K) :=
  match r.entry? id with
  | some (.node (.exact p) box shape _) =>
    (anchorOffset? r.shapes box.index shape a).map fun off => { p with page := p.page + off }
  | some (.coord (.exact p)) => some p
  | _ => none

/-- The offset in points of an anchor from the center of a measured box with the outline `shape`,
for the anchors that the box gives exactly. -/
def NodeBox.offset? (shapes : List (String × ShapeDef)) (b : NodeBox) (shape : NodeShape)
    (a : Anchor) : Option (Rat × Rat) :=
  (anchorOffset? shapes 0 shape a).map fun off => off.eval b.dim

/-- The anchor `a` of the node with the id `id`, when its center is exact and its box gives the
anchor: the center moved on the page by `NodeBox.offset?`. -/
def Resolved.anchor? {K : Type} (r : Resolved K) (id : String) (a : Anchor) : Option (Pos K) :=
  match r.entry? id with
  | some (.node (.exact p) box shape _) =>
    (box.offset? r.shapes shape a).map fun d =>
      { p with page := (p.page.1 + d.1, p.page.2 + d.2) }
  | some (.coord (.exact p)) => some p
  | _ => none

section Box

variable {K : Type} [Scalar K]

/-- The corners `(low, high)` of the box of world points, each compared exactly. -/
def Impl.boundsOf : List (K × K) → Option ((K × K) × (K × K))
  | [] => none
  | p :: ps =>
    some (ps.foldl (fun (lo, hi) q =>
      ((if klt q.1 lo.1 then q.1 else lo.1, if klt q.2 lo.2 then q.2 else lo.2),
       (if klt hi.1 q.1 then q.1 else hi.1, if klt hi.2 q.2 then q.2 else hi.2))) (p, p))

/-- The world points of exact locations without an offset on the page; `none` if one is not such
a location. -/
def Impl.worldOf : List (Loc K) → Option (List (K × K))
  | [] => some []
  | .exact p :: ls => if p.page = (0, 0) then (worldOf ls).map (p.world :: ·) else none
  | .deferred .. :: _ => none

/-- The box of the element with the id `id`, as its low and its high corner: exact for a node (its
measured box about its center), for a named coordinate, and for a path of straight segments whose
points are world points. `none` for a path with a curved segment. -/
def Resolved.box? (r : Resolved K) (id : String) : Option (Pos K × Pos K) :=
  match r.entry? id with
  | some (.node (.exact p) box ..) =>
    some ({ p with page := (p.page.1 - box.halfWidth, p.page.2 - box.halfHeight) },
          { p with page := (p.page.1 + box.halfWidth, p.page.2 + box.halfHeight) })
  | some (.coord (.exact p)) => some (p, p)
  | some (.path q) =>
    if q.curved then none
    else ((worldOf q.coords).bind boundsOf).map fun (lo, hi) => (⟨lo, (0, 0)⟩, ⟨hi, (0, 0)⟩)
  | _ => none

end Box

/-- All the points where the path with the id `p` meets the path with the id `q`, in the order of
`p` (`Path.meets?`); `none` when an id is not of a path, or when the points are not exact. -/
def ResolvedOf.meets? {K : Type} [Scalar K] (r : Plan K) (p q : String) :
    Option (List (K × K)) :=
  match r.pathOf? p, r.pathOf? q with
  | some pp, some qq =>
    match worldPath pp, worldPath qq with
    | .ok wp, .ok wq => wp.meets? wq
    | _, _ => none
  | _, _ => none

/-! ### Ids -/

/-- The ids of the labels `ls` of the element `id`, numbered from `k`, in front of `acc` in
reverse order. -/
def labelIdsRev (id : String) : Nat → List Label → List String → List String
  | _, [], acc => acc
  | k, _ :: ls, acc => labelIdsRev id (k + 1) ls (labelId id k :: acc)

/-- The ids of the marks of a leaf with the id `id`, in front of `acc` in reverse order: the
leaf, then its labels. A named coordinate has no mark. -/
def Leaf.idsRev {K : Type} (id : String) : Leaf K → List String → List String
  | .path _ _ _ labels, acc => labelIdsRev id 0 labels (id :: acc)
  | .node _ _ _ _ _ labels _, acc => labelIdsRev id 0 labels (id :: acc)
  | .coord .., acc => acc
  | .fit .., acc | .annot .., acc | .raster .., acc => id :: acc
  | .misused _ l, acc => l.idsRev id acc

mutual

/-- The ids of the marks of an element (element number `i` of the scope at `w`), in front of
`acc` in reverse order. -/
def Elem.idsRev {K : Type} (w : Where) (i : Nat) : Elem K → List String → List String
  | .leaf l, acc => l.idsRev (w.idOf l.name i) acc
  | .scope s body, acc =>
    match w.depth with
    | 0 => acc
    | _ + 1 => Elem.idsListRev (w.enter s.name i) 0 body acc

/-- The ids of the marks of the elements, numbered from `i`, in front of `acc` in reverse
order. -/
def Elem.idsListRev {K : Type} (w : Where) (i : Nat) : List (Elem K) → List String → List String
  | [], acc => acc
  | e :: es, acc => Elem.idsListRev w (i + 1) es (Elem.idsRev w i e acc)

end

/-! ### Floating parts -/

/-! ### Finding and changing one element -/

mutual

/-- The element with the id `id` in the element `e` (element number `i` of the scope at `w`). -/
def Elem.findAt {K : Type} (id : String) (w : Where) (i : Nat) : Elem K → Option (Elem K)
  | .leaf l => if w.idOf l.name i = id then some (.leaf l) else none
  | .scope s body =>
    if w.idOf s.name i = id then some (.scope s body)
    else match w.depth with
      | 0 => none
      | _ + 1 => Elem.findListAt id (w.enter s.name i) 0 body

/-- The first element with the id `id` in the elements, numbered from `i`. -/
def Elem.findListAt {K : Type} (id : String) (w : Where) (i : Nat) :
    List (Elem K) → Option (Elem K)
  | [] => none
  | e :: es =>
    match Elem.findAt id w i e with
    | some x => some x
    | none => Elem.findListAt id w (i + 1) es

end

mutual

/-- The element with `f` applied to each element whose id is `id` (the element is number `i` of
the scope at `w`). An element that `f` is applied to is not searched. -/
def Elem.modifyAt {K : Type} (id : String) (f : Elem K → Elem K) (w : Where) (i : Nat) :
    Elem K → Elem K
  | .leaf l => if w.idOf l.name i = id then f (.leaf l) else .leaf l
  | .scope s body =>
    if w.idOf s.name i = id then f (.scope s body)
    else match w.depth with
      | 0 => .scope s body
      | _ + 1 => .scope s (Elem.modifyListAt id f (w.enter s.name i) 0 body [])

/-- The elements with `f` applied to each element whose id is `id`, numbered from `i`, after
`acc` in reverse order. -/
def Elem.modifyListAt {K : Type} (id : String) (f : Elem K → Elem K) (w : Where) (i : Nat) :
    List (Elem K) → List (Elem K) → List (Elem K)
  | [], acc => acc.reverse
  | e :: es, acc => Elem.modifyListAt id f w (i + 1) es (Elem.modifyAt id f w i e :: acc)

end

end Picture

namespace Picture

open Vec Geo Impl

open PILean.Picture

variable {K : Type}

/-- The exact marks of the picture by the measure `m`, in the order of the picture. -/
def marks [Scalar K] (pic : Picture K) (m : Measure) : List (Mark K) := (pic.resolve m).marks

/-- The problems of the picture. They do not depend on a measure. -/
def problems [Scalar K] (pic : Picture K) : List Problem := pic.plan.problems

/-- The ids of the picture's marks, in order. They are a function of the picture alone. -/
def ids (pic : Picture K) : List String := (Elem.idsListRev {} 0 pic.elems []).reverse

/-- The marks in the order of drawing: by layer, and in the order of the picture inside a
layer. -/
def drawOrder [Scalar K] (pic : Picture K) (m : Measure) : List (Mark K) :=
  (pic.marks m).mergeSort fun a b => a.layer.rank ≤ b.layer.rank

/-- The floating parts of the picture: each mark, each clip of a scope, each named coordinate and
each part of a small picture that has a reason that is not a convention of drawing, with its
reasons: first the marks in the order of the picture, then the clips, then the coordinates and
the small pictures. A picture with none is exact. It does not depend on a measure. A picture
with a problem
(`Picture.problems`) has no standing whatever this list is. -/
def inexact [Scalar K] (pic : Picture K) : List (String × List Reason) := pic.plan.inexact

/-- The map from world coordinates to the page (in points, `y` down, the origin at the top left
of the view), when the picture gives its view: it is exact in the field. The scale is the unit of
the picture, or the width of the page over the width of the view. `none` when the picture has no
view: the fit to the elements needs their boxes on the page, and it is the renderer's. -/
def viewTransform? [Scalar K] (pic : Picture K) : Option (Aff K) :=
  pic.view.map fun (lo, hi) =>
    let s : K := match pic.unit with
      | some u => Scalar.ofRat u
      | none => Scalar.ofRat pic.width / (hi.1 - lo.1)
    ⟨s, zero, zero, -s, -(s * lo.1), s * hi.2⟩

/-- The property that the marks of the picture are `ms m` for every measure `m`: a statement of the
marks only. A mark names the groups of its scopes, but the groups themselves are not marks: the
clip of a scope, its opacity and its inverse clip, and the picture's view, unit, width, frame,
second views, marks fixed to the page, named styles and small pictures, are not part of it. Two pictures whose segments are
clipped to different windows can have the same marks. `Picture.SameDrawing` compares all of
these. -/
def MarksExactly [Scalar K] (pic : Picture K) (ms : Measure → List (Mark K)) : Prop :=
  ∀ m, pic.marks m = ms m

/-- The property that two pictures draw the same, as far as their values decide it: the same plan
(the marks, the groups with their clips, inverse clips and opacities, the names, the problems,
the boxes, the shapes and the notes), and the same view, unit, width, scaling of the lengths,
frame, second views, marks fixed to the page, baseline, named styles and small pictures. The options of the drawing (the
theme, the text engine) are not part of a picture. Unlike `Picture.MarksExactly`, it tells apart
two pictures whose marks are clipped to different windows. -/
def SameDrawing [Scalar K] (pic pic' : Picture K) : Prop :=
  pic.plan = pic'.plan ∧ pic.view = pic'.view ∧ pic.unit = pic'.unit ∧
    pic.width = pic'.width ∧ pic.scaleLengths = pic'.scaleLengths ∧ pic.frame = pic'.frame ∧
    pic.lenses = pic'.lenses ∧ pic.pinned = pic'.pinned ∧ pic.baseline = pic'.baseline ∧
    pic.styles = pic'.styles ∧ pic.pics = pic'.pics

instance [Scalar K] [DecidableEq K] (pic pic' : Picture K) : Decidable (pic.SameDrawing pic') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The first element with the id `id`: a leaf or a scope, by its name under the names of its
scopes, or by its number. -/
def find? (pic : Picture K) (id : String) : Option (Elem K) :=
  Elem.findListAt id {} 0 pic.elems

/-- The picture with `f` applied to each element whose id is `id`. The animation layer changes
one named element of a picture with it. -/
def modify (pic : Picture K) (id : String) (f : Elem K → Elem K) : Picture K :=
  { pic with elems := Elem.modifyListAt id f {} 0 pic.elems [] }

/-- The kind of an element in words, with its text or its first label when it has one. -/
def Elem.describe : Elem K → String
  | .leaf (.path _ _ _ ls) => "path" ++ ((ls.head?.map fun l => s!" (\"{l.text}\")").getD "")
  | .leaf (.node _ _ t ..) => "node" ++ (if t.isEmpty then "" else s!" (\"{t}\")")
  | .leaf (.coord ..) => "coordinate"
  | .leaf (.fit ..) => "box"
  | .leaf (.annot ..) => "mark"
  | .leaf (.raster ..) => "image"
  | .leaf (.misused _ l) => Elem.describe (.leaf l)
  | .scope .. => "scope"

/-- The element with the id `id` in words: its kind, its id, and its text or first label. -/
def describe (pic : Picture K) (id : String) : String :=
  match pic.find? id with
  | some e =>
    match (Elem.describe e).splitOn " (" with
    | [kind] => s!"the {kind} {id}"
    | kind :: rest => s!"the {kind} {id} (" ++ " (".intercalate rest
    | [] => id
  | none => id

mutual

/-- `Elem.nearListAt` for the elements of a scope (element number `i` of the scope at `w`). -/
def Elem.nearAt {K : Type} (id : String) (w : Where) (i : Nat) : Elem K → Option String
  | .leaf _ => none
  | .scope s body =>
    match w.depth with
    | 0 => none
    | _ + 1 => Elem.nearListAt id (w.enter s.name i) 0 "" body

/-- The element without a name whose id is `id`, in words, by its kind and by the element with a
name next to it in its scope: the one right after it, or else the last one before it. The elements
are numbered from `i`, and `before` is the id of the last one with a name before them. -/
def Elem.nearListAt {K : Type} (id : String) (w : Where) (i : Nat) (before : String) :
    List (Elem K) → Option String
  | [] => none
  | e :: es =>
    if e.name.isEmpty && w.idOf "" i == id then
      let after := ((es.head?.map Elem.name).filter (!·.isEmpty)).map (w.idOf · (i + 1))
      some (Elem.describe e ++ match after with
        | some n => " before " ++ n
        | none => if before.isEmpty then "" else " after " ++ before)
    else
      match Elem.nearAt id w i e with
      | some x => some x
      | none => Elem.nearListAt id w (i + 1) (if e.name.isEmpty then before else w.idOf e.name i) es

end

/-- The id `id`, and for an element without a name its kind and the element with a name next to it:
`#3 (path before x-tick-1)`. -/
def locate (pic : Picture K) (id : String) : String :=
  match Elem.nearListAt id {} 0 "" pic.elems with
  | some s => s!"{id} ({s})"
  | none => id

/-- The problems of the picture in words, each with the kind, the id and the text of its
element. -/
def problemTexts [Scalar K] (pic : Picture K) : List String :=
  pic.problems.map (·.textWith pic.describe)

/-- The picture with the change of style of the part `part` of the text of the node `id` changed
by `f` (from the empty change when the node has no change for the part yet). A part of the text
of a node has the id of the node, a `.`, and the name of the part. -/
def modifyPart (pic : Picture K) (id part : String) (f : StyleDelta → StyleDelta) : Picture K :=
  pic.modify id fun e => e.onElement fun
    | .leaf (.node n c t a st ls ps) =>
      .leaf (.node n c t a st ls
        (if (ps.lookup part).isSome then ps.map fun (k, d) => if k == part then (k, f d) else (k, d)
        else ps ++ [(part, f {})]))
    | e => e

/-- The ids of the parts of the texts of the nodes of the picture that have a change of style. -/
def partIds [Scalar K] (pic : Picture K) : List String :=
  pic.plan.marks.flatMap fun mk => mk.parts.map fun p => mk.id ++ "." ++ p.1

/-- The picture with each element whose id is `id` replaced by `e`. -/
def replace (pic : Picture K) (id : String) (e : Elem K) : Picture K := pic.modify id fun _ => e

end Picture

end PILean
