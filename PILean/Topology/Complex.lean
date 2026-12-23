/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Link

/-!
# Simplicial complexes in the plane

A `SimplicialComplex` is a list of points and a list of facets, each the increasing list of the
numbers of its vertices:

```
def K : SimplicialComplex where
  points := [(0, 0), (2, 0), (1, 2), (3, 2)]
  facets := [[0, 1, 2], [1, 3]]
```

Its faces are all nonempty parts of its facets, so it is closed under taking faces by construction
(`face_of_face`). The star and the link of a face, the skeletons and the barycentric subdivision are
computed exactly, and the drawing shows the faces: the triangles as one filled region, the edges,
and the vertices.

The complex is an abstract one with a point for each vertex. `overlaps` lists the pairs of facets
whose triangles or segments meet in more than a common face, and `problems` lists the errors in the
data, among them two vertices at one point and a triangle whose points are on one line. Both are
computed exactly. When both are empty and no facet has more than three vertices, the picture is the
geometric realization; this conclusion is not proved here. A facet with more than three vertices is
drawn by its edges and triangles, and `overlaps` does not speak about it.

## Main definitions

* `SimplicialComplex`, `faces`, `dim`, `fVector`, `euler`, `problems`, `overlaps`.
* `star`, `closedStar`, `linkOf`, `skeleton`, `barycentric`.
* `SimplicialComplex.draw`: the complex as an element of a picture, with marked families of faces.

## Main results

* `mem_faces`, `face_of_face`: the faces.
* `mem_star`, `mem_linkOf`: the star and the link of a face.
* `barycentric_points`: the vertices of the subdivision are the faces.
* `mem_lastOnly`, `lastOnly_pairwise`: the picture has each marked face one time.
-/

namespace PILean.Topology

open PILean.Picture PILean.Picture.Vec

/-- A simplicial complex with a point of the plane for each vertex. -/
structure SimplicialComplex where
  /-- The points of the vertices `0, 1, …`. -/
  points : List QPoint
  /-- The facets, each as the increasing list of its vertices. A smaller face of another facet can
  be in the list; it adds nothing. -/
  facets : List (List Nat)
  /-- The names of the vertices, as LaTeX; a vertex without a name has none in the picture. -/
  names : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- The parts of a list, each in the order of the list, with the empty one. -/
def parts : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (parts xs).map (x :: ·) ++ parts xs

/-- The parts of a list are its sublists. -/
theorem mem_parts {s t : List Nat} : s ∈ parts t ↔ s.Sublist t := by
  induction t generalizing s with
  | nil => simp [parts]
  | cons x xs ih =>
    simp only [parts, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨s', h, rfl⟩ | h)
      · exact h.cons_cons x
      · exact h.cons x
    · intro h
      cases h with
      | cons _ h => exact Or.inr h
      | cons_cons _ h => exact Or.inl ⟨_, h, rfl⟩

namespace SimplicialComplex

/-- The simplex put at its place: by dimension, and then in the order of the numbers. A simplex that
is there is not added. -/
def insertFace (s : List Nat) : List (List Nat) → List (List Nat)
  | [] => [s]
  | t :: ts =>
    if s = t then t :: ts
    else if s.length < t.length ∨ (s.length = t.length ∧ s < t) then s :: t :: ts
    else t :: insertFace s ts

/-- The members of the list after `insertFace` are the inserted simplex and the members before. -/
theorem mem_insertFace {s t : List Nat} {ts : List (List Nat)} :
    s ∈ insertFace t ts ↔ s = t ∨ s ∈ ts := by
  induction ts with
  | nil => simp [insertFace]
  | cons u ts ih =>
    simp only [insertFace]
    split
    · next h => subst h; simp
    · split
      · simp
      · simp only [List.mem_cons, ih]
        grind

/-- The faces: the nonempty parts of the facets, each one time, by dimension. -/
def faces (K : SimplicialComplex) : List (List Nat) :=
  ((K.facets.flatMap parts).filter (· ≠ [])).foldr insertFace []

/-- A face is a nonempty part of a facet. -/
theorem mem_faces (K : SimplicialComplex) (s : List Nat) :
    s ∈ K.faces ↔ s ≠ [] ∧ ∃ f ∈ K.facets, s.Sublist f := by
  have h : ∀ ts : List (List Nat), s ∈ ts.foldr insertFace [] ↔ s ∈ ts := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih => rw [List.foldr_cons, mem_insertFace, ih, List.mem_cons]
  rw [faces, h, List.mem_filter, List.mem_flatMap]
  simp only [mem_parts, decide_eq_true_eq]
  exact And.comm

/-- A nonempty part of a face is a face. -/
theorem face_of_face (K : SimplicialComplex) {s t : List Nat} (ht : t ∈ K.faces)
    (hs : s ≠ []) (h : s.Sublist t) : s ∈ K.faces := by
  rw [mem_faces] at ht ⊢
  obtain ⟨_, f, hf, htf⟩ := ht
  exact ⟨hs, f, hf, h.trans htf⟩

/-- The faces with `k + 1` vertices. -/
def facesOf (K : SimplicialComplex) (k : Nat) : List (List Nat) :=
  K.faces.filter (·.length = k + 1)

/-- The dimension; 0 for the empty complex. -/
def dim (K : SimplicialComplex) : Nat := (K.facets.map List.length).foldl max 0 - 1

/-- The numbers of faces of the dimensions `0, 1, …`. -/
def fVector (K : SimplicialComplex) : List Nat :=
  (List.range (K.dim + 1)).map fun k => (K.facesOf k).length

/-- The Euler characteristic: the faces with an odd number of vertices, less those with an even
one. -/
def euler (K : SimplicialComplex) : Int :=
  (K.faces.map fun s => if s.length % 2 = 1 then (1 : Int) else -1).sum

/-- What is wrong with the data: a facet that is empty or not increasing, a vertex without a point,
a triangle whose three points are on one line, a facet that is in the list two times, a point that
is no face, or two vertices at one point. -/
def problems (K : SimplicialComplex) : List String :=
  let n := K.points.length
  let facets := K.facets.filterMap fun f =>
    if f = [] ∨ !(f.zip (f.drop 1)).all (fun (a, b) => a < b) then
      some s!"the facet {f} is not an increasing list"
    else if f.any (n ≤ ·) then some s!"the facet {f} has a vertex without a point"
    else match f.map (K.points.getD · (0, 0)) with
      | [a, b, c] =>
        if vcross (vsub b a) (vsub c a) = 0 then
          some s!"the points of the triangle {f} are on one line"
        else none
      | _ => none
  let repeated := K.facets.eraseDups.filterMap fun f =>
    if K.facets.count f ≠ 1 then some s!"the facet {f} is in the list {K.facets.count f} times"
    else none
  let used := K.facets.flatten
  let points := (List.range n).filterMap fun i =>
    if !used.contains i then some s!"the point {i} is in no facet"
    else if K.points.count (K.points.getD i default) ≠ 1 then
      some s!"the point {i} is that of another vertex"
    else none
  facets ++ repeated ++ points

/-! ### Stars and links -/

/-- The union of two increasing lists, increasing. -/
def union (s t : List Nat) : List Nat := t.foldr insert_ s
where
  /-- The number put at its place, one time. -/
  insert_ (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insert_ x ys

/-- The star of the simplex `s`: the faces that have `s` as a face. -/
def star (K : SimplicialComplex) (s : List Nat) : List (List Nat) :=
  K.faces.filter (s.isSublist ·)

/-- The closed star of `s`: the faces of the faces in the star of `s`. -/
def closedStar (K : SimplicialComplex) (s : List Nat) : List (List Nat) :=
  let near := K.star s
  K.faces.filter fun t => near.any (t.isSublist ·)

/-- The link of `s`: the faces without a vertex of `s` that make a face together with `s`. -/
def linkOf (K : SimplicialComplex) (s : List Nat) : List (List Nat) :=
  K.faces.filter fun t => t.all (!s.contains ·) ∧ union s t ∈ K.faces

/-- A simplex is in the star of `s` when it is a face that has `s` as a face. -/
theorem mem_star (K : SimplicialComplex) (s t : List Nat) :
    t ∈ K.star s ↔ t ∈ K.faces ∧ s.Sublist t := by
  simp [star, List.isSublist_iff_sublist]

/-- A simplex is in the closed star of `s` when it is a face of a face that has `s` as a face. -/
theorem mem_closedStar (K : SimplicialComplex) (s t : List Nat) :
    t ∈ K.closedStar s ↔ t ∈ K.faces ∧ ∃ u ∈ K.faces, s.Sublist u ∧ t.Sublist u := by
  simp only [closedStar, List.mem_filter, List.any_eq_true, mem_star,
    List.isSublist_iff_sublist, and_assoc]

/-- A simplex is in the link of `s` when it is a face, it has no vertex of `s`, and the two make a
face together. -/
theorem mem_linkOf (K : SimplicialComplex) (s t : List Nat) :
    t ∈ K.linkOf s ↔ t ∈ K.faces ∧ (∀ x ∈ t, x ∉ s) ∧ union s t ∈ K.faces := by
  simp [linkOf]

/-- The complex of the faces with at most `k + 1` vertices. -/
def skeleton (K : SimplicialComplex) (k : Nat) : SimplicialComplex :=
  { K with facets := K.faces.filter (·.length ≤ k + 1) }

/-! ### The barycentric subdivision -/

/-- The middle of the points of a face. -/
def barycenter (K : SimplicialComplex) (s : List Nat) : QPoint :=
  let sum := s.foldl (fun p i => vadd p (K.points.getD i (0, 0))) (0, 0)
  vsmul (1 / (s.length : Rat)) sum

/-- The full chains of faces that end with `s`: each has one face of each dimension up to that of
`s`. `fuel` is at least the number of vertices of `s`. -/
def chains : Nat → List Nat → List (List (List Nat))
  | 0, _ => []
  | fuel + 1, s =>
    if s.length ≤ 1 then [[s]]
    else ((parts s).filter (·.length + 1 = s.length)).flatMap fun t =>
      (chains fuel t).map (· ++ [s])

/-- The barycentric subdivision: a vertex for each face, at its barycenter, and a facet for each
full chain of faces of a facet. The vertices are numbered as `faces` lists them, by dimension. -/
def barycentric (K : SimplicialComplex) : SimplicialComplex where
  points := K.faces.map K.barycenter
  facets := K.facets.flatMap fun f => (chains f.length f).map fun c => c.map K.faces.idxOf

/-- The vertices of the subdivision are the faces: the vertex number `i` is at the barycenter of the
face number `i`. -/
theorem barycentric_points (K : SimplicialComplex) (i : Nat) :
    K.barycentric.points[i]? = K.faces[i]?.map K.barycenter := by
  simp [barycentric]

/-! ### Overlaps -/

/-- True if the line through `p` and `q` shows that the simplices with the vertices `s` and `t` meet
in the simplex of their common vertices: they are on two sides of it, and on the line itself they
have the common vertices alone in common. -/
def separates (p q : QPoint) (s t : List QPoint) : Bool :=
  let d := vsub q p
  let height := fun (x : QPoint) => vcross d (vsub x p)
  let along := fun (x : QPoint) => vdot d (vsub x p)
  let sides := (s.all (0 ≤ height ·) && t.all (height · ≤ 0)) ||
    (s.all (height · ≤ 0) && t.all (0 ≤ height ·))
  let on := fun (xs : List QPoint) => (xs.filter (height · = 0)).map along
  let range := fun (xs : List Rat) => match xs with
    | [] => none
    | x :: xs => some (xs.foldl min x, xs.foldl max x)
  sides && match range (on s), range (on t) with
    | some (a, b), some (c, e) =>
      let lo := max a c
      let hi := min b e
      hi < lo || range (on (s.filter t.contains)) == some (lo, hi)
    | _, _ => true

/-- The pairs of facets with at most three vertices that meet in more than a common face, by their
numbers. The lines through two of the vertices are tried; two convex polygons with a separating line
have one of this kind. The list is about data without `problems`: it does not find two vertices at
one point or a triangle whose points are on one line. -/
def overlaps (K : SimplicialComplex) : List (Nat × Nat) :=
  let n := K.facets.length
  let corners := fun i => (K.facets.getD i []).map fun v => K.points.getD v (0, 0)
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    let s := corners i
    let t := corners j
    let all := s ++ t
    if i < j ∧ s.length ≤ 3 ∧ t.length ≤ 3 ∧
        !(all.any fun p => all.any fun q => p ≠ q && separates p q s t) then some (i, j)
    else none

/-! ### The drawing -/

section Draw

variable {F : Type} [Scalar F]

/-- The faces with the dimension `k` in a list of faces, as lists of points. -/
def cornersOf (K : SimplicialComplex) (fs : List (List Nat)) (k : Nat) : List (List QPoint) :=
  (fs.filter (·.length = k + 1)).map fun s => s.map fun i => K.points.getD i (0, 0)

/-- The region of the triangles of a list of faces, as one path with a subpath for each. -/
def triangles (K : SimplicialComplex) (fs : List (List Nat)) : Picture.Path (Coord F) :=
  .segs (withReduced (K.cornersOf fs 2) (·.flatMap fun ps => match ps with
    | [a, b, c] =>
      -- all in one direction round, so that the region of each is filled
      let (b, c) := if vcross (vsub b a) (vsub c a) < 0 then (c, b) else (b, c)
      [.move (pt a), .line (pt b), .line (pt c), .line (pt a)]
    | _ => []))

/-- The parts of the drawing of a list of faces: the region of the triangles, the edges, and the
dots of the vertices. `tint` is the ink whose tint fills the triangles. -/
def drawFaces (K : SimplicialComplex) (fs : List (List Nat)) (ink : Option Ink) (tint : Ink)
    (width : Rat) : List (Elem F) × List (Elem F) × List (Elem F) :=
  let ground := if (K.cornersOf fs 2).isEmpty then [] else [fill (K.triangles fs) tint]
  let edges := withReduced (K.cornersOf fs 1) (·.filterMap fun ps => match ps with
    | [a, b] => some (LinkDiagram.inked ink (segment (pt a) (pt b) |>.width width))
    | _ => none)
  let dots := withReduced (K.cornersOf fs 0) (·.filterMap fun ps => match ps with
    | [a] => some (LinkDiagram.inked ink (dot (pt a)))
    | _ => none)
  (ground, edges, dots)

/-- The families of faces without the faces that a later family has. -/
def lastOnly : List (List (List Nat) × Ink) → List (List (List Nat) × Ink)
  | [] => []
  | (fs, ink) :: rest =>
    (fs.filter fun s => !rest.any (·.1.contains s), ink) :: lastOnly rest

/-- `lastOnly` loses no face and adds none. -/
theorem mem_lastOnly (ms : List (List (List Nat) × Ink)) (s : List Nat) :
    (∃ m ∈ lastOnly ms, s ∈ m.1) ↔ ∃ m ∈ ms, s ∈ m.1 := by
  induction ms with
  | nil => simp [lastOnly]
  | cons m rest ih =>
    obtain ⟨fs, ink⟩ := m
    simp only [lastOnly, List.mem_cons, exists_eq_or_imp, ih, List.mem_filter, Bool.not_eq_true',
      List.any_eq_false, List.contains_iff_mem]
    grind

/-- No face is in two of the families that `lastOnly` gives. -/
theorem lastOnly_pairwise (ms : List (List (List Nat) × Ink)) :
    (lastOnly ms).Pairwise fun m m' => ∀ s ∈ m.1, s ∉ m'.1 := by
  induction ms with
  | nil => simp [lastOnly]
  | cons m rest ih =>
    obtain ⟨fs, ink⟩ := m
    refine List.pairwise_cons.2 ⟨fun m' hm' s hs hs' => ?_, ih⟩
    obtain ⟨r, hr, h⟩ := (mem_lastOnly rest s).1 ⟨m', hm', hs'⟩
    simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at hs
    exact hs.2 r hr h

/-- The side of the vertex number `i` for its name: the one that is farthest from the directions of
the edges at the vertex, with the greatest cosine of its angle to one of them. -/
def sideOf (K : SimplicialComplex) (i : Nat) : Side × Rat :=
  let p := K.points.getD i (0, 0)
  let edges := (K.facesOf 1).filterMap fun s => match s with
    | [a, b] => if a = i then some b else if b = i then some a else none
    | _ => none
  let ways := edges.map fun j =>
    let d := vsub (K.points.getD j (0, 0)) p
    vsmul (1 / max (approxSqrt (vnormSq d)) (1 / 1000)) d
  let sides : List (Side × QPoint) := [(.right, (1, 0)), (.above, (0, 1)), (.left, (-1, 0)),
    (.below, (0, -1)), (.aboveRight, (5 / 7, 5 / 7)), (.aboveLeft, (-5 / 7, 5 / 7)),
    (.belowLeft, (-5 / 7, -5 / 7)), (.belowRight, (5 / 7, -5 / 7))]
  -- the greatest cosine of the angle to an edge
  let near := fun (u : QPoint) => ways.foldl (fun m d => max m (vdot u d)) (-1)
  (sides.foldl (init := (Side.right, (2 : Rat))) fun best (s, u) =>
    if near u < best.2 then (s, near u) else best)

/-- The complex as an element of a picture: its triangles tinted, its edges, its vertices, and the
names of the vertices. `marked` has families of faces, each drawn in its ink: for example
`[(K.closedStar [0], .accent 0), (K.linkOf [0], .accent 1)]`. Each face is drawn one time, in the
ink of the last family that has it, and the triangles in no family are gray when there are families.
`vertices := false` draws no dots, for a complex with many edges at a vertex, whose lines cover the
dot. -/
def draw (K : SimplicialComplex) (marked : List (List (List Nat) × Ink) := [])
    (vertices : Bool := true) : Elem F :=
  let others := K.faces.filter fun s => !marked.any (·.1.contains s)
  let parts := K.drawFaces (F := F) others none (if marked.isEmpty then .accent 0 else .faint)
      (3 / 5) ::
    (lastOnly marked).map fun (fs, ink) => K.drawFaces (F := F) fs (some ink) ink (9 / 5)
  let texts := (List.range K.names.length).filterMap fun i =>
    let s := K.names.getD i ""
    let p := K.points.getD i (0, 0)
    if s = "" then none
    else
      let (side, near) := K.sideOf i
      let (dx, dy) := side.dir
      -- between two edges with a small angle the name is farther away
      let far : Rat := if near < 7 / 10 then 8 else 14
      withReduced (p, far * dx, far * dy) fun (p, out) =>
        some (node "" s |>.pos (.nudge (pt p) out))
  scope (parts.flatMap (·.1) ++ parts.flatMap (·.2.1) ++
    (if vertices then parts.flatMap (·.2.2) else []) ++ texts)

end Draw

end SimplicialComplex

end PILean.Topology
