/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Topology.Surface

/-!
# Polygons with identified edges

An `EdgeWord` says how the edges of a polygon are glued: the names of the edges in the order of the
boundary, counterclockwise, with an exponent `-1` where the arrow of an edge goes clockwise. It is
written as a product:

```
def torus : EdgeWord := side "a" * side "b" * (side "a")⁻¹ * (side "b")⁻¹
```

Two edges with one name are identified along their arrows. The corners that this identifies, the
Euler characteristic and the orientability of the result are computed from the word, and the kernel
decides them. `EdgeWord.surface?` gives the closed surface with these invariants; that the glued
polygon is this surface is the classification of closed surfaces, which is not proved here.

The arrows and the names that are drawn are those of the word (`EdgeWord.arrows_length`). The
corners are rational points of a circle near those of a regular polygon.

## Main definitions

* `EdgeWord`, `side`: the words, with their product and inverse.
* `EdgeWord.corners`, `vertices`, `euler`, `orientable`, `surface?`, `Glued`.
* `EdgeWord.sphere`, `torus`, `kleinBottle`, `projectivePlane`, `orientableWord`,
  `nonorientableWord`.
* `EdgeWord.draw`: the polygon as an element of a picture.

## Main results

* `EdgeWord.inv_inv`: the inverse of the inverse.
* `EdgeWord.standard_surfaces`: the surfaces of the words with a name.
-/

namespace PILean.Topology

open PILean.Picture PILean.Picture.Vec

/-- A word in named edges and their inverses: the boundary of a polygon, counterclockwise. -/
structure EdgeWord where
  /-- The names, each with true where the arrow of the edge goes counterclockwise. -/
  edges : List (String × Bool)
  deriving DecidableEq, Repr, Inhabited

/-- The word of one edge with the name `a`. -/
def side (a : String) : EdgeWord := ⟨[(a, true)]⟩

instance : One EdgeWord := ⟨⟨[]⟩⟩
instance : Mul EdgeWord := ⟨fun u v => ⟨u.edges ++ v.edges⟩⟩
instance : Inv EdgeWord := ⟨fun w => ⟨(w.edges.map fun (a, b) => (a, !b)).reverse⟩⟩

namespace EdgeWord

/-- The product of the words in the list. -/
def product (ws : List EdgeWord) : EdgeWord := ws.foldl (· * ·) 1

/-- The commutator `u v u⁻¹ v⁻¹`. -/
def commutator (u v : EdgeWord) : EdgeWord := u * v * u⁻¹ * v⁻¹

/-- The inverse of the inverse is the word. -/
theorem inv_inv (w : EdgeWord) : w⁻¹⁻¹ = w := by
  obtain ⟨es⟩ := w
  change EdgeWord.mk (((es.map _).reverse.map _).reverse) = _
  simp [Function.comp_def]

/-! ### Words with a name -/

/-- The sphere, `a a⁻¹`. -/
def sphere : EdgeWord := side "a" * (side "a")⁻¹

/-- The torus, `a b a⁻¹ b⁻¹`. -/
def torus : EdgeWord := side "a" * side "b" * (side "a")⁻¹ * (side "b")⁻¹

/-- The Klein bottle, `a b a⁻¹ b`. -/
def kleinBottle : EdgeWord := side "a" * side "b" * (side "a")⁻¹ * side "b"

/-- The projective plane as a square, `a b a b`. -/
def projectivePlane : EdgeWord := side "a" * side "b" * side "a" * side "b"

/-- The name with the index `i`, as LaTeX: `a_1`, and `a_{10}` for an index with more digits. -/
def indexed (a : String) (i : Nat) : String := if i < 10 then s!"{a}_{i}" else s!"{a}_\{{i}}"

/-- The orientable surface of genus `g`: the product of the commutators of `aᵢ` and `bᵢ`. -/
def orientableWord (g : Nat) : EdgeWord :=
  product ((List.range g).map fun i =>
    commutator (side (indexed "a" (i + 1))) (side (indexed "b" (i + 1))))

/-- The surface with `k` crosscaps: the product of the squares of `aᵢ`. -/
def nonorientableWord (k : Nat) : EdgeWord :=
  product ((List.range k).map fun i => side (indexed "a" (i + 1)) * side (indexed "a" (i + 1)))

/-! ### Invariants -/

/-- The number of edges of the polygon, which is the number of its corners. -/
def size (w : EdgeWord) : Nat := w.edges.length

/-- The names of the edges, each one time, in the order of the word. -/
def names (w : EdgeWord) : List String := (w.edges.map (·.1)).eraseDups

/-- True if each name is that of two edges, so that the result has no boundary. -/
def closed (w : EdgeWord) : Bool := w.names.all fun a => (w.edges.map (·.1)).count a == 2

/-- The corners at the start and at the end of the arrow of the edge number `k`. The edge `k` is
between the corners `k` and `k + 1`. -/
def arrow (w : EdgeWord) (k : Nat) : Nat × Nat :=
  let next := (k + 1) % w.size
  if (w.edges.getD k default).2 then (k, next) else (next, k)

/-- The pairs of edges with one name. -/
def pairs (w : EdgeWord) : List (Nat × Nat) :=
  (List.range w.size).flatMap fun i => (List.range w.size).filterMap fun j =>
    if i < j ∧ (w.edges.getD i default).1 = (w.edges.getD j default).1 then some (i, j) else none

/-- The numbers with each `b` made `a`. -/
def merge (cs : List Nat) (x y : Nat) : List Nat :=
  let a := cs.getD x 0
  let b := cs.getD y 0
  cs.map fun c => if c = max a b then min a b else c

/-- For each corner the least corner that is identified with it. -/
def corners (w : EdgeWord) : List Nat :=
  w.pairs.foldl (init := List.range w.size) fun cs (i, j) =>
    let (a, b) := w.arrow i
    let (c, d) := w.arrow j
    merge (merge cs a c) b d

/-- The two arrows of each pair start at one point and end at one point of the result. -/
def Glued (w : EdgeWord) : Prop :=
  ∀ p ∈ w.pairs, w.corners[(w.arrow p.1).1]? = w.corners[(w.arrow p.2).1]? ∧
    w.corners[(w.arrow p.1).2]? = w.corners[(w.arrow p.2).2]?

instance (w : EdgeWord) : Decidable w.Glued := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- The number of points of the result that come from corners. -/
def vertices (w : EdgeWord) : Nat := w.corners.eraseDups.length

/-- The Euler characteristic of the result: its vertices, less its edges, and one face. -/
def euler (w : EdgeWord) : Int := w.vertices - w.names.length + 1

/-- True if the result can be oriented: the arrows of each pair go round the polygon in opposite
directions. -/
def orientable (w : EdgeWord) : Bool :=
  w.pairs.all fun (i, j) => (w.edges.getD i default).2 != (w.edges.getD j default).2

/-- The closed surface with the Euler characteristic and the orientability of the result, when each
name is that of two edges. -/
def surface? (w : EdgeWord) : Option ClosedSurface :=
  if !w.closed || w.size == 0 then none
  else if w.orientable then some ⟨((2 - w.euler) / 2).toNat, 0⟩
  else some ⟨0, (2 - w.euler).toNat⟩

/-- The surfaces of the words with a name, and of the standard words up to six handles or
crosscaps. -/
theorem standard_surfaces :
    sphere.surface? = some ⟨0, 0⟩ ∧ torus.surface? = some ⟨1, 0⟩ ∧
      kleinBottle.surface? = some ⟨0, 2⟩ ∧ projectivePlane.surface? = some ⟨0, 1⟩ ∧
      (∀ g ∈ [1, 2, 3, 4, 5, 6], (orientableWord g).surface? = some ⟨g, 0⟩ ∧
        (orientableWord g).vertices = 1) ∧
      ∀ k ∈ [1, 2, 3, 4, 5, 6], (nonorientableWord k).surface? = some ⟨0, k⟩ ∧
        (nonorientableWord k).vertices = 1 := by
  decide +kernel

/-! ### The drawing -/

/-- The corner number `k` of the polygon: the corners of a square for four edges, two opposite
points for two edges, and else points of the unit circle. The edge number 0 is at the bottom. -/
def cornerPoint (w : EdgeWord) (k : Nat) : QPoint :=
  let n := w.size
  if n = 4 then
    match k % 4 with
    | 0 => (-1, -1) | 1 => (1, -1) | 2 => (1, 1) | _ => (-1, 1)
  else vsmul (5 / 4) (circlePoint (3 / 4 + ((k : Rat) - 1 / 2) / n))

/-- The edge number `k` in the direction of its arrow. An edge of a polygon with two edges is half
of a circle, and else an edge is a segment. -/
def edgeCurve (w : EdgeWord) (k : Nat) : List Cubic :=
  let p := w.cornerPoint k
  let q := w.cornerPoint ((k + 1) % w.size)
  let zs : List Cubic :=
    if w.size ≤ 2 then
      let side : QPoint := if k = 0 then (0, -5 / 4) else (0, 5 / 4)
      let across : QPoint := if k = 0 then (1, 0) else (-1, 0)
      [smooth p side side across, smooth side across q (-side.1, -side.2)]
    else [smooth p (vsub q p) q (vsub q p)]
  if (w.edges.getD k default).2 then zs else zs.reverse.map Cubic.reverse

/-- The middle of the edge number `k` and the direction of its arrow there. -/
def edgeMid (w : EdgeWord) (k : Nat) : QPoint × QPoint :=
  match w.edgeCurve k with
  | [z] => (z.mid, z.midDir)
  | [y, z] => (y.b, vsub z.c y.b)
  | _ => ((0, 0), (1, 0))

section Draw

variable {K : Type} [Scalar K]

/-- The inks of the names: the accents for up to three names, and else the six series colors of the
theme. From the seventh name on the colors repeat. -/
def inks (w : EdgeWord) : List Ink :=
  if w.names.length ≤ 3 then [.accent 0, .accent 1, .accent 2]
  else (List.range 6).map .series

/-- The inks of the classes of corners. -/
def cornerInks : List Ink := [.ink, .series 1, .series 3, .series 4, .faint]

/-- The arrows of the edges, in the order of the word: each a tip at the middle of its edge, in the
direction that the word gives. -/
def arrows (w : EdgeWord) (ink : Nat → Option Ink) : List (Elem K) :=
  (List.range w.size).map fun k =>
    let (m, d) := w.edgeMid k
    let step := vsmul (1 / 16 / max (approxSqrt (vnormSq d)) (1 / 100)) d
    LinkDiagram.inked (ink k) <| line (vsub m step) (vadd m step)
      |>.tips { head := [{ kind := .stealth, length := some 8, width := some 6 }] }

/-- There is one arrow for each edge. -/
theorem arrows_length (w : EdgeWord) (ink : Nat → Option Ink) :
    (w.arrows (K := K) ink).length = w.size := by
  simp [arrows]

/-- The polygon as an element of a picture, about `5 / 2` units wide: each edge with its arrow and
its name. The edges that are identified have one name, one color and one kind of line.

* `palette` has the inks of the names, in turn (`EdgeWord.inks`); with none, the edges take the ink
  of the scope. When there are more names than inks, the colors repeat, and the lines of the second
  round are dashed and those of the third one dotted (`LinkDiagram.inRound`). With the inks of
  `EdgeWord.inks` this tells 18 names apart. After that only the names decide.
* `corners` marks the corners. The corners that are identified have one mark: dots in five colors
  for the first five classes, and rings in these colors for the next five. After ten classes the
  marks repeat, and `EdgeWord.corners` decides.
* `tint` tints the polygon. -/
def draw (w : EdgeWord) (palette : List Ink := w.inks) (corners : Bool := true)
    (tint : Option Ink := none) : Elem K :=
  let number := fun k => w.names.idxOf (w.edges.getD k default).1
  let ink := fun k => LinkDiagram.inkOf palette (number k)
  let around := (List.range w.size).flatMap fun k =>
    let zs := w.edgeCurve k
    if (w.edges.getD k default).2 then zs else zs.reverse.map Cubic.reverse
  let ground : List (Elem K) := match tint with
    | some i => [fill (Cubic.path around) i]
    | none => []
  let lines := (List.range w.size).map fun k => LinkDiagram.inked (ink k) <|
    LinkDiagram.inRound palette (number k) <|
    if w.size ≤ 2 then (Picture.draw (Cubic.path (w.edgeCurve k)) : Elem K)
    else
      let (a, b) := w.arrow k
      line (w.cornerPoint a) (w.cornerPoint b)
  let texts := (List.range w.size).map fun k =>
    let (m, _) := w.edgeMid k
    let out := vsmul (12 / max (approxSqrt (vnormSq m)) (1 / 100)) m
    let e : Elem K := withReduced (m, out) fun (m, out) =>
      node "" s!"${(w.edges.getD k default).1}$" |>.pos (.nudge (pt m) out)
    match ink k with
    | some i => e.textInk i
    | none => e
  let classes := w.corners.eraseDups
  let dots := if corners then (List.range w.size).map fun k =>
      let class_ := classes.idxOf (w.corners.getD k 0)
      let mark : QPoint → Elem K :=
        if class_ / cornerInks.length % 2 = 0 then spot else openSpot
      LinkDiagram.inked (LinkDiagram.inkOf cornerInks class_) (mark (w.cornerPoint k))
    else []
  .scope { style := { width := some (7 / 5) } } (ground ++ lines ++ w.arrows ink ++ texts ++ dots)

end Draw

end EdgeWord

end PILean.Topology
