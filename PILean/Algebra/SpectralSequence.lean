/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.Basic
import PILean.Picture.Build

/-!
# Pages of a spectral sequence

A `SpectralSequence` is given by the generators of its first page and by its differentials. The
later pages are computed. The Serre spectral sequence of the fibration `S¹ → S⁵ → ℂP²`:

```
def hopf : SpectralSequence where
  classes := [("1", (0, 0)), ("x", (2, 0)), ("x^2", (4, 0)),
    ("e", (0, 1)), ("ex", (2, 1)), ("ex^2", (4, 1))]
  differentials := [⟨2, "e", "x", 1⟩, ⟨2, "ex", "x^2", 1⟩]
  converged := true

#eval hopf.problems           -- []
example : Picture Rat := { elems := hopf.row }
```

## Conventions

`Grading` fixes the bidegree of the differential `d_r`: `(r, 1 - r)` for the cohomological grading,
`(-r, r - 1)` for the homological one, and `(-1, r)` for the grading of Adams, where the first
number is the stem `t - s` and the second one the filtration `s`.

## What is exact

A class generates a cyclic group: ℤ, or ℤ/n for a class of the order `n`. A differential sends a
generator to a multiple of a generator. On each page a class stands for the subquotient `kℤ / iℤ` of
its first group, the `State`. `kernelGen_spec` and `image_spec` prove that the arithmetic of the
next page is that of the kernel and of the image, and `SpectralSequence.page_stable` that a page
without differentials is followed by an equal page.

`SpectralSequence.problems` decides the rest: that each differential has the bidegree of its page,
is defined on the orders, meets classes that are still there, and that `d ∘ d = 0`. The library does
not know where the differentials come from, and it does not solve extension problems: an extension
line is a statement of the author, whose total degree is checked.

The library does not know either if the list of the differentials is complete. The last page has the
title `E_\infty` only when the author says so with `converged := true`.

A sum of groups in one place is given by several classes there, and a differential joins one class
with one class: a differential with a larger matrix must be brought to this form by a choice of
generators.

## Main definitions

* `Grading`, `SpectralSequence`, `Differential`, `ClassLine`.
* `SpectralSequence.state`, `SpectralSequence.problems`, `SpectralSequence.lastPage`.
* `SpectralPage`, `SpectralSequence.page`, `SpectralPage.of`: the data of one page.
* `SpectralPage.draw`, `SpectralSequence.draw`, `SpectralSequence.row`: the pictures.

## Main results

* `kernelGen_spec`, `image_spec`: the kernel and the image of a differential.
* `SpectralSequence.page_stable`: without a differential nothing changes.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Topology

/-! ### Gradings -/

/-- The convention for the bidegrees. -/
inductive Grading where
  /-- `E_r^{p,q}`, with `d_r` of the bidegree `(r, 1 - r)`. -/
  | cohomological
  /-- `E^r_{p,q}`, with `d^r` of the bidegree `(-r, r - 1)`. -/
  | homological
  /-- `E_r^{s,t}` drawn with the stem `t - s` to the right and `s` upward: `d_r` has the bidegree
  `(-1, r)`. -/
  | adams
  deriving DecidableEq, Repr, Inhabited

namespace Grading

/-- The bidegree of the differential of the page `r`. -/
def shift (g : Grading) (r : Nat) : Int × Int :=
  match g with
  | .cohomological => (r, 1 - r)
  | .homological => (-r, r - 1)
  | .adams => (-1, r)

/-- The total degree. -/
def total (g : Grading) (p : Int × Int) : Int :=
  match g with
  | .cohomological | .homological => p.1 + p.2
  | .adams => p.1

/-- A differential changes the total degree by 1 in the cohomological grading, and by -1 in the
other two. -/
theorem total_shift (g : Grading) (r : Nat) (p : Int × Int) :
    g.total (p.1 + (g.shift r).1, p.2 + (g.shift r).2) =
      g.total p + if g = .cohomological then 1 else -1 := by
  cases g <;> simp [total, shift] <;> omega

/-- The name of a page as a formula. -/
def pageTex (g : Grading) (r : String) : String :=
  match g with
  | .cohomological => s!"E_\{{r}}^\{p,q}"
  | .homological => s!"E^\{{r}}_\{p,q}"
  | .adams => s!"E_\{{r}}^\{s,t}"

/-- The name of the differential of a page. -/
def differentialTex (g : Grading) (r : Nat) : String :=
  match g with
  | .homological => s!"d^\{{r}}"
  | _ => s!"d_\{{r}}"

/-- The names of the two axes. -/
def axes : Grading → String × String
  | .adams => ("t-s", "s")
  | _ => ("p", "q")

end Grading

/-! ### Kernels and images of cyclic groups -/

/-- The least positive `l` with `n ∣ l c`: the kernel of the multiplication by `c` from ℤ to ℤ/n is
`l ℤ`. For `n = 0`, the target ℤ, it is 0 or, for `c = 0`, it is 1. -/
def kernelGen (n c : Nat) : Nat := if n = 0 ∧ c = 0 then 1 else n / Nat.gcd n c

/-- **The kernel**: `t c` is zero in ℤ/n exactly when `kernelGen n c` divides `t`. -/
theorem kernelGen_spec (n c t : Nat) : n ∣ t * c ↔ kernelGen n c ∣ t := by
  unfold kernelGen
  split
  · next h => simp [h.1, h.2]
  · next h =>
    have hg : 0 < Nat.gcd n c := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Nat.gcd_pos_of_pos_right _ (by omega)
      · exact Nat.gcd_pos_of_pos_left _ h0
    have hc := Nat.coprime_div_gcd_div_gcd hg
    constructor
    · intro hd
      refine hc.dvd_of_dvd_mul_right ?_
      rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right n c)]
      exact Nat.div_dvd_div (Nat.gcd_dvd_left n c) hd
    · rintro ⟨u, rfl⟩
      obtain ⟨m, hm⟩ := Nat.gcd_dvd_right n c
      refine ⟨u * m, ?_⟩
      have hn := Nat.div_mul_cancel (Nat.gcd_dvd_left n c)
      calc n / Nat.gcd n c * u * c = n / Nat.gcd n c * u * (Nat.gcd n c * m) := by rw [← hm]
        _ = n / Nat.gcd n c * Nat.gcd n c * (u * m) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = n * (u * m) := by rw [hn]

/-- The greatest common divisor is a combination of the two numbers. -/
theorem exists_gcd (a b : Nat) : ∃ x y : Int, (Nat.gcd a b : Int) = a * x + b * y := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n _ ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨y - (n / m : Nat) * x, x, ?_⟩
    rw [Nat.gcd_rec, h]
    have hd : (n : Int) = m * (n / m : Nat) + (n % m : Nat) := by
      exact_mod_cast (Nat.div_add_mod n m).symm
    generalize ((n / m : Nat) : Int) = q at *
    generalize ((n % m : Nat) : Int) = r at *
    rw [hd]
    grind

/-- **The image**: the multiples of `c` in ℤ/n are the classes of the multiples of `gcd c n`. -/
theorem image_spec (n c z : Nat) :
    (∃ x y : Int, (z : Int) = c * x + n * y) ↔ Nat.gcd c n ∣ z := by
  constructor
  · rintro ⟨x, y, h⟩
    refine Int.natCast_dvd_natCast.1 (h ▸ Int.dvd_add ?_ ?_)
    · exact Int.dvd_trans (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left c n)) (Int.dvd_mul_right _ _)
    · exact Int.dvd_trans (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right c n))
        (Int.dvd_mul_right _ _)
  · rintro ⟨k, rfl⟩
    obtain ⟨x, y, h⟩ := exists_gcd c n
    refine ⟨x * k, y * k, ?_⟩
    rw [Int.natCast_mul, h]
    grind

/-- What is left of a class: the subquotient `gen ℤ / rel ℤ` of the first group of the class, where
`gen` divides `rel`. For `rel = 0` it is infinite. -/
structure State where
  /-- The multiple of the class that generates what is left. -/
  gen : Nat
  /-- The multiple of the class that is zero. -/
  rel : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The order of what is left; 0 for the infinite group. -/
def State.order (s : State) : Nat := s.rel / s.gen

/-- True if something is left. -/
def State.alive (s : State) : Bool := s.gen != 0 && s.gen != s.rel

/-! ### Spectral sequences -/

/-- The differential of the page `page` that sends the generator of what is left of `source` to
`coeff` times the generator of what is left of `target`. -/
structure Differential where
  /-- The number of the page. -/
  page : Nat
  /-- The name of the source. -/
  source : String
  /-- The name of the target. -/
  target : String
  /-- The coefficient; its sign has no effect on the pages. -/
  coeff : Int := 1
  deriving DecidableEq, Repr, Inhabited

/-- A line between two classes that is not a differential. -/
structure ClassLine where
  /-- The name of the first class. -/
  source : String
  /-- The name of the second class. -/
  target : String
  /-- The bidegree of a product, as from `x` to `h x`: the line is on every page that has both
  classes. Without it the line is an extension, between classes of one total degree, and it is on
  the last page. -/
  degree : Option (Int × Int) := none
  deriving DecidableEq, Repr, Inhabited

/-- A spectral sequence of cyclic groups. The names of the classes are formulas. -/
structure SpectralSequence where
  /-- The convention for the bidegrees. -/
  grading : Grading := .cohomological
  /-- The number of the first page. -/
  first : Nat := 2
  /-- The generators of the first page, with their places. -/
  classes : List (String × (Int × Int))
  /-- The orders of the classes that generate a finite group. -/
  orders : List (String × Nat) := []
  /-- The differentials. -/
  differentials : List Differential := []
  /-- Extensions and products. -/
  lines : List ClassLine := []
  /-- The statement of the author that `differentials` has all differentials that are not zero. Then
  the last page is `E_\infty`, and its title says so. -/
  converged : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace SpectralSequence

/-- The state of the class `x` on the next page, when `s` gives the states on this page and `ds` are
its differentials: the kernel of the differential from `x` modulo the image of the one to `x`. -/
def next (ds : List Differential) (s : String → State) (x : String) : State :=
  let k := match ds.find? (·.source = x) with
    | some d => kernelGen (s d.target).order d.coeff.natAbs
    | none => 1
  let i := match ds.find? (·.target = x) with
    | some d => (s x).gen * Nat.gcd d.coeff.natAbs (s x).order
    | none => (s x).rel
  ⟨(s x).gen * k, i⟩

/-- The state of the class `x` after `n` pages. -/
def stateAfter (E : SpectralSequence) : Nat → String → State
  | 0, x => ⟨1, (E.orders.lookup x).getD 0⟩
  | n + 1, x => next (E.differentials.filter (·.page = E.first + n)) (E.stateAfter n) x

/-- The state of the class `x` on the page `r`. -/
def state (E : SpectralSequence) (r : Nat) (x : String) : State := E.stateAfter (r - E.first) x

/-- The number of the last page that is computed: one more than the last page with a differential of
the list. By `page_stable`, the list gives no other page after it. -/
def lastPage (E : SpectralSequence) : Nat :=
  (E.differentials.map (·.page + 1)).foldl max E.first

/-- **Without a differential on the page `r`, the next page is equal.** -/
theorem page_stable (E : SpectralSequence) {r : Nat} (hr : E.first ≤ r)
    (h : ∀ d ∈ E.differentials, d.page ≠ r) (x : String) : E.state (r + 1) x = E.state r x := by
  have h₁ : r + 1 - E.first = (r - E.first) + 1 := by omega
  have h₂ : E.differentials.filter (·.page = E.first + (r - E.first)) = [] := by
    simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
    intro d hd
    have := h d hd
    omega
  simp [state, h₁, stateAfter, next, h₂]

/-- What is wrong with the differential, in words. -/
def problemsOf (E : SpectralSequence) (d : Differential) : List String :=
  let name := s!"d_{d.page} from {d.source} to {d.target}: "
  match E.classes.lookup d.source, E.classes.lookup d.target with
  | some p, some q =>
    let v := E.grading.shift d.page
    let (s, t) := (E.state d.page d.source, E.state d.page d.target)
    (if d.page < E.first then [name ++ "the page is before the first page"] else []) ++
    (if q = (p.1 + v.1, p.2 + v.2) then [] else [name ++
      s!"the bidegree is ({q.1 - p.1}, {q.2 - p.2}), and it must be ({v.1}, {v.2})"]) ++
    (if s.alive && t.alive then [] else [name ++ "a class is not there on this page"]) ++
    (if t.order ∣ s.order * d.coeff.natAbs then [] else [name ++
      "the order of the source does not go to zero"])
  | _, _ => [name ++ "there is no class with this name"]

/-- What is wrong with the spectral sequence, in words; nothing for a correct one: two classes with
one name, a wrong differential (`problemsOf`), two differentials of one page from or to one class,
`d ∘ d ≠ 0`, lines of a wrong degree, and extensions of a class that is not on the last page. -/
def problems (E : SpectralSequence) : List String :=
  let names := E.classes.map (·.1)
  let twice := fun (f : Differential → String) =>
    ¬ (E.differentials.map fun d => (d.page, f d)).Nodup
  (if names.Nodup then [] else ["two classes have one name"]) ++
  (if E.orders.all fun (x, n) => names.contains x && 0 < n then []
    else ["an order is zero or belongs to no class"]) ++
  E.differentials.flatMap E.problemsOf ++
  (if twice (·.source) then ["two differentials of one page start at one class"] else []) ++
  (if twice (·.target) then ["two differentials of one page end at one class"] else []) ++
  (E.differentials.flatMap fun d => E.differentials.filterMap fun e =>
    if d.page = e.page && d.target = e.source &&
        !((E.state d.page e.target).order ∣ d.coeff.natAbs * e.coeff.natAbs : Bool) then
      some s!"d_{d.page} from {d.source} to {e.target}: the composite is not zero"
    else none) ++
  E.lines.filterMap fun l => match E.classes.lookup l.source, E.classes.lookup l.target with
    | some p, some q =>
      let good : Bool := match l.degree with
        | some v => q == (p.1 + v.1, p.2 + v.2)
        | none => E.grading.total p == E.grading.total q
      let gone := [l.source, l.target].filter fun x => !(E.state E.lastPage x).alive
      if !good then some s!"the line from {l.source} to {l.target} has a wrong degree"
      else match l.degree, gone with
        | none, x :: _ =>
          some s!"the extension from {l.source} to {l.target}: {x} is not there on the last page"
        | _, _ => none
    | _, _ => some s!"the line from {l.source} to {l.target}: there is no class with this name"

end SpectralSequence

/-! ### Pages -/

/-- What a picture of a page writes at a place. -/
inductive PageEntries where
  /-- The groups: `\mathbb{Z} \oplus \mathbb{Z}/2`. -/
  | groups
  /-- The generators of the groups: `x, 2y`. -/
  | generators
  /-- A dot for each class. -/
  | dots
  deriving DecidableEq, Repr, Inhabited

/-- One class on a page. -/
structure PageClass where
  /-- The place. -/
  place : Int × Int
  /-- The generator, a formula. -/
  generator : String
  /-- The group, a formula. -/
  group : String
  deriving DecidableEq, Repr, Inhabited

/-- One page of a spectral sequence, as it is drawn. -/
structure SpectralPage where
  /-- The convention for the bidegrees. -/
  grading : Grading := .cohomological
  /-- The number of the page. -/
  number : Nat
  /-- True if it is the page `E_\infty`; the title says so. -/
  final : Bool := false
  /-- The classes. -/
  classes : List PageClass
  /-- The differentials, by the numbers of the classes. -/
  arrows : List (Nat × Nat) := []
  /-- The products, by the numbers of the classes. -/
  products : List (Nat × Nat) := []
  /-- The extensions, by the numbers of the classes. -/
  extensions : List (Nat × Nat) := []
  /-- What the page leaves out of the data that it was made from, in words. A picture of a page with
  such a loss has a problem. -/
  problems : List String := []
  deriving DecidableEq, Repr, Inhabited

instance : Reduce PageClass where
  reduce c f := match c with
    | ⟨p, x, g⟩ => withReduced p fun p => f ⟨p, x, g⟩
  reduce_eq c f := by simp

instance : Reduce SpectralPage where
  reduce P f := match P with
    | ⟨g, n, final, cs, as, ps, es, problems⟩ =>
      withReduced ((n, final), cs, as, ps, es) fun ((n, final), cs, as, ps, es) =>
        f ⟨g, n, final, cs, as, ps, es, problems⟩
  reduce_eq P f := by simp

/-- Each arrow of the page has the bidegree of the differential of the page. -/
def SpectralPage.Graded (P : SpectralPage) : Prop :=
  ∀ a ∈ P.arrows, ∃ x ∈ P.classes[a.1]?, ∃ y ∈ P.classes[a.2]?,
    y.place = (x.place.1 + (P.grading.shift P.number).1, x.place.2 + (P.grading.shift P.number).2)

instance {α : Type} (o : Option α) (p : α → Prop) [DecidablePred p] : Decidable (∃ x ∈ o, p x) :=
  match o with
  | none => isFalse (by simp)
  | some a => decidable_of_iff (p a) (by simp)

instance (P : SpectralPage) : Decidable P.Graded :=
  inferInstanceAs (Decidable (∀ a ∈ P.arrows, _))

/-- A page from its groups, written with their places, and the places where a differential starts.
The end of a differential is computed from the convention, so its bidegree is right. A place without
a group at one of the two ends gives no arrow, and then it is in the `problems` of the page. -/
def SpectralPage.of (number : Nat) (groups : List ((Int × Int) × String))
    (sources : List (Int × Int) := []) (grading : Grading := .cohomological)
    (final : Bool := false) : SpectralPage :=
  let v := grading.shift number
  let find := fun (p : Int × Int) => groups.findIdx? (·.1 = p)
  let ends := fun (p : Int × Int) => (p, (p.1 + v.1, p.2 + v.2))
  { grading, number, final
    problems := sources.filterMap fun p =>
      let missing := [(ends p).1, (ends p).2].filter fun q => (find q).isNone
      match missing with
      | [] => none
      | q :: _ => some s!"the differential from ({p.1}, {p.2}): there is no group at ({q.1}, {q.2})"
    classes := groups.map fun (p, g) => ⟨p, g, g⟩
    arrows := sources.filterMap fun p => do
      let i ← find p
      let j ← find (p.1 + v.1, p.2 + v.2)
      some (i, j) }

/-- The arrows of `SpectralPage.of` have the right bidegree. -/
theorem SpectralPage.graded_of (number : Nat) (groups : List ((Int × Int) × String))
    (sources : List (Int × Int)) (grading : Grading) (final : Bool) :
    (SpectralPage.of number groups sources grading final).Graded := by
  intro a ha
  simp only [SpectralPage.of, List.mem_filterMap, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at ha
  obtain ⟨p, -, i, hi, j, hj, rfl⟩ := ha
  have find : ∀ {q : Int × Int} {k : Nat}, groups.findIdx? (·.1 = q) = some k →
      ∃ g, groups[k]? = some (q, g) := by
    intro q k h
    obtain ⟨hk, hq, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
    exact ⟨groups[k].2, by
      rw [List.getElem?_eq_getElem hk, ← (by simpa using hq : groups[k].1 = q)]⟩
  obtain ⟨g, hg⟩ := find hi
  obtain ⟨g', hg'⟩ := find hj
  simp [SpectralPage.of, hg, hg']

/-- The group of the order `n` as a formula: ℤ for 0. -/
def groupTex (ring : String) (n : Nat) : String := if n = 0 then ring else s!"{ring}/{n}"

/-- True if the formula is a sum or starts with a digit, so that a number before it needs
parentheses: a sign `+` or `-` that is not in parentheses, in braces or the exponent itself. -/
def needsParentheses (s : String) : Bool :=
  let step := fun (st : Nat × Bool × Bool) (c : Char) =>
    let (depth, index, sum) := st
    if c = '(' || c = '{' then (depth + 1, false, sum)
    else if c = ')' || c = '}' then (depth - 1, false, sum)
    else (depth, c = '_' || c = '^', sum || (depth = 0 && !index && (c = '+' || c = '-')))
  (s.toList.head?.any (·.isDigit)) || (s.toList.foldl step (0, false, false)).2.2

/-- The formula of `k` times the class `x`: `2x`, `2(x+y)`, and `2` for the class `1`. -/
def multipleTex (k : Nat) (x : String) : String :=
  if k = 1 then x else if x = "1" then toString k
  else if needsParentheses x then s!"{k}({x})" else s!"{k}{x}"

/-- The page `r` of the spectral sequence. `ring` is the name of the infinite cyclic group; with
`\mathbb{Q}` the sequence is one of vector spaces, when every coefficient is 1 or -1. -/
def SpectralSequence.page (E : SpectralSequence) (r : Nat) (ring : String := "\\mathbb{Z}") :
    SpectralPage :=
  let alive := E.classes.filter fun c => (E.state r c.1).alive
  let find := fun (x : String) => alive.findIdx? (·.1 = x)
  let link := fun (x y : String) => do
    let i ← find x
    let j ← find y
    some (i, j)
  { grading := E.grading, number := r, final := E.converged && E.lastPage ≤ r
    classes := alive.map fun (x, p) =>
      let s := E.state r x
      ⟨p, multipleTex s.gen x, groupTex ring s.order⟩
    arrows := (E.differentials.filter (·.page = r)).filterMap fun d => link d.source d.target
    products := E.lines.filterMap fun l => if l.degree.isSome then link l.source l.target else none
    extensions := if E.lastPage ≤ r then
        E.lines.filterMap fun l => if l.degree.isNone then link l.source l.target else none
      else [] }

/-! ### Drawing -/

/-- The part of the plane that a page shows, and the width of a place. Pages with one window can be
compared place by place. -/
structure PageWindow where
  /-- The least numbers of the two axes. -/
  lo : Int × Int
  /-- The greatest numbers. -/
  hi : Int × Int
  /-- The width of a place; its height is one unit. -/
  width : Rat := 1
  /-- The distance of two dots of one place. -/
  gap : Rat := 1 / 4
  deriving DecidableEq, Repr, Inhabited

instance : Reduce PageWindow where
  reduce w f := match w with
    | ⟨lo, hi, width, gap⟩ => withReduced (lo, hi, width, gap) fun (lo, hi, width, gap) =>
        f ⟨lo, hi, width, gap⟩
  reduce_eq w f := by simp

namespace SpectralPage

/-- The places that have a class, each once. -/
def places (P : SpectralPage) : List (Int × Int) := (P.classes.map (·.place)).eraseDups

/-- The text at a place. -/
def entry (P : SpectralPage) (entries : PageEntries) (p : Int × Int) : String :=
  let cs := P.classes.filter (·.place = p)
  match entries with
  | .groups => " \\oplus ".intercalate (cs.map (·.group))
  | .generators => ",\\,".intercalate (cs.map (·.generator))
  | .dots => ""

/-- Half of the width of the name of a class beside its dot, in the size 7. -/
def halfName (name : String) : Rat := (nameWidth name : Rat) / 24

/-- The least window that has all classes of the pages and the origin's axes near them, with places
as wide as the texts need. With `names`, the dots of a place are as far apart as their names need.
-/
def windowOf (Ps : List SpectralPage) (entries : PageEntries) (names : Bool := false) :
    PageWindow :=
  let ps := Ps.flatMap (·.places)
  let first := ps.headD (0, 0)
  let widths := Ps.flatMap fun P => P.places.map fun p => match entries with
    | .dots => 2 * (P.classes.countP (·.place = p))
    | _ => nameWidth (P.entry entries p)
  -- the widest name beside a dot, and beside a dot that is not alone at its place
  let named := if names && entries = .dots then Ps.flatMap fun P => P.classes.map fun c =>
      (P.classes.countP (·.place = c.place), 2 * halfName c.generator)
    else []
  let gap := (named.filter (1 < ·.1)).foldl (fun g x => max g (x.2 + 1 / 5)) (1 / 4)
  let room := named.foldl (fun r (n, x) => max r (((n : Rat) - 1) * gap + 2 * x + 3 / 10)) 1
  { lo := ps.foldl (fun a p => (min a.1 p.1, min a.2 p.2)) first
    hi := ps.foldl (fun a p => (max a.1 p.1, max a.2 p.2)) first
    width := max room (((widths.foldl max 0 : Nat) : Rat) / 8 + 1 / 2)
    gap }

/-- The center of a place, one unit for a row; the corner of the axes is at the origin. -/
def center (w : PageWindow) (p : Int × Int) : QPoint :=
  (w.width * (((p.1 - w.lo.1 : Int) : Rat) + 1 / 2), ((p.2 - w.lo.2 : Int) : Rat) + 1 / 2)

/-- The point of the class number `i` among the dots of its place. -/
def dotAt (P : SpectralPage) (w : PageWindow) (i : Nat) : QPoint :=
  let p := ((P.classes[i]?).map (·.place)).getD (0, 0)
  let before := (P.classes.take i).countP (·.place = p)
  let count := P.classes.countP (·.place = p)
  let c := center w p
  (c.1 + ((before : Rat) - ((count : Rat) - 1) / 2) * w.gap, c.2)

section Draw

variable {K : Type} [Scalar K]

/-- A rational point as a coordinate. -/
def at_ (p : QPoint) : Coord K := .pt (Scalar.ofRat p.1, Scalar.ofRat p.2)

/-- The grid, the axes and their numbers. -/
def frame (g : Grading) (w : PageWindow) (grid : Bool) : List (Elem K) :=
  let nx := (w.hi.1 - w.lo.1 + 1).toNat
  let ny := (w.hi.2 - w.lo.2 + 1).toNat
  let right := w.width * nx
  let top : Rat := ny
  let rules : List (Elem K) := if !grid then [] else
    ((List.range nx).map fun i => segment (at_ (w.width * (i + 1 : Nat), 0))
      (at_ (w.width * (i + 1 : Nat), top))) ++
    (List.range ny).map fun j => segment (at_ (0, ((j + 1 : Nat) : Rat)))
      (at_ (right, ((j + 1 : Nat) : Rat)))
  let numbers : List (Elem K) :=
    ((List.range nx).map fun (i : Nat) => node "" s!"${w.lo.1 + i}$" |>.pos
      (at_ (w.width * ((i : Rat) + 1 / 2), -7 / 25))) ++
    (List.range ny).map fun (j : Nat) => node "" s!"${w.lo.2 + j}$" |>.pos
      (at_ (-3 / 10, (j : Rat) + 1 / 2))
  let (x, y) := g.axes
  [.scope { style := { stroke := some .faint, width := some (2 / 5) } } rules,
    arrow (at_ (0, 0)) (at_ (right + 9 / 20, 0)), arrow (at_ (0, 0)) (at_ (0, top + 9 / 20)),
    .scope { style := { textSize := some 8 } } numbers,
    node "" s!"${x}$" |>.pos (at_ (right + 11 / 20 + (nameWidth x : Rat) / 16, 0)),
    node "" s!"${y}$" |>.pos (at_ (0, top + 7 / 10))]

/-- The title of the page: `E_2^{p,q}`, and `E_4^{p,q} = E_\infty^{p,q}` for a page that is final.
-/
def titleTex (P : SpectralPage) : String :=
  let now := P.grading.pageTex (toString P.number)
  if P.final then s!"{now} = {P.grading.pageTex "\\infty"}" else now

/-- The place of the title. -/
def titleAt (w : PageWindow) : QPoint :=
  (w.width * (((w.hi.1 - w.lo.1 + 1 : Int) : Rat) / 2),
    ((w.hi.2 - w.lo.2 + 1 : Int) : Rat) + 7 / 10)

/-- The name of the node of a place: `p2q1`, with `m` for a minus sign. -/
def nodeName (p : Int × Int) : String :=
  let n := fun (k : Int) => if k < 0 then s!"m{k.natAbs}" else toString k
  s!"p{n p.1}q{n p.2}"

/-- The boxes of the names beside the dots, class by class. A name is on the lower right of its dot,
or at the first other corner where it is off the lines of the page, off the dots and off the names
before it. -/
def nameBoxes (P : SpectralPage) (w : PageWindow) : List (TextBox Rat) :=
  let dots := (List.range P.classes.length).map (P.dotAt w)
  let lines := (P.arrows ++ P.products ++ P.extensions).map fun (i, j) => (P.dotAt w i, P.dotAt w j)
  (P.classes.zip dots).foldl (init := []) fun done (x, c) =>
    let h := halfName x.generator
    let at_ : List (TextBox Rat) := [((1 : Rat), (-1 : Rat)), (-1, -1), (1, 1), (-1, 1)].map
      fun (a, b) => ⟨(c.1 + a * (1 / 10 + h), c.2 + b / 5), (h, 1 / 10)⟩
    let clear := fun (b : TextBox Rat) => !(lines.any fun (p, q) => b.onSegment p q) &&
      !(done.any (·.meets b)) && !(dots.any fun d => b.onSegment d d (1 / 16))
    done ++ [((at_.find? clear).orElse fun _ => at_.head?).getD ⟨c, (0, 0)⟩]

/-- The texts of the page, or its dots with the names of the generators. -/
def marks (P : SpectralPage) (w : PageWindow) (entries : PageEntries) (names : Bool) :
    List (Elem K) :=
  match entries with
  | .dots =>
    withReduced (P.classes.zipIdx.map fun (x, i) => (P.dotAt w i, x.generator)) fun dots =>
    withReduced (if names then P.nameBoxes w else []) fun boxes =>
      dots.zipIdx.flatMap fun ((c, x), i) => dot (at_ c) :: match boxes[i]? with
        | some b => [node "" s!"${x}$" |>.pos (at_ b.center) |>.textSize 7]
        | none => []
  | _ => P.places.map fun p =>
      node (nodeName p) s!"${P.entry entries p}$" |>.pos (at_ (center w p)) |>.innerSep 2

/-- A line between the classes number `i` and `j`, from border to border. -/
def join (P : SpectralPage) (w : PageWindow) (entries : PageEntries) (i j : Nat) : Elem K :=
  match entries with
  | .dots => segment (at_ (P.dotAt w i)) (at_ (P.dotAt w j)) |>.shorten 3 3
  | _ =>
    let name := fun i => nodeName (((P.classes[i]?).map (·.place)).getD (0, 0))
    edge (.anchor (name i)) (.anchor (name j))

/-- The differentials of the page; the first one has the name `d_r`. -/
def arrowMarks (P : SpectralPage) (w : PageWindow) (entries : PageEntries) (label : Bool) :
    List (Elem K) :=
  let ends := P.arrows.filterMap fun (i, j) => do
    let x ← P.classes[i]?
    let y ← P.classes[j]?
    some ((i, j), (x.place, y.place))
  -- two classes of one place share its text, and then also the arrow
  let ends := if entries = .dots then ends else
    ends.foldl (init := []) fun done e => if done.any (·.2 = e.2) then done else done ++ [e]
  ends.zipIdx.map fun ((a, _), k) =>
    let e : Elem K := (P.join w entries a.1 a.2).tips { head := [{}] } |>.accent 0
    -- the name of the differential is above the arrow
    let side : Side := if (P.grading.shift P.number).1 < 0 then .right else .left
    if label && k = 0 then e.label s!"${P.grading.differentialTex P.number}$" side else e

/-- The products and the extensions of the page. -/
def lineMarks (P : SpectralPage) (w : PageWindow) (entries : PageEntries) : List (Elem K) :=
  (P.products.map fun (i, j) => P.join w entries i j) ++
    P.extensions.map fun (i, j) => (P.join w entries i j).accent 1 |>.dashed

/-- The page as an element of a picture: the axes with their numbers, a text or dots at each place
with a class, an arrow for each differential, solid lines for products and dashed ones for
extensions. When the page has `problems`, they are problems of the picture.

* `entries` says what is written at a place. `names` adds the generators to the dots.
* `window` is the part of the plane; without it, the least one with all classes of the page.
* `grid`, `title` and `label` are true for the lines between the places, for the name of the page
  above it, and for the name of the differential at the first arrow.
* `name` is the name of the scope, in which the text at `(2, 1)` is the node `p2q1`; two pages in
  one picture need two names. -/
def draw (P : SpectralPage) (entries : PageEntries := .groups) (names : Bool := false)
    (window : Option PageWindow := none) (grid title label : Bool := true)
    (name : String := s!"page{P.number}") : Elem K :=
  withReduced P fun P =>
  withReduced (window.getD (windowOf [P] entries names)) fun w =>
  .scope { name } (P.problems.map refusal ++ frame P.grading w grid ++ P.marks w entries names ++
    P.lineMarks w entries ++ P.arrowMarks w entries label ++
    if title then [node "" s!"${P.titleTex}$" |>.pos (at_ (titleAt w))] else [])

end Draw

end SpectralPage

namespace SpectralSequence

/-- The pages from the first one to the last one that differs from the page before it. A page
without a differential is left out, because the next one is equal to it (`page_stable`). -/
def pages (E : SpectralSequence) (ring : String := "\\mathbb{Z}") : List SpectralPage :=
  let rs := (List.range (E.lastPage + 1 - E.first)).map (E.first + ·)
  let shown := rs.filter fun r => r = E.first || r = E.lastPage ||
    E.differentials.any (·.page = r)
  shown.map (E.page · ring)

/-- The page `r` as an element of a picture, in the window of all pages (`SpectralPage.draw`). The
title of the last page says that it is `E_\infty` when the spectral sequence is `converged`. -/
def draw {K : Type} [Scalar K] (E : SpectralSequence) (r : Nat) (entries : PageEntries := .groups)
    (names : Bool := false) (ring : String := "\\mathbb{Z}") (grid : Bool := true)
    (name : String := "page") : Elem K :=
  withReduced (SpectralPage.windowOf (E.pages ring) entries names) fun w =>
  (E.page r ring).draw entries names (some w) grid (name := s!"{name}{r}")

/-- The pages that differ beside each other, with the names `page2`, `page3`, …
for the `name` `page`. The title of the last page is as in `SpectralSequence.draw`. -/
def row {K : Type} [Scalar K] (E : SpectralSequence) (entries : PageEntries := .groups)
    (names : Bool := false) (ring : String := "\\mathbb{Z}") (grid : Bool := true)
    (name : String := "page") : List (Elem K) :=
  withReduced (E.pages ring) fun Ps =>
  withReduced (SpectralPage.windowOf Ps entries names) fun w =>
  let step := w.width * ((w.hi.1 - w.lo.1 + 1 : Int) : Rat) + 2
  Ps.zipIdx.map fun (P, i) =>
    (P.draw entries names (some w) grid (name := s!"{name}{P.number}")).shift
      (Scalar.ofRat (step * i), Scalar.ofRat 0)

end SpectralSequence

end PILean.Algebra
