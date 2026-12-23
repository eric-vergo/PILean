/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Algebra.SpectralSequence
import PILean.Scene

/-!
# Stepping through a spectral sequence

`SpectralSequence.film` is a scene that goes through the pages. On each page the differentials are
drawn, then the classes that they kill or change are replaced, and the name of the page changes. The
scene has a pause point for each page and for its differentials, so that a talk can stop there, and
it plays once: it ends with the last page. The title of this page is `E_\infty` only when the
spectral sequence is `converged`.

What a page shows is `SpectralSequence.page`, as in a still picture.

## Main definitions

* `SpectralSequence.film`.
-/

namespace PILean.Algebra

open PILean.Picture PILean.Scene

namespace SpectralSequence

/-- A part of a page in the scene: the texts or dots of one place, or the line of a product. -/
structure FilmItem where
  /-- The dots or the texts with their places, and the places of the names beside the dots. -/
  texts : List (QPoint × String × QPoint) := []
  /-- The ends of the line. -/
  line : Option (QPoint × QPoint) := none
  deriving DecidableEq, Repr, Inhabited

/-- The part of the way from `a` to `b` that is off the boxes about the two ends, which are twice
`h` and twice `k` wide and 2/5 of a unit high. -/
def offTexts (h k : Rat) (a b : QPoint) : QPoint × QPoint :=
  let (dx, dy) := (b.1 - a.1, b.2 - a.2)
  let leave := fun (h : Rat) =>
    let x : Rat := if dx = 0 then 1 else h / dx.abs
    let y : Rat := if dy = 0 then 1 else 1 / 5 / dy.abs
    min (min x y) (2 / 5)
  ((a.1 + leave h * dx, a.2 + leave h * dy), (b.1 - leave k * dx, b.2 - leave k * dy))

/-- The parts of the page: one for each place with a class, and one for each product. -/
def filmItems (P : SpectralPage) (w : PageWindow) (entries : PageEntries) : List FilmItem :=
  (P.places.map fun p => match entries with
    | .dots => { texts := (P.classes.zip (P.nameBoxes w)).zipIdx.filterMap fun ((c, b), i) =>
        if c.place = p then some (P.dotAt w i, c.generator, b.center) else none }
    | _ =>
      let c := SpectralPage.center w p
      { texts := [(c, P.entry entries p, c)] }) ++
  P.products.map fun (i, j) => { line := some (ends P w entries i j) }
where
  /-- The ends of the line from the class number `i` to the class number `j`. -/
  ends (P : SpectralPage) (w : PageWindow) (entries : PageEntries) (i j : Nat) : QPoint × QPoint :=
    let place := fun (i : Nat) => ((P.classes[i]?).map (·.place)).getD (0, 0)
    match entries with
    | .dots => (P.dotAt w i, P.dotAt w j)
    | _ =>
      let room := fun (i : Nat) => (nameWidth (P.entry entries (place i)) : Rat) / 16 + 1 / 16
      offTexts (room i) (room j) (SpectralPage.center w (place i)) (SpectralPage.center w (place j))

/-- The spectral sequence as a scene that steps through its pages (`SpectralSequence.pages`). The
texts are `entries`; a page in dots has the generators beside the dots when `names` is true. The
scene is `width` points wide. -/
def film {K : Type} [Scalar K] (E : SpectralSequence) (entries : PageEntries := .groups)
    (names : Bool := false) (ring : String := "\\mathbb{Z}") (width : Rat := 640) : Scene K :=
  let Ps := E.pages ring
  let w := SpectralPage.windowOf Ps entries names
  let items := Ps.map fun P => filmItems P w entries
  -- each part of each page, by the page on which it comes and its number there: a part that
  -- does not change stays
  let shown := items.zipIdx.foldl (init := ([] : List (List ((Nat × Nat) × FilmItem))))
    fun done (is, i) =>
      let before := done.getLast?.getD []
      done ++ [is.zipIdx.map fun (x, k) => ((before.find? (·.2 = x)).getD ((i, k), x))]
  let itemName := fun (n : Nat × Nat) => s!"e{n.1}n{n.2}"
  let line := fun (n : String) (ends : QPoint × QPoint) (style : Elem K → Elem K) =>
    let e : Elem K := segment (SpectralPage.at_ ends.1) (SpectralPage.at_ ends.2)
    (style (if entries = .dots then e.shorten 3 3 else e)).named n
  let drawn := fun (n : Nat × Nat) (x : FilmItem) => match x.line with
    | some ends => line (itemName n) ends id
    | none => (.scope { name := itemName n } (x.texts.flatMap fun (c, s, b) =>
        if entries = .dots then
          dot (SpectralPage.at_ c) :: if names then
            [node "" s!"${s}$" |>.pos (SpectralPage.at_ b)
              |>.textSize 7] else []
        else [node "" s!"${s}$" |>.pos (SpectralPage.at_ c)]) : Elem K)
  let parts := shown.zipIdx.flatMap fun (s, i) =>
    (s.filter (·.1.1 = i)).map fun (n, x) => drawn n x
  let differentialNames := fun (i : Nat) (P : SpectralPage) =>
    (List.range P.arrows.length).map fun k => s!"d{i}n{k}"
  let extensionNames := fun (i : Nat) (P : SpectralPage) =>
    (List.range P.extensions.length).map fun k => s!"x{i}n{k}"
  let lines := Ps.zipIdx.flatMap fun (P, i) =>
    ((differentialNames i P).zip P.arrows).map (fun (n, a) =>
      line n (filmItems.ends P w entries a.1 a.2) fun e => (e.accent 0).tips { head := [{}] }) ++
    ((extensionNames i P).zip P.extensions).map fun (n, a) =>
      line n (filmItems.ends P w entries a.1 a.2) fun e => (e.accent 1).dashed
  let titles := Ps.zipIdx.map fun (P, i) =>
    ((node s!"title{i}" s!"${P.titleTex}$").pos (SpectralPage.at_ (SpectralPage.titleAt w)) :
      Elem K)
  let step := fun (i : Nat) (P : SpectralPage) =>
    let ds := differentialNames i P
    let now := (shown.getD i []).map (·.1)
    let later := (shown.getD (i + 1) []).map (·.1)
    let gone := (now.filter (!later.contains ·)).map itemName
    let new := (later.filter (!now.contains ·)).map itemName
    let maps : List (Clip K) := if ds.isEmpty then [] else
      [lagged (1 / 4) (ds.map create),
        pause s!"d{P.number}" s!"The differential ${P.grading.differentialTex P.number}$"]
    let turn : List (Clip K) := if i + 1 < Ps.length then
        [together ((ds ++ gone ++ [s!"title{i}"]).map fadeOut),
          together ((new ++ [s!"title{i + 1}"]).map fadeIn)]
      else if P.extensions.isEmpty then [] else
        [together ((extensionNames i P).map create), pause "extensions" "The extensions"]
    pause s!"E{P.number}" s!"The page ${P.titleTex}$" :: maps ++ turn
  -- the name of the axis is on the right of the grid
  let right := w.width * ((w.hi.1 - w.lo.1 + 1 : Int) : Rat) + 7 / 10 +
    (nameWidth E.grading.axes.1 : Rat) / 8
  let top : Rat := ((w.hi.2 - w.lo.2 + 1 : Int) : Rat) + 11 / 10
  let (left, bottom) : Rat × Rat := (-4 / 5, -3 / 5)
  { stage := SpectralPage.frame E.grading w true ++ parts ++ lines ++ titles
    play := Ps.zipIdx.flatMap (fun (P, i) => step i P) ++ [wait]
    frame := { center := ((left + right) / 2, (bottom + top) / 2), height := top - bottom
               aspect := (right - left) / (top - bottom) }
    loop := none
    width
    title := "The pages of a spectral sequence"
    description := "Each page is the homology of the page before it." }

end SpectralSequence

end PILean.Algebra
