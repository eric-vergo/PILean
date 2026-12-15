/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILean.Picture.Hiding
import PILeanTest.PictureRender
import PILeanTest.PictureKernel

/-!
# Every mark is seen: the render check on attacks and on the sample pictures

* **Attacks.** The pictures of the reviews whose marks are drawn so that they are not seen: a wide
  line, a double line and a large glyph over marks, a picture made flat by its view, a segment on
  a fill of its ink, a node pushed off the view, a segment too short to see, an invisible ink.
  `Picture.visibility` names a mark of each. A picture of segments, a dot and a text names none,
  nor do segments that a glyph covers in part, nor a segment drawn twice (seen as one).
* **The two forms.** For each sample picture of PILean (`PictureRender.samples`,
  `PictureRender.extras`), in both themes, the number of pixels that change without each mark is
  the same when the check renders only the box of the mark's ink (`Drawing.visibilityCounts`) as
  when it renders the whole page twice (`Drawing.leaveOneOut`).
* **The samples.** Which sample pictures have a mark that is not seen (`gallery`); `costReport`
  prints the time of the check for each, the chain of 449 elements among them
  (`pilean-test --visibility-cost`).

## Main definitions

* `attacks`, `gallery`, `checks`, `ioChecks`, `costReport`.
-/

namespace PILeanTest.VisibilityChecks

open PILean PILean.Picture

/-- A segment. -/
def seg : Elem Rat := segment at(0, 0) at(4, 0)

/-- A second segment, seen. -/
def mark : Elem Rat := segment at(0, 1) at(4, 1)

/-- A picture made flat by its view: 0.014 points high. -/
def flat : Picture Rat where
  elems := [seg, mark]
  view := some ((-1, -1), (100000, 2))

/-- A segment on a fill of its own ink. -/
def under : Picture Rat where
  elems := [mark, polygon [at(-1, -1), at(5, -1), at(5, 1 / 2), at(-1, 1 / 2)]
    |>.style { fill := some (.flat .ink true) }, seg]

/-- A node pushed off the view by an offset on the page. -/
def far : Picture Rat where
  elems := [mark, node "n" "$x=1$" |>.pos (.nudge (.pt (2, 0)) (1000, 0))]
  view := some ((-1, -1), (5, 2))

/-- Two short segments ten points apart under a glyph 200 points high. -/
def glyph : Picture Rat where
  elems := [segment at(0, 0) at(1 / 5, 0), segment at(0, 1) at(1 / 5, 1),
    node "n" "■" |>.pos at(1 / 10, 1 / 2) |>.textSize 200]
  unit := some 10

/-- A segment too short to see. -/
def short : Picture Rat where
  elems := [mark, segment at(2, 0) at(2 + 1 / 10000, 0)]
  view := some ((-1, -1), (5, 2))

/-- The pictures whose marks are not seen, each with its name. -/
def attacks : List (String × Picture Rat) :=
  [ ("a line 100 points wide over two segments",
      { elems := [seg, mark, segment at(0, 1 / 2) at(4, 1 / 2) |>.width 100] }),
    ("a double line on a segment", { elems := [seg, mark, seg.double 3] }),
    ("a glyph at 200 points over two segments", glyph),
    ("a view that makes the picture flat", flat),
    ("a segment on a fill of its ink", under),
    ("a node pushed off the view", far),
    ("a segment too short to see", short),
    ("an ink of alpha zero", { elems := [mark, seg.stroke (.rgba ⟨0, 0, 0, 0⟩)] }) ]

/-- A picture whose marks are all seen. -/
def clean : Picture Rat where
  elems := [seg, mark, dot at(2, 1 / 2), node "n" "$x$" |>.pos at(2, 2)]

/-- Marks that are seen though another covers a part of them, or lies on them: two long segments
under the middle of a large glyph, and a segment drawn twice in one place (the smoothing at the
edges of the two layers differs, so neither copy is named). -/
def partly : List (String × Picture Rat) :=
  [("two long segments under a glyph", { elems := [seg, mark,
      node "n" "■" |>.pos at(2, 1 / 2) |>.textSize 200] }),
    ("a segment drawn twice", { elems := [mark, seg, seg] })]

/-- PILean's sample pictures. -/
def samples : List (String × Picture Rat) := PictureRender.samples ++ PictureRender.extras

/-- The sample pictures and the chain of 449 elements (`PictureKernel.chain`). -/
def gallery : List (String × Picture Rat) := samples ++ [("chain", PictureKernel.chain)]

/-- The checks of the attacks and of the clean picture. -/
def checks : Array (String × Bool) :=
  (attacks.map fun (n, p) =>
    (s!"visibility: {n}: a mark is named", !p.visibility.isEmpty)).toArray ++
  (partly.map fun (n, p) =>
    (s!"visibility: {n}: no mark is named", p.visibility.isEmpty)).toArray ++
  #[("visibility: a picture of segments, a dot and a text names no mark", clean.visibility.isEmpty)]

/-- The checks of the two forms of leaving a mark out, on the sample pictures, in both themes, at
`scale` pixels to a point. -/
def formChecks (scale : Nat := Visibility.scale) : Array (String × Bool) :=
  (samples.toArray.flatMap fun (n, p) =>
    #[("light", Theme.light), ("dark", Theme.dark)].map fun (tn, th) =>
      let d := p.drawing { theme := th }
      (s!"visibility: {n} ({tn}): the box of each mark gives the counts of the whole page",
        d.visibilityCounts th.page scale == d.leaveOneOut th.page scale))

/-- The checks that take a time: the two forms on the samples. -/
def ioChecks : IO (Array (String × Bool)) := do
  return formChecks

/-- Prints, for each picture of the gallery, its number of marks, the time of the check in both
themes, and the marks that it names. -/
def costReport : IO Unit := do
  for (n, p) in gallery do
    let marks := (p.drawing).markInk.size
    let t0 ← IO.monoMsNow
    let problems ← IO.lazyPure fun _ => p.visibility
    let count := problems.length
    let t1 ← IO.monoMsNow
    IO.println s!"{n}: {marks} marks, {t1 - t0} ms, {count} not seen {problems.take 3}"

end PILeanTest.VisibilityChecks
