/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import PILean.Picture
import PILean.Picture.Hiding
import PILeanTest.PictureRender
import PILeanTest.PictureKernel
import PILean.Trust.Decode

/-!
# Every mark is seen: the render check on attacks and on the sample pictures

* **Attacks.** The pictures of the reviews whose marks are drawn so that they are not seen: a wide
  line, a double line and a large glyph over marks, a picture made flat by its view, a segment on
  a fill of its ink, a node pushed off the view, a segment too short to see, an invisible ink.
  `Picture.visibility` names a mark of each. A picture of segments, a dot and a text names none,
  nor do lines that cross or that a glyph covers in part. A duplicate fails. A segment
  in the color of the dark page is named in the dark theme and not in the light one.
* **The two forms.** For each sample picture of PILean (`PictureRender.samples`,
  `PictureRender.extras`), in both themes, each mark has the same verdict when the check renders
  only the box of the mark's ink (`Drawing.visibilityCounts`) as when it renders the whole page
  (`Drawing.leaveOneOut`), and the numbers of pixels agree but for rounding
  (`Drawing.formsAgree`); `pilean-test --visibility-forms` runs these alone.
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

/-- Only the far end of the first segment remains visible. The kernel rules allow both marks. -/
def sliver : Picture Rat where
  elems := [segment at(0, 0) at(10, 0),
    segment at(-1, 1 / 100) at(99 / 10, 1 / 100) |>.width 2]
  unit := some 20

/-- A view that exposes the same short end of a long segment. -/
def cropped : Picture Rat :=
  { sliver with elems := sliver.elems.take 1, view := some ((99 / 10, -1), (11, 1)) }

/-- A large outline surrounds text covered by another mark. -/
def obscuredText : Picture Rat where
  elems := [node "box" "x" |>.shape .rect |>.minSize 50 40 |>.pos at(0, 0),
    segment at(-1, 0) at(1, 0) |>.width 20]
  unit := some 10

/-- The pictures whose marks are not seen, each with its name. -/
def attacks : List (String × Picture Rat) :=
  [ ("a nearly hidden segment", sliver),
    ("a segment cropped to its end", cropped),
    ("two coincident segments", { elems := [mark, seg, seg] }),
    ("two nearly coincident segments", { elems := [seg,
      segment at(0, 1 / 1000) at(4, 1 / 1000)], unit := some 10 }),
    ("a very short isolated segment",
      { elems := [segment at(0, 0) at(1 / 40, 0)], unit := some 10 }),
    ("a line 100 points wide over two segments",
      { elems := [seg, mark, segment at(0, 1 / 2) at(4, 1 / 2) |>.width 100] }),
    ("a double line on a segment", { elems := [seg, mark, seg.double 3] }),
    ("a glyph at 200 points over two segments", glyph),
    ("a view that makes the picture flat", flat),
    ("a segment on a fill of its ink", under),
    ("a node pushed off the view", far),
    ("a segment too short to see", short),
    ("an ink of alpha zero", { elems := [mark, seg.stroke (.rgba ⟨0, 0, 0, 0⟩)] }) ]

/-- A segment in the color of the dark theme's page: seen on the light page only. -/
def darkOnly : Picture Rat where
  elems := [mark, seg.stroke (.rgba Theme.dark.page)]

/-- A picture whose marks are all seen. -/
def clean : Picture Rat where
  elems := [seg, mark, dot at(2, 1 / 2), node "n" "$x$" |>.pos at(2, 2)]

/-- Marks with incidental overlap that leave enough of each mark visible. -/
def partly : List (String × Picture Rat) :=
  [("two long segments under a glyph", { elems := [seg, mark,
      node "n" "■" |>.pos at(2, 1 / 2) |>.textSize 200] }),
    ("crossing lines", { elems := [seg, segment at(2, -1) at(2, 1)] })]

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
  #[("visibility: a picture of segments, a dot and a text names no mark", clean.visibility.isEmpty),
    ("visibility: a segment in the color of the dark page is named in the dark theme only",
      !darkOnly.visibility.isEmpty && darkOnly.visibility.all (·.contains "the dark theme")),
    ("visibility: area cannot excuse coverage, and one pixel cannot suffice",
      Drawing.seen 4 8 && !Drawing.seen 40 1000 && !Drawing.seen 1 1 &&
        !Drawing.seen 3 3 && !Drawing.seen 40 0),
    ("visibility: antialiasing alone cannot establish a second stroke",
      !Drawing.sufficient ⟨40, 40, 500, 4000⟩ && !Drawing.sufficient ⟨4, 4, 60, 60⟩),
    ("visibility: the geometric rules permit the pair but the pixel test finds the short end",
      sliver.hidden.isEmpty && sliver.visibility.any (·.contains "#0")),
    ("visibility: the view cannot reduce the denominator to the exposed end",
      cropped.visibility.any (·.contains "not inside the view")),
    ("visibility: a visible outline cannot stand for its obscured text",
      obscuredText.visibility.any (·.contains "box (text)")),
    ("visibility: a display too small to distinguish marks or too large to inspect fails",
      let d := clean.drawing
      (d.displayProblems Theme.light.page d.width).isEmpty &&
        !(d.displayProblems Theme.light.page 1).isEmpty &&
        !(d.displayProblems Theme.light.page 1000000).isEmpty),
    ("visibility: the two forms agree when the counts differ by rounding and the verdicts match",
      Drawing.formsAgree (some (1000, 1000)) (some (1004, 1006)) &&
        Drawing.formsAgree (some (3, 3)) (some (2, 2)) && Drawing.formsAgree none none),
    ("visibility: the two forms differ when a verdict differs, a count differs by more than \
        rounding, or one form draws the mark and the other does not",
      !Drawing.formsAgree (some (3, 4)) (some (4, 4)) &&
        !Drawing.formsAgree (some (40, 40)) (some (40, 200)) &&
        !Drawing.formsAgree (some (1000, 1000)) (some (1100, 1100)) &&
        !Drawing.formsAgree none (some (0, 0)))]

/-- The checks of the two forms of leaving a mark out, on the sample pictures, in both themes, at
`scale` pixels to a point: one task for each picture and theme, which `ioChecks` waits for. -/
def formChecks (scale : Nat := Visibility.scale) : Array (Task (String × Bool)) :=
  samples.toArray.flatMap fun (n, p) =>
    #[("light", Theme.light), ("dark", Theme.dark)].map fun (tn, th) => Task.spawn fun _ =>
      let d := p.drawing { theme := th }
      let boxes := d.visibilityCounts th.page scale
      let whole := d.leaveOneOut th.page scale
      let differ := (boxes.zip whole).filter (fun ((i, a), (j, b)) =>
        i != j || !Drawing.formsAgree a b) |>.map fun ((id, a), (_, b)) =>
          s!"{id}: {a} in the box, {b} on the whole page"
      (s!"visibility: {n} ({tn}): the box of each mark gives the verdicts and the counts of the \
          whole page" ++ (if differ.isEmpty then "" else s!"; not so for {differ.toList.take 4}"),
        boxes.size == whole.size && differ.isEmpty)

/-- The checks that take a time: the two forms on the samples, each picture and theme in a task of
its own. -/
def ioChecks : IO (Array (String × Bool)) :=
  return formChecks.map Task.get

/-- Prints the time that rebuilding the pictures of the gallery from the kernel's terms takes, as
the audit rebuilds them (`PILean.Trust.Decode`): the list of the gallery, and the chain alone. It
reads the `.olean` files of this module, so it runs where Lake sets the search path (`lake env`). -/
def decodeCost : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `PILeanTest.VisibilityChecks }] {} (loadExts := false)
  let pic := PILean.Trust.Decode.gen.PILean.Picture PILean.Trust.Decode.rat
  let list := PILean.Trust.Decode.list (PILean.Trust.Decode.prod PILean.Trust.Decode.string pic)
  let t0 ← IO.monoMsNow
  let g ← IO.lazyPure fun _ => PILean.Trust.Decode.run env (list (Lean.mkConst ``gallery))
  let t1 ← IO.monoMsNow
  let c ← IO.lazyPure fun _ =>
    PILean.Trust.Decode.run env (pic (Lean.mkConst ``PILeanTest.PictureKernel.chain))
  let t2 ← IO.monoMsNow
  let said := fun {α : Type} (r : Except String α) => match r with
    | .ok _ => "rebuilt"
    | .error e => s!"error: {e}"
  IO.println s!"the gallery from the kernel's term: {t1 - t0} ms, {said g}"
  IO.println s!"the chain from the kernel's term: {t2 - t1} ms, {said c}"

/-- Prints, for each picture of the gallery, its number of marks, the time of the check in both
themes, and the marks that it names, one to a line; then the time of rebuilding them from the
kernel's terms (`decodeCost`). -/
def costReport : IO Unit := do
  for (n, p) in gallery do
    let marks := (p.drawing).markInk.size
    let t0 ← IO.monoMsNow
    let problems ← IO.lazyPure fun _ => p.visibility
    let t1 ← IO.monoMsNow
    IO.println s!"{n}: {marks} marks, {t1 - t0} ms, {problems.length} not seen"
    for m in problems do IO.println s!"  {m}"
  decodeCost

end PILeanTest.VisibilityChecks
