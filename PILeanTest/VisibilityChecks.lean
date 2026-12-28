/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import PILean.Picture
import PILean.Picture.Hiding
import PILeanTest.PictureRender
import PILeanTest.Publication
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
  `PictureRender.extras`), in both themes, each mark has the same count verdict when PILean renders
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
  [ ("a blank drawing", { elems := [] }),
    ("a nearly hidden segment", sliver),
    ("a segment cropped to its end", cropped),
    ("two coincident segments", { elems := [mark, seg, seg] }),
    ("coincident hairlines", { elems := [seg.width (1 / 10), seg.width (1 / 10)],
                               unit := some 10 }),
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

/-- A point with a halo and a separate line that must remain visible at the given width. -/
private def publicationChecks : Array (String × Bool) := Id.run do
  let mut tests := #[]
  for (theme, st) in #[("light", Style.light), ("dark", Style.dark)] do
    let seg := Plane.segment ⟨0, 0⟩ ⟨1, 0⟩
    let dot := Plane.point ⟨0.5, 0.5⟩
    let f : Plane.Figure := { items := #[seg, dot], width := 200, style := st }
    let ok := Publication.plane f 200
    let hidden := Publication.plane { f with items := #[seg, dot,
      seg.color st.background |>.named "missing"] } 200
    tests := tests.push (s!"publication: {theme} point and ring are one mark",
      ok.marks.size == 2 && ok.problems.isEmpty)
    tests := tests.push (s!"publication: {theme} halo cannot absorb an extra page-colored line",
      hidden.marks.size == 3 && hidden.problems.any (·.contains "missing"))
    let pale := { f with items := #[seg.color { st.inkPrimary with a := 5 }] }
    tests := tests.push (s!"publication: {theme} a pale mark fails at native size",
      !(Publication.plane pale 200).problems.isEmpty)
    let label := fun (a : UInt8) (op : Float) (space : Raster.Space) =>
      let sh := Canvas.Shape.text "Label 5" ⟨20, 30⟩ 24 { st.inkPrimary with a }
      let outer := Canvas.Shape.group #[.group #[sh] Affine.id op] Affine.id op
      let fr : Publication.Frame :=
        ⟨"text", outer, 180, 50, st.background, TextEngine.lettering, space, #[]⟩
      (fr.review 180).problems
    tests := tests.push (s!"publication: {theme} text contrast includes alpha and both groups",
      [Raster.Space.linear, .srgb].all fun space =>
        (label 255 1 space).isEmpty && (label 50 1 space).any (·.contains "low contrast") &&
          (label 255 0.45 space).any (·.contains "low contrast"))
    tests := tests.push (s!"publication: {theme} infinite lines terminate at the frame",
      [0.0, 1.0].all fun y =>
        let g := { f with items := #[Plane.line ⟨0, 0⟩ ⟨1, y⟩] }
        (Publication.plane g 200).problems.isEmpty)
    let cut := { f with view := some ⟨0, 0, 1, 1⟩, items := #[Plane.segment ⟨0, 0⟩ ⟨2, 2⟩] }
    tests := tests.push (s!"publication: {theme} finite segment past the frame still fails",
      (Publication.plane cut 200).problems.any (·.contains "leaves the page"))
    let p : Plot.Figure :=
      { style := st, panels := #[
          { bare := true, x := { domain := some (0, 1) },
            series := #[.line "x" #[⟨-1, 0⟩, ⟨2, 1⟩]] }] }
    tests := tests.push (s!"publication: {theme} plot retains the part in the domain",
      (Publication.plot p 640).problems.isEmpty)
    let other := fun (ps : Array Point) (markers : Bool) =>
      let f : Plot.Figure :=
        { style := st, panels := #[{ bare := true, series := #[
            .line "good" #[⟨0, 1⟩, ⟨1, 0⟩], .line "other" ps none markers] }] }
      Publication.plot f 640
    tests := tests.push (s!"publication: {theme} an empty line has only a legend, and a line of \
        one point has a dot",
      (other #[] false).problems.any (·.contains "other emitted no data shapes") &&
        (other #[⟨0.31, 0.43⟩] false).problems.isEmpty)
    let single := other #[⟨0.31, 0.43⟩] true
    tests := tests.push (s!"publication: {theme} an isolated marker has its own data shape",
      single.problems.isEmpty && single.series[1]? == some ("panel 0 series 1 other", 1))
    let bars : Plot.Figure :=
      { style := st, panels := #[{ bare := true, series := #[
          .bars #["A"] #[("first", #[1]), ("missing", #[0])] true] }] }
    tests := tests.push (s!"publication: {theme} a stack cannot stand for its missing group",
      (Publication.plot bars 640).problems.any (·.contains "missing emitted no data shapes"))
    let stack := fun (vs : Array Float) =>
      ({ style := st, panels := #[{ bare := true, series := #[
          .bars #["A", "B"] #[("first", #[2, 4]), ("next", vs)] true] }] } : Plot.Figure)
    let chart := stack #[2, 3]
    let shown := Publication.plot chart 640
    let plain := { st with majorGrid := false, minorGrid := false }
    let bare := Publication.plot { chart with style := plain } 640
    tests := tests.push (s!"publication: {theme} axes and bars can cover contextual gridlines",
      shown.problems.isEmpty && !shown.obscuredGrid.isEmpty && !shown.grid.isEmpty &&
        bare.grid.isEmpty && bare.problems.isEmpty && shown.marks.size == bare.marks.size &&
        shown.series.map Prod.snd == #[2, 2])
    tests := tests.push (s!"publication: {theme} grid context cannot excuse data or tick text",
      let lost := { chart with style := { st with inkMuted := st.background } }
      let duplicate := { p with panels := #[{ bare := true, series := #[
        .line "a" #[⟨0, 0⟩, ⟨1, 1⟩], .line "b" #[⟨0, 0⟩, ⟨1, 1⟩]] }] }
      (Publication.plot lost 640).problems.any (·.contains "low contrast") &&
        (Publication.plot duplicate 640).marks.any (!Drawing.sufficient ·.2))
    tests := tests.push (s!"publication: {theme} each bar group needs one value per category",
      [#[], #[2], #[2, 3, 4]].all fun vs =>
        let r := Publication.plot { stack vs with style := plain } 640
        r.marks.isEmpty && r.problems.any (·.contains "2 categories"))
    let barsWith := fun (cats : Array String) =>
      Publication.plot { style := st, panels := #[{ bare := true, series := #[
        .bars #["A", "B"] #[("p", #[2, 0])], .bars cats #[("q", #[0, 3])]] }] } 640
    tests := tests.push (s!"publication: {theme} compare bar keys in order",
      (barsWith #["A", "B"]).problems.isEmpty &&
        [#["C", "D"], #["B", "A"]].all fun cats =>
          (barsWith cats).problems.any (·.contains "category names or order"))
    let logPanel : Plot.Panel :=
      { x := { label := "time", scale := .log, domain := some (1, 10) }
        y := { label := "mass", domain := some (0, 1) }
        series := #[.line "red" #[⟨1, 0.3⟩, ⟨10, 0.3⟩], .line "blue" #[⟨1, 0.6⟩, ⟨10, 0.6⟩]] }
    let direct := fun (x : Float) =>
      Publication.plot { style := st, legend := false, panels := #[{ logPanel with
        notes := #[.text ⟨x, 0.42⟩ "red", .text ⟨x, 0.72⟩ "blue"] }] } 640
    tests := tests.push (s!"publication: {theme} both direct labels reach the log axis",
      (direct 2).problems.isEmpty &&
        ((direct (-1)).problems.filter (·.contains "not fully drawn")).size == 2)
    let lostNotes := Publication.plot { style := st, panels := #[{ logPanel with
      notes := #[.hband 2 3 "lost", .vband 20 30 "lost", .vline (-1) "lost",
        .point ⟨-1, 0.5⟩ "lost", .hline (0 / 0) "lost", .text ⟨2, 0.42⟩ "lost"] }] } 640
    tests := tests.push (s!"publication: {theme} one label cannot stand for dropped annotations",
      (lostNotes.problems.filter (·.contains "not fully drawn")).size == 5)
    let points : Array Point := #[⟨-1, 0.2⟩, ⟨2, 0.4⟩, ⟨3, 0.5⟩]
    let lostData := Publication.plot { style := st, panels := #[{ logPanel with
      bare := true, series := #[.line "a" points, .scatter "b" points,
        .step "c" points, .area "d" points, .errorBars "e" points #[(0.1, 0.1)],
        .band "f" #[1, 2, 3] #[0.1, 0.2] #[0.4, 0.5, 0.6]] }] } 640
    tests := tests.push (s!"publication: {theme} surviving data cannot mask projection loss",
      (lostData.problems.filter (·.contains "lost data in projection")).size == 6)
    let shared := fun (label : String) =>
      let right := { logPanel with y := { logPanel.y with label } }
      Publication.plot
        { style := st, width := 960, columns := 2, shareY := true,
          panels := #[logPanel, right] } 960
    tests := tests.push (s!"publication: {theme} shared axes preserve declared labels",
      (shared "mass").problems.isEmpty &&
        (shared "weight").problems.any (·.contains "shared vertical label"))
    let a : Animation :=
      { width := 60, height := 40, fps := 2, duration := 1, text := st.text
        background := st.background, frame := fun t =>
          let x := if t == 0 then 30 else 59
          .path (Canvas.circle ⟨x, 20⟩ 6) (some (.solid st.inkPrimary)) }
    let seq := Publication.animation a
    let frames := seq.samples.map (· 60)
    tests := tests.push (s!"publication: {theme} clipped last frame and poster both fail",
      frames.size == 3 && frames[0]?.any (·.problems.isEmpty) &&
        (frames.extract 1).all (·.problems.any (·.contains "leaves the page")) &&
        seq.gaps == #[(0, 1 / 2), (1 / 2, 1)])
  return tests

/-- Empty anchors and bare leaders need no text. A declared label needs ink of its own. -/
private def textInk (t : String) (pin : Bool) : Picture Rat :=
  let n : Elem Rat := node "box" (if pin then "" else t) |>.shape .rect |>.minSize 50 40
  { elems := [if pin then n.pin t else n], unit := some 10 }

/-- The checks of the attacks and of the clean picture. -/
def checks : Array (String × Bool) :=
  publicationChecks ++ (attacks.map fun (n, p) =>
    (s!"visibility: {n}: a mark is named", !p.visibility.isEmpty)).toArray ++
  (partly.map fun (n, p) =>
    (s!"visibility: {n}: no mark is named", p.visibility.isEmpty)).toArray ++
  #[("visibility: the surface limit precedes the comparison budget",
      let d : Drawing := { width := 4096, height := 4097,
                           markInk := Array.replicate 4 ("mark", true, none) }
      match d.evidence Theme.light.page 1 with
      | .error e => e.contains "limit 16777216 pixels"
      | .ok _ => false),
    ("publication: stop before expanding deeply nested or dense drawings",
      let sh := Canvas.Shape.group #[]
      let fr : Publication.Frame :=
        ⟨"tree", sh, 100, 100, Style.light.background, Style.light.text, .linear, #[]⟩
      let deep := (Array.range 70).foldl (fun c _ => Canvas.Shape.group #[c]) sh
      let dense := (Array.range 15).foldl (fun c _ => Canvas.Shape.group #[c, c]) sh
      ({ fr with shape := deep }.review 100).problems.any (·.contains "nested groups") &&
        ({ fr with shape := dense }.review 100).problems.any (·.contains "shape nodes")),
    ("publication: an empty plain node is an anchor, a blank label is not",
      [Theme.light, Theme.dark].all fun th =>
        let sample := fun (text : String) =>
          let pic : Picture Rat :=
            { elems := [node "n" text |>.pos at(0,0), segment at(0,0) at(2,2)] }
          Publication.picture pic th pic.drawing.width
        let ok := sample ""
        ok.anchors == #["n"] && ok.marks.size == 1 && ok.problems.isEmpty &&
          (sample " ").anchors.isEmpty && !(sample " ").problems.isEmpty),
    ("publication: the display scale uses one of the sixty nested group levels",
      let sh := Canvas.Shape.text "A" ⟨10, 20⟩ 14 Style.light.inkPrimary
      let nested := fun k => (Array.range k).foldl (fun c _ => Canvas.Shape.group #[c]) sh
      let fr : Publication.Frame :=
        ⟨"tree", nested 59, 40, 40, Style.light.background, TextEngine.lettering, .srgb, #[]⟩
      (fr.review 40).problems.isEmpty && (Visibility.checkShape (nested 60)).isOk &&
        ({ fr with shape := nested 60 }.review 40).problems.any (·.contains "nested groups")),
    ("visibility: a declared label cannot leave only its line or box",
      [true, false].all fun pin =>
        [" ", "$ $", "$\\,$"].all fun t =>
          (textInk t pin).visibility.any (·.contains "has no ink")),
    ("visibility: empty anchors and bare leaders need no label",
      [true, false].all fun pin => (textInk "" pin).visibility.isEmpty &&
        (textInk "x" pin).visibility.isEmpty),
    ("visibility: a picture of segments, a dot and a text names no mark", clean.visibility.isEmpty),
    ("visibility: a segment in the color of the dark page is named in the dark theme only",
      !darkOnly.visibility.isEmpty && darkOnly.visibility.all (·.contains "the dark theme")),
    ("visibility: area cannot excuse coverage, and one pixel cannot suffice",
      Drawing.seen 4 8 && !Drawing.seen 40 1000 && !Drawing.seen 1 1 &&
        !Drawing.seen 3 3 && !Drawing.seen 40 0),
    ("visibility: antialiasing alone cannot establish a second stroke",
      !Drawing.sufficient ⟨40, 40, 500, 4000, 40⟩ && !Drawing.sufficient ⟨4, 4, 60, 60, 4⟩),
    ("visibility: the geometric rules permit the pair but the pixel test finds the short end",
      sliver.hidden.isEmpty && sliver.visibility.any (·.contains "#0")),
    ("visibility: the view cannot reduce the denominator to the exposed end",
      cropped.visibility.any (·.contains "not inside the view")),
    ("visibility: a visible outline cannot stand for its obscured text",
      obscuredText.visibility.any (·.contains "box (text)")),
    ("publication: check the scaled label size even where the picture still has ink",
      let d := clean.drawing
      (Publication.picture clean Theme.light d.width).problems.isEmpty &&
        (Publication.picture clean Theme.dark (d.width / 3)).problems.any
          (·.contains "smaller than 9 pixels")),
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
`scale` samples per canvas pixel along each axis: one task per picture and theme. -/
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

/-- Exercise the publication runner. Missing measurements and a single lost mark must
block the result. The runner must still visit every frame of both themes. -/
def runnerCheck : IO Bool := do
  let series := fun (style : Style) (hide : Bool) =>
    let f : Plane.Figure := { style, items := #[Plane.point ⟨0, 0⟩] }
    let g := if hide then { f with items := #[(Plane.point ⟨0, 0⟩).color style.background] }
      else f
    ({ samples := #[Publication.plane g, Publication.plane f] } : Publication.Sequence)
  let count ← IO.mkRef 0
  let run := fun hide widths => do
    count.set 0
    try
      Publication.check "point" (series Style.light hide) (series Style.dark false) widths
        fun _ _ => count.modify (· + 1)
      return true
    catch _ => return false
  let positive ← run false #[(360, 360)]
  let n ← count.get
  let negative ← run true #[(360, 360)]
  let m ← count.get
  let absent ← run false #[]
  let anim := fun (st : Style) (fps : Nat) (duration poster : Float) =>
    Publication.animation
      { width := 100, height := 40, fps, duration, text := st.text
        posterTime := some poster, background := st.background, frame := fun _ =>
          .path (Canvas.circle ⟨30, 20⟩ 8) (some (.solid st.inkPrimary)) }
  let light := anim Style.light 2 1 0
  let dark := anim Style.dark 2 1 0
  let paired := fun (other : Publication.Sequence) => do
    try
      Publication.check "animation control" light other #[(100, 100)] fun _ _ => pure ()
      return true
    catch _ => return false
  unless ← paired dark do return false
  let swap := { dark with samples := dark.samples.reverse }
  for mismatch in #[anim Style.dark 4 0.5 0, anim Style.dark 2 1 0.5, swap,
      { dark with gaps := #[] }] do
    if ← paired mismatch then return false
  let longer := anim Style.dark 2 1.125 0
  return positive && n == 4 && !negative && m == 4 && !absent &&
    longer.gaps.back? == some (1, 9 / 8)

/-- Compare the boxed and whole-page counts and check the publication runner. -/
def ioChecks : IO (Array (String × Bool)) := do
  return (formChecks.map Task.get).push ("publication: missing evidence fails", ← runnerCheck)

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
