/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.CompositorScenes

/-!
# The compositor's benchmark

`lake exe pilean-compositor-bench [RUNS]` times the compositor (`PILean.Compositor`) on display
lists shaped like a code editor's frames (`PILeanTest.CompositorScenes`) at Retina size,
2880 × 1800 pixels. Each case runs once to warm up and then `RUNS` times (5 by default). The
median and the range are printed, in milliseconds and in nanoseconds a pixel of the area the
case covers.

* full frame: `editorFrame` on the whole surface.
* the full frame's glyph quads, rounded boxes and rectangles, each kind alone.
* full frame in N bands: the surface cut into N bands of rows, drawn on N tasks at once, each
  task on a surface of its own with its band as the clip, then copied into one surface.
* text row: 120 glyph quads in one line (`textRow`).
* typing frame: the repaint of one line (`typingFrame`).
* clear: one opaque rectangle over the whole surface.

The surface's buffer is marked linear (`ByteArray.markLinear`), so a run with the environment
variable `LEAN_ABORT_ON_NONLINEAR=1` stops if a write would copy it.
-/

namespace PILeanTest.CompositorBench

open PILean.Compositor PILeanTest.CompositorScenes

/-- The median of a nonempty array of times. -/
def median (ts : Array Nat) : Nat := (ts.qsort (· < ·))[ts.size / 2]!

/-- Times `ops` drawn on `s`, `runs` times after one warm-up; prints a line and returns the
surface. -/
def timeCase (label : String) (pixels runs : Nat) (ops : Array Prim) (s : Surface) :
    IO Surface := do
  let mut s := run ops s
  let mut ts : Array Nat := #[]
  for _ in [0:runs] do
    let t0 ← IO.monoNanosNow
    s := run ops s
    -- Reading one pixel keeps the draw from being moved past the second clock reading.
    if s.pixel 1 1 == 1 then IO.println "?"
    let t1 ← IO.monoNanosNow
    ts := ts.push (t1 - t0)
  report label pixels ts
  return s
where
  /-- Prints the median and the range. -/
  report (label : String) (pixels : Nat) (ts : Array Nat) : IO Unit := do
    let m := median ts
    let lo := ts.foldl min m
    let hi := ts.foldl max m
    IO.println s!"{label}: median {fmt (m.toFloat / 1e6)} ms \
      (range {fmt (lo.toFloat / 1e6)}–{fmt (hi.toFloat / 1e6)}), \
      {fmt (m.toFloat / pixels.toFloat)} ns/pixel over {pixels} pixels, {ts.size} runs"
  /-- Two decimals. -/
  fmt (x : Float) : String :=
    let c := (x * 100).round
    let i := (c / 100).floor
    let f := (c - i * 100).toUInt64.toNat
    s!"{i.toUInt64.toNat}.{if f < 10 then "0" else ""}{f}"

/-- Times the full frame drawn in `n` bands of rows on `n` tasks at once. Each task draws the
whole display list on a surface of its own with its band as the base clip, so it writes only the
band's rows. The bands are then copied into one surface, and that copy is timed too. -/
def timeBands (w h n runs : Nat) : IO Unit := do
  let ops := editorFrame w h
  let bh := (h + n - 1) / n
  let bands := (Array.range n).map fun i => (i * bh, min h ((i + 1) * bh))
  let mut surfaces := bands.map fun _ => Surface.new w h
  let mut whole := Surface.new w h
  let mut ts : Array Nat := #[]
  for i in [0:runs + 1] do
    let t0 ← IO.monoNanosNow
    let tasks := (surfaces.zip bands).map fun (s, (y0, y1)) =>
      Task.spawn (prio := .dedicated) fun _ => run ops s ⟨0, y0, w, y1⟩
    surfaces := tasks.map Task.get
    let mut data := whole.data
    for (s, (y0, y1)) in surfaces.zip bands do
      data := s.data.copySlice (4 * y0 * w) data (4 * y0 * w) (4 * (y1 - y0) * w)
    whole := { whole with data }
    let t1 ← IO.monoNanosNow
    if i > 0 then ts := ts.push (t1 - t0)
  if whole.pixel 1 1 == 1 then IO.println "?"
  timeCase.report s!"full frame in {n} bands on {n} tasks, with the copy into one surface"
    (w * h) ts

/-- Runs the cases. -/
def main (args : List String) : IO UInt32 := do
  let runs := (args.headD "5").toNat?.getD 5
  let (w, h) := (2880, 1800)
  let s := Surface.new w h
  let s := { s with data := s.data.markLinear }
  IO.println s!"compositor benchmark, {w} × {h}, {runs} runs after a warm-up"
  let s ← timeCase "clear (one opaque rectangle)" (w * h) runs
    #[.rect ⟨0, 0, w, h⟩ (solid 30 30 30)] s
  let frame := editorFrame w h
  let s ← timeCase s!"full frame ({frame.size} primitives)" (w * h) runs frame s
  let quads := frame.filter fun | .quad .. => true | _ => false
  let s ← timeCase s!"  of which the {quads.size} glyph quads alone" (w * h) runs quads s
  let sdfs := frame.filter fun | .sdf .. => true | _ => false
  let s ← timeCase s!"  of which the {sdfs.size} rounded boxes alone" (w * h) runs sdfs s
  let rects := frame.filter fun | .rect .. => true | _ => false
  let s ← timeCase s!"  of which the {rects.size} rectangles alone" (w * h) runs rects s
  let row := textRow w (20 * glyphH) 120
  let s ← timeCase "text row (120 glyph quads)" (120 * glyphW * glyphH) runs row s
  let typing := typingFrame w (20 * glyphH)
  let s ← timeCase s!"typing frame ({typing.size} primitives, one line)" (w * glyphH) runs typing s
  if s.pixel 0 0 == 1 then IO.println "?"
  for n in [4, 8, 16] do
    timeBands w h n runs
  return 0

end PILeanTest.CompositorBench

/-- The benchmark's entry point. -/
def main (args : List String) : IO UInt32 := PILeanTest.CompositorBench.main args
