/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# Links that `figure_links` refuses

Fixtures for the test of `figure_links`: small figures, and small theorems that are not statements
about them. The command refuses

* a theorem about another figure;
* a true statement about a series the figure uses;
* statements that name the figure only in an unused `let`, or only as the argument of a `fun`
  that discards it.

The checks run when this module is built.
-/

namespace PILeanTest.LinkRefusals

open PILean PILean.Plot

/-- A line through three points. -/
def line : Series := .line "line" #[⟨0, 0⟩, ⟨1, 2⟩, ⟨2, 1⟩]

/-- A plot of one line. -/
@[figure]
def plot : Figure where
  title := "One line"
  panels := #[{ series := #[line] }]

/-- Another plot. -/
@[figure]
def other : Figure where
  title := "No line"

/-- An animation whose frames are empty. -/
@[figure]
def clock : Animation :=
  { width := 20, height := 20, fps := 1, duration := 1, loops := 1, text := Style.light.text,
    frame := fun _ => .group #[] }

/-- A statement about the other plot only. -/
theorem other_title : other.title = "No line" := rfl

/-- A true statement about a series of the plot, which does not name the plot. -/
theorem line_size : line.points.size = 3 := rfl

/-- A statement that names the plot only as the argument of a `fun` that discards it. -/
theorem line_size_beta :
    (fun _ : Figure => line.points.size = 3) plot :=
  line_size

set_option linter.deprecated false in
/-- The same, with the discarding `fun` passed to a `fun` that applies it to the plot, and in
the form `letFun`. -/
theorem line_size_nested :
    (fun f : Figure → Prop => f plot) (fun _ => line.points.size = 3) ∧
      letFun plot (fun _ => line.points.size = 3) :=
  ⟨line_size, line_size⟩

/-- A statement that names the plot only in a `let` whose value it does not use. -/
theorem line_size_let : let _unused := plot; line.points.size = 3 :=
  line_size

/--
error: the statement of PILeanTest.LinkRefusals.other_title does not mention the figure
PILeanTest.LinkRefusals.clock. A theorem linked to a figure must be a statement about
the figure itself: state it of PILeanTest.LinkRefusals.clock or of its fields (for
instance, begin with an equation that says which series, edges or frames
PILeanTest.LinkRefusals.clock holds), not only of definitions it is built from
-/
#guard_msgs in
figure_links clock other_title

/--
error: the statement of PILeanTest.LinkRefusals.line_size does not mention the figure
PILeanTest.LinkRefusals.plot. A theorem linked to a figure must be a statement about
the figure itself: state it of PILeanTest.LinkRefusals.plot or of its fields (for
instance, begin with an equation that says which series, edges or frames
PILeanTest.LinkRefusals.plot holds), not only of definitions it is built from
-/
#guard_msgs in
figure_links plot line_size

/--
error: the statement of PILeanTest.LinkRefusals.line_size_let does not mention the
figure PILeanTest.LinkRefusals.plot. A theorem linked to a figure must be a statement
about the figure itself: state it of PILeanTest.LinkRefusals.plot or of its fields
(for instance, begin with an equation that says which series, edges or frames
PILeanTest.LinkRefusals.plot holds), not only of definitions it is built from
-/
#guard_msgs in
figure_links plot line_size_let

/--
error: the statement of PILeanTest.LinkRefusals.line_size_beta does not mention the
figure PILeanTest.LinkRefusals.plot. A theorem linked to a figure must be a statement
about the figure itself: state it of PILeanTest.LinkRefusals.plot or of its fields
(for instance, begin with an equation that says which series, edges or frames
PILeanTest.LinkRefusals.plot holds), not only of definitions it is built from
-/
#guard_msgs in
figure_links plot line_size_beta

/--
error: the statement of PILeanTest.LinkRefusals.line_size_nested does not mention the
figure PILeanTest.LinkRefusals.plot. A theorem linked to a figure must be a statement
about the figure itself: state it of PILeanTest.LinkRefusals.plot or of its fields
(for instance, begin with an equation that says which series, edges or frames
PILeanTest.LinkRefusals.plot holds), not only of definitions it is built from
-/
#guard_msgs in
figure_links plot line_size_nested

end PILeanTest.LinkRefusals

