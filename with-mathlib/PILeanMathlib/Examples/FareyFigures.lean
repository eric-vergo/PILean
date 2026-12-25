/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILeanMathlib.Farey

/-!
# A continued fraction in the Farey tessellation: the figure

The figure draws the continued fraction of `5 / 8` as a path in the Farey tessellation of the upper
half-plane. `PILeanMathlib.Examples.Farey` proves what it shows.
-/

namespace PILeanMathlib.Examples

open PILean PILean.Hyperbolic PILean.Picture

/-- The number whose continued fraction is drawn. -/
def ratio : Rat := 5 / 8

/-- The convergents of `5 / 8`, from 0 to `5 / 8`, as a path in the Farey tessellation. Each side
of the tessellation joins two fractions `p / q` and `r / s` with `q r - p s = 1`. -/
@[figure]
def continuedFractionFigure : Picture Rat where
  title := "The continued fraction of 5/8 in the Farey tessellation"
  width := 720
  elems := [
    Modular.drawFarey 8 |>.thin,
    Modular.drawConvergents ratio |>.accent 1 |>.thick,
    UHP.axis (-1 / 20) (21 / 20),
    dot (.pt (0, 0)) |>.label "$0$" .below,
    dot (.pt (1, 0)) |>.label "$1$" .below,
    dot (.pt (1 / 2, 0)) |>.label "$1/2$" .below,
    dot (.pt (2 / 3, 0)) |>.label "$2/3$" .belowRight,
    dot (.pt (5 / 8, 0)) |>.label "$5/8$" .belowLeft]

/-- The pictures of this module with the names of their files. -/
def fareyPictures : Array (String × Picture Rat) :=
  #[("continued-fraction", continuedFractionFigure)]

end PILeanMathlib.Examples
