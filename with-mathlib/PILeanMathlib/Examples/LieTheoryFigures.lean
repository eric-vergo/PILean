/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Trust.Attr
import PILeanMathlib.CartanMatrix
import PILeanMathlib.Coxeter
import PILeanMathlib.RootSystem

/-!
# Figures of Lie theory: the figures

Each figure first names an object of Mathlib and then draws it. `PILeanMathlib.Examples.LieTheory`
proves what the figures show.

## Main definitions

* `e8`, `e8Figure`: a Cartan matrix and its Dynkin diagram.
* `cartanFigure`: the Dynkin diagrams of Mathlib's named Cartan matrices.
* `g2`, `g2RootsFigure`, `g2OrbitFigure`: a root system and the orbit of a weight.
* `b2`, `dualRootsFigure`: a root system and its dual.
* `h4`, `h4Figure`, `coxeterFigure`: Coxeter diagrams.
* `rationalPictures`, `irrationalPictures`, `lieTheoryDrawings`: the pictures with the names
  of their files.
-/

open Matrix

namespace PILeanMathlib.Examples

open PILean PILean.Exact PILean.Picture PILean.Algebra

/-! ### Dynkin diagrams -/

/-- The Cartan matrix of type E₈. -/
def e8 : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E 8

/-- The Dynkin diagram of type E₈. -/
@[figure]
def e8Figure : Picture ℚ where
  title := "The Dynkin diagram of type E8"
  description := "Seven vertices in a row, numbered 1, 3, 4, 5, 6, 7 and 8, and the vertex 2 above \
    the vertex 4."
  unit := some 44
  elems := [e8.dynkin]

/-- The Dynkin diagrams of Mathlib's named Cartan matrices. -/
@[figure]
def cartanFigure : Picture ℚ where
  title := "The Dynkin diagrams of the named Cartan matrices"
  description := "Nine diagrams in rows: A5, B5, C5, D6, E6, E7, E8, F4 and G2, with the \
    simple roots numbered. Arrows point to the shorter roots."
  unit := some 30
  elems :=
    [ (CartanMatrix.A 5).dynkin,
      (CartanMatrix.B 5).dynkin |>.shift (8, 0),
      (CartanMatrix.C 5).dynkin |>.shift (0, -2),
      (CartanMatrix.D 6).dynkin |>.shift (8, -2),
      (CartanMatrix.E 6).dynkin |>.shift (0, -9 / 2),
      (CartanMatrix.E 7).dynkin |>.shift (8, -9 / 2),
      (CartanMatrix.E 8).dynkin |>.shift (0, -7),
      CartanMatrix.F₄.dynkin |>.shift (8, -7),
      CartanMatrix.G₂.dynkin |>.shift (13, -7),
      node "" "$A_5$" |>.pos at(-1, 0),
      node "" "$B_5$" |>.pos at(7, 0),
      node "" "$C_5$" |>.pos at(-1, -2),
      node "" "$D_6$" |>.pos at(7, -2),
      node "" "$E_6$" |>.pos at(-1, -9 / 2),
      node "" "$E_7$" |>.pos at(7, -9 / 2),
      node "" "$E_8$" |>.pos at(-1, -7),
      node "" "$F_4$" |>.pos at(7, -7),
      node "" "$G_2$" |>.pos at(49 / 4, -7) ]

/-! ### Root systems and weights -/

/-- The Cartan matrix of type G₂. Its first simple root is the long one. -/
def g2 : Matrix (Fin 2) (Fin 2) ℤ := CartanMatrix.G₂

/-- The root system of type G₂ with the names of its positive roots. -/
@[figure]
def g2RootsFigure : Picture (QSqrt 3) where
  title := "The root system of type G2"
  description := "Twelve arrows from a point, six short and six long ones. The two simple \
    roots are thick, the positive roots have names, the dominant chamber is blue, and the \
    lines of the reflections are dashed."
  unit := some 40
  elems := [g2.drawRoots .positive]

/-- The orbit of the sum of the two fundamental weights of type G₂ under the Weyl group. -/
@[figure]
def g2OrbitFigure : Picture (QSqrt 3) where
  title := "An orbit of the Weyl group of type G2"
  description := "Twelve dots, the corners of a figure whose sides have two lengths. The \
    weight with a name is in the tinted dominant chamber, and the lines of the reflections are \
    dashed."
  unit := some 40
  elems := [g2.drawOrbit 1 1 (name := "\\omega_1 + \\omega_2")]

/-- The Cartan matrix of type B₂. -/
def b2 : Matrix (Fin 2) (Fin 2) ℤ := CartanMatrix.B 2

/-- The root system of type B₂, and the one of its coroots, whose Cartan matrix is the transpose. -/
@[figure]
def dualRootsFigure : Picture (QSqrt 3) where
  title := "A root system and its dual"
  description := "Two systems of eight arrows. In the left one the simple root alpha 1 is the long \
    one, and in the right one the simple coroot of alpha 1 is the short one."
  unit := some 40
  elems :=
    [ b2.drawRoots .positive,
      b2ᵀ.drawRoots .positive (names := ("\\alpha_1^\\vee", "\\alpha_2^\\vee")) |>.shift (7, 0) ]

/-! ### Coxeter diagrams -/

/-- The Coxeter matrix of type H₄, the symmetries of the 600-cell. -/
def h4 : CoxeterMatrix (Fin 4) := CoxeterMatrix.H₄

/-- The Coxeter diagram of type H₄. -/
@[figure]
def h4Figure : Picture ℚ where
  title := "The Coxeter diagram of type H4"
  description := "Four vertices in a row with the names of the generators s1 to s4. The last line \
    has the number 5."
  unit := some 44
  elems := [h4.diagram .generators]

/-- Coxeter diagrams of Mathlib's named Coxeter matrices. -/
@[figure]
def coxeterFigure : Picture ℚ where
  title := "The Coxeter diagrams of the named Coxeter matrices"
  description := "Nine diagrams in rows: A5, B5, I2(5), H3, H4, F4, E6, E7 and E8. A line \
    without a number has the number 3."
  unit := some 30
  elems :=
    [ (CoxeterMatrix.A 5).diagram,
      (CoxeterMatrix.B 5).diagram |>.shift (8, 0),
      (CoxeterMatrix.I 3).diagram |>.shift (0, -2),
      CoxeterMatrix.H₃.diagram |>.shift (4, -2),
      CoxeterMatrix.H₄.diagram |>.shift (9, -2),
      CoxeterMatrix.F₄.diagram |>.shift (0, -9 / 2),
      CoxeterMatrix.E₆.diagram |>.shift (8, -9 / 2),
      CoxeterMatrix.E₇.diagram |>.shift (0, -7),
      CoxeterMatrix.E₈.diagram |>.shift (8, -7),
      node "" "$A_5$" |>.pos at(-1, 0),
      node "" "$B_5$" |>.pos at(7, 0),
      node "" "$I_2(5)$" |>.pos at(-1, -2),
      node "" "$H_3$" |>.pos at(3, -2),
      node "" "$H_4$" |>.pos at(8, -2),
      node "" "$F_4$" |>.pos at(-1, -9 / 2),
      node "" "$E_6$" |>.pos at(7, -9 / 2),
      node "" "$E_7$" |>.pos at(-1, -7),
      node "" "$E_8$" |>.pos at(7, -7) ]

/-! ### The gallery -/

/-- The pictures over ℚ with the names of their files. -/
def rationalPictures : List (String × Picture ℚ) :=
  [("lie-e8", e8Figure), ("lie-cartan", cartanFigure), ("lie-h4", h4Figure),
    ("lie-coxeter", coxeterFigure)]

/-- The pictures over ℚ(√3) with the names of their files. -/
def irrationalPictures : List (String × Picture (QSqrt 3)) :=
  [("lie-g2-roots", g2RootsFigure), ("lie-g2-orbit", g2OrbitFigure),
    ("lie-dual-roots", dualRootsFigure)]

/-- The pictures with the names of their files, for the light and the dark theme. -/
def lieTheoryDrawings : List (String × (Theme → Drawing)) :=
  (rationalPictures.map fun (n, p) => (n, fun theme => p.drawing { theme })) ++
    irrationalPictures.map fun (n, p) => (n, fun theme => p.drawing { theme })

end PILeanMathlib.Examples
