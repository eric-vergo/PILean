/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanMathlib.Examples.LieTheoryFigures

/-!
# Figures of Lie theory: the theorems

Each figure of `PILeanMathlib.Examples.LieTheoryFigures` is linked by `figure_links` to a theorem
that states, with Mathlib's definitions, what it draws.

## Main results

* `e8Figure_spec`: the diagram joins the vertices whose entries in `CartanMatrix.E 8` are not zero,
  and no other finite Cartan matrix has this diagram.
* `cartanFigure_spec`: the nine matrices are finite Cartan matrices, and they are the matrices of
  the types whose names stand beside the diagrams.
* `g2RootsFigure_spec`: the arrows are the twelve roots of the root system that Mathlib makes from
  `CartanMatrix.G₂`.
* `g2OrbitFigure_spec`: the dots are the orbit of `ω₁ + ω₂` under Mathlib's Weyl group.
* `dualRootsFigure_spec`: the combinations of the simple roots that are drawn on the left are the
  roots of the root system of `CartanMatrix.B 2`, and those of the simple coroots that are drawn on
  the right are its coroots.
* `h4Figure_spec`: the lines are the entries of `CoxeterMatrix.H₄` other than 2, and generators
  without a line commute.
* `coxeterFigure_spec`: the numbers in the diagrams of the types A, B, E and F are the orders of the
  products of two simple reflections in Mathlib's Weyl groups.
-/

open Matrix Set

namespace PILeanMathlib.Examples

open PILean PILean.Exact PILean.Picture PILean.Algebra

/-! ### Dynkin diagrams -/

/-- `e8` is Mathlib's matrix, and it is a finite Cartan matrix. Two vertices are joined exactly when
their entry is not zero, by the bond of the two entries, and a finite Cartan matrix with the same
bonds is `e8`. -/
theorem e8Figure_spec :
    e8Figure = {
      title := "The Dynkin diagram of type E8"
      description := "Seven vertices in a row, numbered 1, 3, 4, 5, 6, \
        7 and 8, and the vertex 2 above the vertex 4."
      unit := some 44
      elems := [e8.dynkin] } ∧
    e8 = CartanMatrix.E 8 ∧
    e8.IsFiniteCartan ∧
    (∀ (i j : Fin 8) (s : BondSign),
      (((i : ℕ), (j : ℕ)), s) ∈ (Cartan.ofMatrix e8).bonds ↔
      i < j ∧ e8 i j ≠ 0 ∧ s = BondSign.ofEntries (e8 i j) (e8 j i)) ∧
    (∀ A : Matrix (Fin 8) (Fin 8) ℤ, A.IsFiniteCartan →
      (Cartan.ofMatrix A).bonds = (Cartan.ofMatrix e8).bonds → A = e8) ∧
    figure_pins% e8Figure trusting Mathlib :=
  have h : e8.IsFiniteCartan := CartanMatrix.isFiniteCartan_E le_rfl
  ⟨rfl, rfl, h, Cartan.mem_bonds_ofMatrix e8, fun _ hA => Cartan.eq_of_bonds_eq hA h,
    by figure_pins⟩

figure_links e8Figure e8Figure_spec trusting Mathlib

/-- The nine matrices are finite Cartan matrices, so each is the matrix of a root system, and they
are the matrices of the types that the diagrams have as names. -/
theorem cartanFigure_spec :
    cartanFigure = {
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
          node "" "$G_2$" |>.pos at(49 / 4, -7) ] } ∧
    ((CartanMatrix.A 5).IsFiniteCartan ∧ (CartanMatrix.B 5).IsFiniteCartan ∧
      (CartanMatrix.C 5).IsFiniteCartan ∧ (CartanMatrix.D 6).IsFiniteCartan ∧
      (CartanMatrix.E 6).IsFiniteCartan ∧ (CartanMatrix.E 7).IsFiniteCartan ∧
      (CartanMatrix.E 8).IsFiniteCartan ∧ CartanMatrix.F₄.IsFiniteCartan ∧
      CartanMatrix.G₂.IsFiniteCartan) ∧
    ((Dynkin.A 5).cartan = .ofMatrix (CartanMatrix.A 5) ∧
      (Dynkin.B 5).cartan = .ofMatrix (CartanMatrix.B 5) ∧
      (Dynkin.C 5).cartan = .ofMatrix (CartanMatrix.C 5) ∧
      (Dynkin.D 6).cartan = .ofMatrix (CartanMatrix.D 6) ∧
      (Dynkin.E 6).cartan = .ofMatrix (CartanMatrix.E 6) ∧
      (Dynkin.E 7).cartan = .ofMatrix (CartanMatrix.E 7) ∧
      (Dynkin.E 8).cartan = .ofMatrix (CartanMatrix.E 8) ∧
      Dynkin.F.cartan = .ofMatrix CartanMatrix.F₄ ∧
      Dynkin.G.cartan = .ofMatrix CartanMatrix.G₂) ∧
    figure_pins% cartanFigure trusting Mathlib :=
  ⟨rfl,
    ⟨CartanMatrix.isFiniteCartan_A 5, CartanMatrix.isFiniteCartan_B 5,
      CartanMatrix.isFiniteCartan_C 5, CartanMatrix.isFiniteCartan_D 6,
      CartanMatrix.isFiniteCartan_E (by decide), CartanMatrix.isFiniteCartan_E (by decide),
      CartanMatrix.isFiniteCartan_E le_rfl, CartanMatrix.isFiniteCartan_F₄,
      CartanMatrix.isFiniteCartan_G₂⟩,
    ⟨DynkinType.cartan_A 5, DynkinType.cartan_B 5, DynkinType.cartan_C 5, DynkinType.cartan_D 6,
      DynkinType.cartan_E 6, DynkinType.cartan_E 7, DynkinType.cartan_E 8, DynkinType.cartan_F,
      DynkinType.cartan_G⟩,
    by figure_pins⟩

figure_links cartanFigure cartanFigure_spec trusting Mathlib

/-! ### Root systems and weights -/

/-- `g2` is Mathlib's matrix, and its system `Rank2.G2` is drawn. The roots of the root system that
Mathlib makes from `g2` are the drawn combinations of the two simple roots, twelve of them, and the
arrows are their images under the linear map that takes the simple roots to the thick arrows. -/
theorem g2RootsFigure_spec :
    g2RootsFigure = {
      title := "The root system of type G2"
      description := "Twelve arrows from a point, six short and six long ones. The two simple \
        roots are thick, the positive roots have names, the dominant chamber is blue, and the \
        lines of the reflections are dashed."
      unit := some 40
      elems := [g2.drawRoots .positive] } ∧
    g2 = CartanMatrix.G₂ ∧
    g2.drawRoots .positive = Rank2.G2.draw .positive ∧
    (∃ hA : g2.IsFiniteCartan,
      range (hA.toRootPairing ℝ).root =
        {v | ∃ r ∈ Rank2.G2.coeffs, v = ![(r.1 : ℝ), (r.2 : ℝ)]} ∧
      Rank2.G2.plane '' range (hA.toRootPairing ℝ).root = Rank2.G2.arrowSet) ∧
    (Rank2.G2.coeffs.Nodup ∧ Rank2.G2.coeffs.length = 12) ∧
    figure_pins% g2RootsFigure trusting Mathlib :=
  have h : Rank2.ofMatrix? g2 = some Rank2.G2 := by decide +kernel
  have hA : g2.IsFiniteCartan := CartanMatrix.isFiniteCartan_G₂
  ⟨rfl, rfl, Matrix.drawRoots_eq h _ _ _ _ _,
    ⟨hA, Rank2.range_root_toRootPairing hA ℝ h, Rank2.image_range_root_toRootPairing hA h⟩,
    by decide +kernel, by figure_pins⟩

figure_links g2RootsFigure g2RootsFigure_spec trusting Mathlib

/-- The dots are the orbit of `ω₁ + ω₂` under the Weyl group of the root system that Mathlib makes
from `g2`, on the page, and there are twelve of them. The two weights are the dual basis of the
simple coroots. -/
theorem g2OrbitFigure_spec :
    g2OrbitFigure = {
      title := "An orbit of the Weyl group of type G2"
      description := "Twelve dots, the corners of a figure whose sides have two lengths. The \
        weight with a name is in the tinted dominant chamber, and the lines of the reflections are \
        dashed."
      unit := some 40
      elems := [g2.drawOrbit 1 1 (name := "\\omega_1 + \\omega_2")] } ∧
    g2 = CartanMatrix.G₂ ∧
    g2.drawOrbit 1 1 (name := "\\omega_1 + \\omega_2") =
      Rank2.G2.orbitDiagram 1 1 (name := "\\omega_1 + \\omega_2") ∧
    (∃ hA : g2.IsFiniteCartan,
      (∀ i j, (hA.toRootPairing ℝ).coroot' (hA.rootPairingBaseEquiv ℝ i)
        (g2.fundamentalWeight ℝ j) = if j = i then 1 else 0) ∧
      Rank2.G2.plane '' MulAction.orbit (hA.toRootPairing ℝ).weylGroup
        (g2.fundamentalWeight ℝ 0 + g2.fundamentalWeight ℝ 1) = Rank2.G2.orbitSet (1, 1)) ∧
    ((Rank2.G2.orbit (1, 1)).Nodup ∧ (Rank2.G2.orbit (1, 1)).length = 12) ∧
    figure_pins% g2OrbitFigure trusting Mathlib :=
  have h : Rank2.ofMatrix? g2 = some Rank2.G2 := by decide +kernel
  have hA : g2.IsFiniteCartan := CartanMatrix.isFiniteCartan_G₂
  ⟨rfl, rfl, Matrix.drawOrbit_eq h _ _ _ _ _,
    ⟨hA, hA.coroot'_fundamentalWeight ℝ, by simpa using Rank2.image_orbit hA h (1, 1)⟩,
    by decide +kernel, by figure_pins⟩

figure_links g2OrbitFigure g2OrbitFigure_spec trusting Mathlib

/-- `b2` is Mathlib's matrix. The roots of its root system are the combinations of the simple roots
that are drawn on the left, and the coroots are the combinations of the simple coroots that are
drawn on the right. -/
theorem dualRootsFigure_spec :
    dualRootsFigure = {
      title := "A root system and its dual"
      description := "Two systems of eight arrows. In the left one the simple root alpha 1 is the \
        long one, and in the right one the simple coroot of alpha 1 is the short one."
      unit := some 40
      elems :=
        [ b2.drawRoots .positive,
          b2ᵀ.drawRoots .positive (names := ("\\alpha_1^\\vee", "\\alpha_2^\\vee"))
            |>.shift (7, 0) ] } ∧
    b2 = CartanMatrix.B 2 ∧
    (b2.drawRoots .positive = Rank2.B2.draw .positive ∧
      b2ᵀ.drawRoots .positive (names := ("\\alpha_1^\\vee", "\\alpha_2^\\vee")) =
        Rank2.C2.draw .positive (names := ("\\alpha_1^\\vee", "\\alpha_2^\\vee"))) ∧
    (∃ hA : b2.IsFiniteCartan,
      let P := hA.toRootPairing ℝ
      let e := hA.rootPairingBaseEquiv ℝ
      range P.root =
        {v | ∃ r ∈ (Rank2.B2 : Rank2 (QSqrt 3)).coeffs,
          v = r.1 • P.root (e 0) + r.2 • P.root (e 1)} ∧
      range P.coroot = {v | ∃ r ∈ (Rank2.C2 : Rank2 (QSqrt 3)).coeffs,
        v = r.1 • P.coroot (e 0) + r.2 • P.coroot (e 1)}) ∧
    figure_pins% dualRootsFigure trusting Mathlib :=
  have h : Rank2.ofMatrix? b2 = some Rank2.B2 := by decide +kernel
  have h' : Rank2.ofMatrix? b2ᵀ = some Rank2.C2 := by decide +kernel
  have hA : b2.IsFiniteCartan := CartanMatrix.isFiniteCartan_B 2
  ⟨rfl, rfl, ⟨Matrix.drawRoots_eq h _ _ _ _ _, Matrix.drawRoots_eq h' _ _ _ _ _⟩,
    ⟨hA, Rank2.range_root_of_matrix _ (hA.rootPairingBase ℝ) _
        (hA.rootPairingBase_cartanMatrix_eq ℝ) h,
      Rank2.range_coroot_of_matrix _ (hA.rootPairingBase ℝ) _
        (hA.rootPairingBase_cartanMatrix_eq ℝ) h'⟩,
    by figure_pins⟩

figure_links dualRootsFigure dualRootsFigure_spec trusting Mathlib

/-! ### Coxeter diagrams -/

/-- `h4` is Mathlib's matrix. Two vertices are joined exactly when their entry is not 2, and a
Coxeter matrix with the same lines is `h4`. In a group with this matrix, generators without a line
between them commute, and the product of the last two generators has the fifth power 1. -/
theorem h4Figure_spec :
    h4Figure = {
      title := "The Coxeter diagram of type H4"
      description := "Four vertices in a row with the names of the generators s1 to s4. The last \
        line has the number 5."
      unit := some 44
      elems := [h4.diagram .generators] } ∧
    h4 = CoxeterMatrix.H₄ ∧
    (Coxeter.ofMatrix h4).edges = [((0, 1), 3), ((1, 2), 3), ((2, 3), 5)] ∧
    (∀ (i j : Fin 4) (m : ℕ), (((i : ℕ), (j : ℕ)), m) ∈ (Coxeter.ofMatrix h4).edges ↔
      i < j ∧ h4 i j ≠ 2 ∧ m = h4 i j) ∧
    (∀ M : CoxeterMatrix (Fin 4), (Coxeter.ofMatrix M).edges = (Coxeter.ofMatrix h4).edges →
      M = h4) ∧
    (∀ (i j : Fin 4), i < j → (∀ m, (((i : ℕ), (j : ℕ)), m) ∉ (Coxeter.ofMatrix h4).edges) →
      Commute (h4.simple i) (h4.simple j)) ∧
    (h4.simple 2 * h4.simple 3) ^ 5 = 1 ∧
    figure_pins% h4Figure trusting Mathlib :=
  ⟨rfl, rfl, by decide +kernel, Coxeter.mem_edges_ofMatrix h4, fun _ h => Coxeter.eq_of_edges_eq h,
    fun _ _ hij h => Coxeter.commute_of_notMem_edges h4.toCoxeterSystem hij h,
    h4.toCoxeterSystem.simple_mul_simple_pow 2 3, by figure_pins⟩

figure_links h4Figure h4Figure_spec trusting Mathlib

/-- For the types A, B, E and F, the usual rule gives the matrix that is drawn for the Cartan matrix
with the same name, and its entries are the orders of the products of two simple reflections in the
Weyl group of the root system that Mathlib makes from this Cartan matrix. For the other types the
lines are listed. -/
theorem coxeterFigure_spec :
    coxeterFigure = {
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
          node "" "$E_8$" |>.pos at(7, -7) ] } ∧
    ((Cartan.ofMatrix (CartanMatrix.A 5)).coxeter = .ofMatrix (.A 5) ∧
      (Cartan.ofMatrix (CartanMatrix.B 5)).coxeter = .ofMatrix (.B 5) ∧
      (Cartan.ofMatrix CartanMatrix.F₄).coxeter = .ofMatrix .F₄ ∧
      (Cartan.ofMatrix (CartanMatrix.E 6)).coxeter = .ofMatrix .E₆ ∧
      (Cartan.ofMatrix (CartanMatrix.E 7)).coxeter = .ofMatrix .E₇ ∧
      (Cartan.ofMatrix (CartanMatrix.E 8)).coxeter = .ofMatrix .E₈) ∧
    ((∃ hA : (CartanMatrix.A 5).IsFiniteCartan, ∀ i j,
        CoxeterMatrix.A 5 i j = orderOf (hA.simpleReflection ℚ i * hA.simpleReflection ℚ j)) ∧
      (∃ hA : (CartanMatrix.B 5).IsFiniteCartan, ∀ i j,
        CoxeterMatrix.B 5 i j = orderOf (hA.simpleReflection ℚ i * hA.simpleReflection ℚ j)) ∧
      (∃ hA : CartanMatrix.F₄.IsFiniteCartan, ∀ i j,
        CoxeterMatrix.F₄ i j = orderOf (hA.simpleReflection ℚ i * hA.simpleReflection ℚ j)) ∧
      (∃ hA : (CartanMatrix.E 6).IsFiniteCartan, ∀ i j,
        CoxeterMatrix.E₆ i j = orderOf (hA.simpleReflection ℚ i * hA.simpleReflection ℚ j)) ∧
      (∃ hA : (CartanMatrix.E 7).IsFiniteCartan, ∀ i j,
        CoxeterMatrix.E₇ i j = orderOf (hA.simpleReflection ℚ i * hA.simpleReflection ℚ j)) ∧
      (∃ hA : (CartanMatrix.E 8).IsFiniteCartan, ∀ i j,
        CoxeterMatrix.E₈ i j = orderOf (hA.simpleReflection ℚ i * hA.simpleReflection ℚ j))) ∧
    ((Coxeter.ofMatrix (.I 3)).edges = [((0, 1), 5)] ∧
      (Coxeter.ofMatrix .H₃).edges = [((0, 1), 3), ((1, 2), 5)] ∧
      (Coxeter.ofMatrix .H₄).edges = [((0, 1), 3), ((1, 2), 3), ((2, 3), 5)]) ∧
    figure_pins% coxeterFigure trusting Mathlib :=
  ⟨rfl,
    ⟨Cartan.coxeter_A 5, Cartan.coxeter_B 5, Cartan.coxeter_F₄, Cartan.coxeter_E₆,
      Cartan.coxeter_E₇, Cartan.coxeter_E₈⟩,
    ⟨⟨CartanMatrix.isFiniteCartan_A 5,
        Cartan.apply_eq_orderOf_simpleReflection _ ℚ (Cartan.coxeter_A 5)⟩,
      ⟨CartanMatrix.isFiniteCartan_B 5,
        Cartan.apply_eq_orderOf_simpleReflection _ ℚ (Cartan.coxeter_B 5)⟩,
      ⟨CartanMatrix.isFiniteCartan_F₄,
        Cartan.apply_eq_orderOf_simpleReflection _ ℚ Cartan.coxeter_F₄⟩,
      ⟨CartanMatrix.isFiniteCartan_E (by decide),
        Cartan.apply_eq_orderOf_simpleReflection _ ℚ Cartan.coxeter_E₆⟩,
      ⟨CartanMatrix.isFiniteCartan_E (by decide),
        Cartan.apply_eq_orderOf_simpleReflection _ ℚ Cartan.coxeter_E₇⟩,
      ⟨CartanMatrix.isFiniteCartan_E (by decide),
        Cartan.apply_eq_orderOf_simpleReflection _ ℚ Cartan.coxeter_E₈⟩⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by figure_pins⟩

figure_links coxeterFigure coxeterFigure_spec trusting Mathlib

end PILeanMathlib.Examples
