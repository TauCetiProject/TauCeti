/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Spanning
import TauCeti.GroupTheory.Coxeter.Length

/-!
# Finiteness and a lower bound for the coloured degree filtration

For filtered parameters, every stage of the coloured degree filtration is finite over the
coefficient ring, and all sufficiently negative stages vanish. In particular the filtration
is separated, even when the parameters are not homogeneous.

Reduced normal forms have a uniformly bounded crossing degree. Their dot degrees are
positive, so only finitely many normal forms have degree below any fixed bound. These facts
supply the finiteness and boundedness needed to pass between filtered algebras and their
associated graded algebras, and descend to cyclotomic quotients. No Noetherian, domain or
nonzero-ring hypothesis is required.

The counting and lower-bound arguments adapt the homogeneous formalization in
`TauCeti.RepresentationTheory.KLR.Graded.Finite` from exact degrees to sublevel sets.
Both modules now use the shared normal-form finiteness and lower-bound lemmas there.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, for the reduced normal forms.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

/-- For filtered parameters, every stage of the degree filtration is finitely generated over
the coefficient ring. -/
theorem finite_degreeFiltration_of_isFiltered (hP : P.IsFiltered) (d : ℤ) :
    Module.Finite k (degreeFiltration P n d) := by
  let cs := permCoxeterSystem n
  rw [Module.Finite.iff_fg,
    degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP cs.reducedWord
      cs.isReduced_reducedWord cs.wordProd_reducedWord d]
  exact Submodule.fg_span (finite_setOf_normalForm_degree_le P cs.reducedWord d)

/-- For filtered parameters, the degree filtration vanishes in sufficiently negative degree.
The bound is uniform over all elements of the algebra. -/
theorem exists_forall_lt_degreeFiltration_eq_bot_of_isFiltered (hP : P.IsFiltered) :
    ∃ N : ℤ, ∀ d < N, degreeFiltration P n d = ⊥ := by
  obtain ⟨N, hN⟩ := exists_forall_le_normalForm_degree (A := A) (n := n)
  refine ⟨N, fun d hd => ?_⟩
  let cs := permCoxeterSystem n
  rw [degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP cs.reducedWord
    cs.isReduced_reducedWord cs.wordProd_reducedWord d, Submodule.span_eq_bot]
  rintro _ ⟨w, a, i, hwi, rfl⟩
  have hle := hN w a i
  omega

/-- The degree filtration for filtered parameters is separated. -/
@[simp]
theorem iInf_degreeFiltration_of_isFiltered (hP : P.IsFiltered) :
    ⨅ d, degreeFiltration P n d = ⊥ := by
  obtain ⟨N, hN⟩ := exists_forall_lt_degreeFiltration_eq_bot_of_isFiltered P hP (n := n)
  exact le_antisymm ((iInf_le _ (N - 1)).trans (by rw [hN _ (by omega)])) bot_le

end TauCeti.KLR.QuiverHeckeAlgebra
