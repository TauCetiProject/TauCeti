/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Monic
public import TauCeti.RingTheory.Derivation.Wronskian.Basic

/-!
# Wronskians of monic differential iterates

Replacing the iterates of a derivation by iterates of monic first-order perturbations does not
change their Wronskian determinant.
-/

public section
noncomputable section

open scoped BigOperators

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- Monic differential iterates have the same Wronskian determinant as plain iterates. -/
theorem monicDifferentialIter_det (δ : Derivation R A A) (a : ℕ → A)
    (s : ℕ) (x : Fin s → A) :
    Matrix.det (Matrix.of fun i j : Fin s => monicDifferentialIter δ a i.val (x j)) =
      δ.wronskian x := by
  simpa only [monicDifferentialCoeff_diag, Finset.prod_const_one, one_mul] using
    det_eq_prod_mul_wronskian_of_triangular_expansion δ x
      (monicDifferentialIter δ a) (monicDifferentialCoeff δ a)
      (fun _ _ h ↦ monicDifferentialCoeff_of_lt δ a h)
      (monicDifferentialIter_eq_sum δ a)

end Derivation
