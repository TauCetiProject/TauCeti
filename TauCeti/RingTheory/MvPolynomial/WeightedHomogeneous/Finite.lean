/-
Copyright (c) 2022 María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir, María Inés de Frutos-Fernández, jcguu95
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.Data.Finsupp.Weight.Finite

/-!
# Finite generation of positive-weight polynomial pieces

Generalizes Mathlib's weightedHomogeneousSubmodule_fg to possibly infinitely
many variables with a finite sublevel at the desired degree. The proof reuses
Mathlib's supported-monomial basis and module finite-generation equivalence.
-/

public section

namespace MvPolynomial

variable {σ R : Type*}

/-- Positive weights with a finite sublevel set at degree n give a finitely generated piece. -/
theorem weightedHomogeneousSubmodule_fg_of_finite_le [CommSemiring R] (w : σ → ℕ)
    (hw : ∀ x, w x ≠ 0) (n : ℕ) (hfin : {x | w x ≤ n}.Finite) :
    (weightedHomogeneousSubmodule R w n).FG := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported, ← Module.Finite.iff_fg]
  have := (Finsupp.finite_of_nat_weight_eq_of_finite_le w hw n hfin).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport R {d | Finsupp.weight w d = n})

end MvPolynomial
