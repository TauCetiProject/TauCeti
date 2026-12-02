/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Vieta.Basic

import TauCeti.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# Splitting `Polynomial.freeMonic` along Vieta coordinates

Applying `MvPolynomial.vietaAlgHom R m` coefficientwise to the universal monic polynomial
`Polynomial.freeMonic R m` factors it into the linear root product `∏ j, (X - C (X j))`.

## Main results

* `MvPolynomial.map_vietaAlgHom_freeMonic`: `MvPolynomial.vietaAlgHom` splits
  `Polynomial.freeMonic`.
-/

public section

namespace MvPolynomial

/-- Mapping `Polynomial.freeMonic R m` along `MvPolynomial.vietaAlgHom` factors it into linear
root factors `∏ j, (Polynomial.X - Polynomial.C (X j))`. -/
theorem map_vietaAlgHom_freeMonic (R : Type*) [CommRing R] (m : ℕ) :
    (Polynomial.freeMonic R m).map (vietaAlgHom R m).toRingHom =
      ∏ j : Fin m, (Polynomial.X - Polynomial.C (X j : MvPolynomial (Fin m) R)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let P : Polynomial (MvPolynomial (Fin m) R) :=
    ∏ j : Fin m, (Polynomial.X - Polynomial.C (X j))
  have hmon : P.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = m := by
    simp [P, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  have hv_eq : vietaAlgHom R m = aeval (fun k : Fin m ↦ P.coeff k) := by
    refine algHom_ext fun k : Fin m ↦ ?_
    rw [aeval_X, vietaAlgHom_X]
  rw [hv_eq]
  exact Polynomial.map_aeval_coeff_freeMonic hmon hdeg

end MvPolynomial
