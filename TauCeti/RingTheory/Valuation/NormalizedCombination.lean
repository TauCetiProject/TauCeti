/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Linear combinations over the fraction field of a valuation ring

Let `R` be a valuation ring with fraction field `K`, and let `R` act on a `K`-module `V` through
`K`. In a finite linear combination over `K` whose coefficients are not all zero, one nonzero
coefficient divides all the others in `R`. After division by it the coefficients are in `R`, and one
of them is `1`. So a linear relation over `K` gives a relation over `R` that is not trivial modulo
the maximal ideal.

## Main results

* `TauCeti.ValuationRing.exists_eq_one_and_sum_smul_eq_smul`: a linear combination over `K` with
  coefficients not all zero is a nonzero multiple of a combination over `R` with a coefficient `1`.
-/

public section

namespace TauCeti

namespace ValuationRing

/-- Let `R` be a valuation ring with fraction field `K` that acts on a `K`-module `V` through `K`.
A finite linear combination `∑ cᵢ vᵢ` over `K` with coefficients that are not all zero is
`cⱼ • ∑ wᵢ vᵢ` for a nonzero coefficient `cⱼ` and a family `w` in `R` with `wⱼ = 1`. -/
theorem exists_eq_one_and_sum_smul_eq_smul {R K V ι : Type*} [CommRing R] [IsDomain R]
    [_root_.ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommMonoid V]
    [Module K V] [Module R V] [IsScalarTower R K V] [Fintype ι] {c : ι → K} (hc : c ≠ 0)
    (v : ι → V) : ∃ (w : ι → R) (j : ι), c j ≠ 0 ∧ w j = 1 ∧
      ∑ i, c i • v i = c j • ∑ i, w i • v i := by
  obtain ⟨w, j, hj, hw, h⟩ := exists_eq_one_and_algebraMap_comp_eq_smul (R := R) hc
  refine ⟨w, j, hj, hw, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : algebraMap R K (w i) = (c j)⁻¹ * c i := congrFun h i
  rw [← algebraMap_smul K (w i), hi, smul_smul, mul_inv_cancel_left₀ hj]

end ValuationRing

end TauCeti
