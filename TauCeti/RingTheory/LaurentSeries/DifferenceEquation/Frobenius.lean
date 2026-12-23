/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoefficientFrobenius
import TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Difference equations for coefficient Frobenius on Laurent series

Over an algebraically closed field `k` of characteristic `p`, every nonzero scalar twisted
polynomial in positive coefficient Frobenius is surjective on `k((X))`. This is the case `O = k⟦X⟧`
and `π = X` of the result of `TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation` for a
complete discrete valuation ring with a lift of a power of Frobenius.

## References

* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004),
  Proposition 3.17, for the use of reduction to a polynomial over the residue field.
-/

public section

open scoped PowerSeries LaurentSeries
open Finset Function IsLocalRing

namespace TauCeti.LaurentSeries

variable {p : ℕ} {k : Type*} [Field k] [Fact p.Prime] [CharP k p] [IsAlgClosed k]

/-- A nonzero scalar twisted polynomial in positive coefficient Frobenius is surjective on
Laurent series over an algebraically closed field. Each index in `s` denotes an iterate
of the same coefficient automorphism. -/
theorem surjective_sum_mul_coefficientFrobenius {f : ℕ} (hf : 0 < f) {s : Finset ℕ}
    (a : ℕ → k⸨X⸩) (ha : ∃ i ∈ s, a i ≠ 0) :
    Surjective (fun x : k⸨X⸩ => ∑ i ∈ s, a i * (coefficientFrobenius p f)^[i] x) := by
  let e : k ≃+* ResidueField k⟦X⟧ := PowerSeries.residueFieldOfPowerSeries.symm
  have : CharP (ResidueField k⟦X⟧) p :=
    charP_of_injective_ringHom (f := (e : k →+* ResidueField k⟦X⟧)) e.injective p
  have : IsAlgClosed (ResidueField k⟦X⟧) := .of_ringEquiv k _ e
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [maximalIdeal_eq_bot]
    infer_instance
  have hσ (x : k⟦X⟧) :
      (coefficientFrobenius (k := k) p f : k⸨X⸩ →+* k⸨X⸩) (algebraMap k⟦X⟧ k⸨X⸩ x) =
        algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.map (iterateFrobenius k p f) x) := by
    simpa only [LaurentSeries.coe_algebraMap, RingHom.coe_coe] using coefficientFrobenius_coe p f x
  have hφ (x : k⟦X⟧) : residue k⟦X⟧ (PowerSeries.map (iterateFrobenius k p f) x) =
      residue k⟦X⟧ x ^ p ^ f := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      ← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker, map_sub, map_pow,
      PowerSeries.constantCoeff_map, iterateFrobenius_def, sub_self]
  exact IsDiscreteValuationRing.surjective_sum_mul_iterate hσ hf.ne' hφ
    PowerSeries.irreducible_X (PowerSeries.map_X _) s a ha

end TauCeti.LaurentSeries
