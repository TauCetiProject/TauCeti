/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Discrete.Trace
public import TauCeti.FieldTheory.Trace

/-!
# Valuation bounds for normalized traces

For a finite extension of discretely valued fields of characteristic zero with finite
extension of valuation subrings, the different exponent and the ramification rounding loss
bound the normalized trace, taking into account the actual extension degree. A scalar whose
valuation absorbs that loss makes the normalized trace nonexpanding.
The local-field discriminant bound `TauCeti.valuation_normalizedTrace_le_of_discriminantExponent`
is a specialization of the scalar-loss theorem.

## References

* O. Brinon and B. Conrad, *CMI Summer School Notes on p-adic Hodge Theory*, §13.1,
  Lemmas 13.1.6, 13.1.8, Proposition 13.1.9 and Lemma 13.1.10 (pp. 201–205).
* J.-P. Serre, *Local Fields*, Chapter III, §3, Proposition 7.
-/

open IsLocalRing

public section

namespace Valuation

variable {K Γ L Δ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Δ] [Algebra K L] (v : Valuation K Γ) (w : Valuation L Δ)
  [v.IsRankOneDiscrete] [v.HasExtension w]
  [Module.Finite v.valuationSubring w.valuationSubring] [CharZero K]

local notation "d" => multiplicity (maximalIdeal w.valuationSubring)
  (differentIdeal v.valuationSubring w.valuationSubring)
local notation "e" => w.ramificationIdx K

/-- The different and rounding bound for the trace, expressed as the sum of the normalized
trace and extension-degree valuations. -/
theorem normalizedRealAddVal_add_different_le_normalizedTrace_add (x : L) :
    haveI : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
    haveI : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
    w.normalizedRealAddVal x + d ≤
      w.normalizedRealAddVal (algebraMap K L (Module.finrank K L : K)) +
        w.normalizedRealAddVal (algebraMap K L (Algebra.normalizedTrace K L x)) +
          (e - 1 : ℕ) := by
  have : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
  have : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
  rw [← AddValuation.map_mul, ← map_mul,
    ← TauCeti.Algebra.trace_eq_finrank_mul_normalizedTrace]
  exact Valuation.normalizedRealAddVal_add_different_le_trace_add v w x

/-- For nonzero normalized trace, the different and rounding bound is an inequality between
discrete orders in `ℤ`. -/
theorem ord_add_different_le_normalizedTrace_add {x : L} :
    haveI : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
    haveI : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
    Algebra.normalizedTrace K L x ≠ 0 →
      Valuation.ord w.discreteNormalization x + (d : ℤ) ≤
        Valuation.ord w.discreteNormalization (algebraMap K L (Module.finrank K L : K)) +
          Valuation.ord w.discreteNormalization (algebraMap K L (Algebra.normalizedTrace K L x)) +
            (e - 1 : ℕ) := by
  have : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
  have : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
  intro ht
  have hx : x ≠ 0 := fun h ↦ ht (h ▸ map_zero _)
  have hv := normalizedRealAddVal_add_different_le_normalizedTrace_add v w x
  have hD : (Module.finrank K L : K) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hD' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hD
  have ht' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ht
  rw [w.normalizedRealAddVal_of_ne_zero hx, w.normalizedRealAddVal_of_ne_zero hD',
    w.normalizedRealAddVal_of_ne_zero ht'] at hv
  exact_mod_cast hv

/-- If the valuation of a scalar absorbs the loss in the normalized trace, multiplying by that
scalar makes the normalized trace nonexpanding. This uses the different and full rounding loss
for discrete valuation extensions of characteristic zero. -/
theorem mul_normalizedTrace_le_of_different_loss (c : K) :
    haveI : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
    haveI : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
    w.normalizedRealAddVal (algebraMap K L (Module.finrank K L : K)) + (e - 1 : ℕ) ≤
      (d : WithTop ℝ) + w.normalizedRealAddVal (algebraMap K L c) →
      ∀ x : L, w (algebraMap K L (c * Algebra.normalizedTrace K L x)) ≤ w x := by
  have : Module.Finite K L := v.moduleFinite_of_moduleFinite_valuationSubring w
  have : w.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.of_finite v w
  intro h x
  have hv := normalizedRealAddVal_add_different_le_normalizedTrace_add v w x
  rw [← w.normalizedRealAddVal_le_normalizedRealAddVal_iff, map_mul, AddValuation.map_mul]
  apply (WithTop.add_le_add_iff_right (z := (d : WithTop ℝ)) (by simp)).mp
  apply hv.trans
  have hh := add_le_add h (le_refl (w.normalizedRealAddVal
    (algebraMap K L (Algebra.normalizedTrace K L x))))
  simpa only [add_assoc, add_left_comm, add_comm] using hh

end Valuation
