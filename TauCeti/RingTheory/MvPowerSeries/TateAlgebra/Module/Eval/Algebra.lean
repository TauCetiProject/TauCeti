/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Eval.Basic

import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius.Basic

/-!
# Comparing algebra-valued and module-valued evaluation

Evaluation of a restricted series at the image of a scalar-field point agrees with
module-valued evaluation of its coefficient family. The p-adic integer-grid identity theorem
therefore recovers a restricted series from these algebra-valued evaluations.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

variable {K R : Type*} [NormedField K] [NormedCommRing R] [NormedAlgebra K R]
  [IsUltrametricDist R] [CompleteSpace R] {k : ℕ} {r : Fin k → ℝ}

/-- Evaluation at a point over the scalar field is module-valued evaluation of the coefficient
family. -/
theorem restrictedEval₂_algebraMap_arg_eq_familyEval
    (f : MvPowerSeries.IsRestricted.subring (R := R) r) (z : Fin k → K)
    (hz : ∀ i, ‖algebraMap K R (z i)‖ ≤ r i) :
    MvPowerSeries.restrictedEval₂ (RingHom.id R) (fun i ↦ algebraMap K R (z i))
      (fun _ ↦ le_rfl) hz f =
      familyEval z (fun d ↦ MvPowerSeries.coeff d (f : MvPowerSeries (Fin k) R)) := by
  rw [familyEval_def, ← (MvPowerSeries.hasSum_restrictedEval₂ _ _ _ hz f).tsum_eq]
  congr 1
  funext d
  rw [TauCeti.Huber.weightedEvalTerm_def, RingHom.id_apply, Algebra.smul_def, mul_comm]
  simp [Finsupp.prod_fintype d (z · ^ ·) (fun _ ↦ pow_zero _)]

/-- A restricted series whose radii are at least one is determined by its evaluations on
the embedded p-adic integer grid, provided bounded linear maps into fields separate its
coefficients. The coordinate bounds allow coefficient algebras without a normalized unit. -/
theorem eq_zero_of_restrictedEval₂_padicInt_eq_zero {p : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] K] [NormedSpace ℚ_[p] R] [IsScalarTower ℚ_[p] K R]
    {ι : Type*} {L : ι → Type*} [∀ j, NormedField (L j)] [∀ j, NormedAlgebra ℚ_[p] (L j)]
    (φ : ∀ j, R →L[ℚ_[p]] L j) (hφ : ∀ a, (∀ j, φ j a = 0) → a = 0)
    (f : IsRestricted.subring (R := R) r) (hr : ∀ i, 1 ≤ r i)
    (hbound : ∀ (x : Fin k → ℤ_[p]) i,
      ‖algebraMap K R (algebraMap ℚ_[p] K (x i : ℚ_[p]))‖ ≤ r i)
    (h : ∀ x : Fin k → ℤ_[p],
      restrictedEval₂ (RingHom.id R)
        (fun i ↦ algebraMap K R (algebraMap ℚ_[p] K (x i : ℚ_[p])))
        (fun _ ↦ le_rfl) (hbound x) f = 0) : f = 0 := by
  apply Subtype.ext
  ext d
  have hf := (isRestrictedFamily_coeff_iff _).mpr
    (isRestricted_of_le (IsRestricted.mem_subring.mp f.property) (fun _ ↦ zero_le_one) hr)
  suffices hzero : (fun d ↦ coeff d (f : MvPowerSeries (Fin k) R)) = 0 by
    simpa using congrFun hzero d
  refine hf.eq_zero_of_familyEval_padicInt_eq_zero (K := K) φ hφ fun x ↦ ?_
  rw [← restrictedEval₂_algebraMap_arg_eq_familyEval f _ (hbound x)]
  exact h x

end TauCeti.MvPowerSeries
