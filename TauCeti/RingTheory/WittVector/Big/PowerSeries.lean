/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Basic
public import TauCeti.RingTheory.PowerSeries.Jet

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Finite big Witt power-series comparison

`TauCeti.BigWitt.truncatedPowerSeriesEquiv` is the coordinate bijection from finite big Witt
vectors to constant-one units in the algebra of `PowerSeries.jet`. It constructs only the
underlying bijection of the group isomorphism; compatibility with Witt addition is not proved.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, arXiv:1006.3125v3, Proposition 1.14, pp. 14–15.
-/

public section

open scoped PowerSeries Polynomial
open Finset PowerSeries

namespace TauCeti.BigWitt

variable {R : Type*} [CommRing R]

-- The injectivity proof is used to construct the public equivalence below.
private theorem eulerProduct_injective (N : ℕ) :
    Function.Injective (fun x : BigWittVector (TruncationSet.Ioc N) R ↦
      jet R (N + 1) (prodOneSubCMulXPow N x.coeff)) := by
  intro x y h
  apply BigWittVector.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ∈ TruncationSet.Ioc N
    · obtain ⟨h₀, hN⟩ := TruncationSet.mem_Ioc.mp hn
      have hc := jet_eq_jet_iff.mp h n (Nat.lt_succ_of_le hN)
      rw [coeff_prodOneSubCMulXPow _ n h₀ hN, coeff_prodOneSubCMulXPow _ n h₀ hN,
        prodOneSubCMulXPow_congr (n - 1) fun d hd ↦ ih d (by have := (mem_Ioc.mp hd).2; lia)] at hc
      exact sub_right_inj.mp hc
    · rw [x.coeff_eq_zero_of_notMem _ hn, y.coeff_eq_zero_of_notMem _ hn]

private noncomputable def eulerUnit (N : ℕ) (x : BigWittVector (TruncationSet.Ioc N) R) :
    jetOneUnits R N := by
  let h : IsUnit (jet R (N + 1) (prodOneSubCMulXPow N x.coeff)) :=
    (isUnit_iff_constantCoeff.mpr ((constantCoeff_prodOneSubCMulXPow N x.coeff).symm ▸
      isUnit_one)).map (jet R (N + 1))
  refine ⟨h.unit, (mem_jetOneUnits_iff N _).mpr ?_⟩
  rw [h.unit_spec, jetConstantCoeff_jet, constantCoeff_prodOneSubCMulXPow]

private theorem coe_eulerUnit (N : ℕ) (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑(eulerUnit N x).val : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
      jet R (N + 1) (prodOneSubCMulXPow N x.coeff) :=
  IsUnit.unit_spec _

/-- The coordinate bijection sending a finite big Witt vector to the jet of the product of
`(1 - a_d X^d)⁻¹` for `1 ≤ d ≤ N`. This is the underlying bijection of Hesselholt,
Proposition 1.14; compatibility with Witt addition is not proved here. -/
noncomputable def truncatedPowerSeriesEquiv (R : Type*) [CommRing R] (N : ℕ) :
    BigWittVector (TruncationSet.Ioc N) R ≃ jetOneUnits R N :=
  Equiv.ofBijective (fun x ↦ (eulerUnit N x)⁻¹) ⟨fun x y h ↦
    eulerProduct_injective N (by
      simpa only [coe_eulerUnit] using congrArg (fun z ↦ z.val.val) (inv_injective h)),
    fun u ↦ by
      obtain ⟨f, hf⟩ := jet_surjective (R := R) (N := N + 1) (u⁻¹).val.val
      have hc : constantCoeff f = 1 := by
        rw [← jetConstantCoeff_jet N, hf, jetConstantCoeff_val_jetOneUnits]
      obtain ⟨a, ha⟩ := exists_prodOneSubCMulXPow N f hc
      refine ⟨BigWittVector.mk' a, ?_⟩
      apply inv_injective
      simp only [inv_inv]
      apply Subtype.ext (Units.ext _)
      rw [coe_eulerUnit, prodOneSubCMulXPow_congr N (fun d hd ↦
        BigWittVector.coeff_mk'_of_mem _ (TruncationSet.mem_Ioc.mpr (mem_Ioc.mp hd))), ha, hf]⟩

-- Use this only for explicit rewrites so the public simp lemmas retain the equivalence.
private theorem truncatedPowerSeriesEquiv_eq_inv_eulerUnit (N : ℕ)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    truncatedPowerSeriesEquiv R N x = (eulerUnit N x)⁻¹ := by
  unfold truncatedPowerSeriesEquiv
  exact congrFun (Equiv.coe_ofBijective _ _) x

/-- The reciprocal of the image under `truncatedPowerSeriesEquiv` is the product of the
Euler denominators in the jet algebra. -/
@[simp] theorem truncatedPowerSeriesEquiv_apply_inv (N : ℕ)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑((truncatedPowerSeriesEquiv R N x).val⁻¹) : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
      ∏ d ∈ Ioc 0 N, (1 - jet R (N + 1) (C (x.coeff d)) * AdjoinRoot.root _ ^ d) := by
  have hinv : (truncatedPowerSeriesEquiv R N x).val⁻¹ = (eulerUnit N x).val := by
    rw [truncatedPowerSeriesEquiv_eq_inv_eulerUnit, Subgroup.coe_inv, inv_inv]
  rw [hinv, coe_eulerUnit, jet_prodOneSubCMulXPow]

/-- The image under `truncatedPowerSeriesEquiv` cancels the product of its Euler denominators. -/
@[simp] theorem truncatedPowerSeriesEquiv_apply_mul_prod (N : ℕ)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑(truncatedPowerSeriesEquiv R N x).val : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) *
      (∏ d ∈ Ioc 0 N, (1 - jet R (N + 1) (C (x.coeff d)) * AdjoinRoot.root _ ^ d)) = 1 := by
  rw [← truncatedPowerSeriesEquiv_apply_inv]
  exact Units.mul_inv _

-- Keep the product criterion out of simp: `Equiv.symm_apply_eq` gives a shorter normal form.
/-- The inverse of `truncatedPowerSeriesEquiv` recovers exactly the coordinates whose Euler
denominators multiply to the reciprocal of the given unit. -/
theorem truncatedPowerSeriesEquiv_symm_apply_eq_iff {N : ℕ} {u : jetOneUnits R N}
    {x : BigWittVector (TruncationSet.Ioc N) R} :
    (truncatedPowerSeriesEquiv R N).symm u = x ↔
      (↑(u.val⁻¹) : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
        ∏ d ∈ Ioc 0 N, (1 - jet R (N + 1) (C (x.coeff d)) * AdjoinRoot.root _ ^ d) := by
  rw [Equiv.symm_apply_eq, ← truncatedPowerSeriesEquiv_apply_inv]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Subtype.ext (inv_injective (Units.ext h))⟩

end TauCeti.BigWitt
