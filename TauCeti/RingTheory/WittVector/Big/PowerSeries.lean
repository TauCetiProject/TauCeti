/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Basic
public import TauCeti.RingTheory.PowerSeries.Jet

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.CoeffProd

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

/-- The product of the Euler denominators `1 - C (a d) * X ^ d` for `1 ≤ d ≤ N`. -/
noncomputable def eulerProduct (N : ℕ) (a : ℕ → R) : R⟦X⟧ :=
  ∏ d ∈ Ioc 0 N, (1 - C (a d) * X ^ d)

/-- Each Euler denominator at a positive index has constant coefficient one. -/
@[simp] theorem constantCoeff_eulerProduct (N : ℕ) (a : ℕ → R) :
    constantCoeff (eulerProduct N a) = 1 := by
  rw [eulerProduct, map_prod]
  exact prod_eq_one fun d hd ↦ by simp [(mem_Ioc.mp hd).1.ne']

/-- At a positive index `n ≤ N`, the coefficient of `eulerProduct N a` is the contribution
from indices strictly below `n` minus the coordinate `a n`. -/
theorem coeff_eulerProduct (N n : ℕ) (hn : 0 < n) (hN : n ≤ N) (a : ℕ → R) :
    coeff n (eulerProduct N a) = coeff n (eulerProduct (n - 1) a) - a n := by
  have hc : coeff n (eulerProduct N a) = coeff n (eulerProduct n a) := by
    apply coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    · exact Ioc_subset_Ioc_right hN
    · intro d hd
      have hd' : n + 1 ≤ d := by grind
      simpa using (pow_dvd_pow (X : R⟦X⟧) hd').mul_left (C (a d))
  rw [hc]
  have hs : Ioc 0 n = insert n (Ioc 0 (n - 1)) := (insert_Ioc_sub_one_right_eq_Ioc hn).symm
  have hprod : eulerProduct n a =
      (1 - C (a n) * X ^ n) * eulerProduct (n - 1) a := by
    simp only [eulerProduct]
    rw [hs, prod_insert (by simp [mem_Ioc, hn])]
  rw [hprod, sub_mul, map_sub]
  have hterm : C (a n) * X ^ n * eulerProduct (n - 1) a =
      (C (a n) * eulerProduct (n - 1) a) * X ^ n := by ac_rfl
  simp [hterm, coeff_mul_X_pow', coeff_zero_eq_constantCoeff]

/-- The Euler denominator product depends only on the coordinates in `Finset.Ioc 0 N`. -/
theorem eulerProduct_congr (N : ℕ) {a b : ℕ → R}
    (h : ∀ d ∈ Ioc 0 N, a d = b d) : eulerProduct N a = eulerProduct N b :=
  prod_congr rfl fun d hd ↦ by rw [h d hd]

/-- Every series with constant coefficient one agrees with an Euler denominator product
through degree `N`. -/
theorem exists_eulerProduct (N : ℕ) (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    ∃ a : ℕ → R, jet R (N + 1) (eulerProduct N a) = jet R (N + 1) f := by
  classical
  induction N with
  | zero =>
    exact ⟨0, jet_eq_jet_iff.mpr fun n hn ↦ by
      obtain rfl : n = 0 := by lia
      simp only [coeff_zero_eq_constantCoeff, constantCoeff_eulerProduct, hf]⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    let b := Function.update a (N + 1) (coeff (N + 1) (eulerProduct N a) - coeff (N + 1) f)
    have hb (m : ℕ) (hm : m ≤ N) : eulerProduct m b = eulerProduct m a :=
      eulerProduct_congr _ fun d hd ↦ Function.update_of_ne (by have := (mem_Ioc.mp hd).2; lia) ..
    refine ⟨b, jet_eq_jet_iff.mpr fun n hn ↦ ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn₀
    · simp only [coeff_zero_eq_constantCoeff, constantCoeff_eulerProduct, hf]
    by_cases h : n ≤ N
    · have hbn : b n = a n := Function.update_of_ne (by lia) ..
      rw [coeff_eulerProduct _ n hn₀ (by lia), hb _ (by lia), hbn,
        ← coeff_eulerProduct N n hn₀ h]
      exact jet_eq_jet_iff.mp ha n (by lia)
    · obtain rfl : n = N + 1 := by lia
      rw [coeff_eulerProduct _ _ (by lia) le_rfl, Nat.add_sub_cancel, hb N le_rfl]
      simp [b]

-- The injectivity proof is used to construct the public equivalence below.
private theorem eulerProduct_injective (N : ℕ) :
    Function.Injective (fun x : BigWittVector (TruncationSet.Ioc N) R ↦
      jet R (N + 1) (eulerProduct N x.coeff)) := by
  intro x y h
  apply BigWittVector.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ∈ TruncationSet.Ioc N
    · obtain ⟨h₀, hN⟩ := TruncationSet.mem_Ioc_iff.mp hn
      have hc := jet_eq_jet_iff.mp h n (Nat.lt_succ_of_le hN)
      rw [coeff_eulerProduct _ n h₀ hN, coeff_eulerProduct _ n h₀ hN,
        eulerProduct_congr (n - 1) fun d hd ↦ ih d (by have := (mem_Ioc.mp hd).2; lia)] at hc
      exact sub_right_inj.mp hc
    · rw [x.coeff_eq_zero_of_notMem _ hn, y.coeff_eq_zero_of_notMem _ hn]

private noncomputable def eulerUnit (N : ℕ) (x : BigWittVector (TruncationSet.Ioc N) R) :
    jetOneUnits R N := by
  let h : IsUnit (jet R (N + 1) (eulerProduct N x.coeff)) :=
    (isUnit_iff_constantCoeff.mpr ((constantCoeff_eulerProduct N x.coeff).symm ▸
      isUnit_one)).map (jet R (N + 1))
  refine ⟨h.unit, (mem_jetOneUnits_iff N _).mpr ?_⟩
  rw [h.unit_spec, jetConstantCoeff_jet, constantCoeff_eulerProduct]

private theorem coe_eulerUnit (N : ℕ) (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑(eulerUnit N x).val : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
      jet R (N + 1) (eulerProduct N x.coeff) :=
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
        rw [← jetConstantCoeff_jet N, hf, jetOneUnits_constantCoeff]
      obtain ⟨a, ha⟩ := exists_eulerProduct N f hc
      refine ⟨BigWittVector.mk' a, ?_⟩
      apply inv_injective
      simp only [inv_inv]
      apply Subtype.ext (Units.ext _)
      rw [coe_eulerUnit, eulerProduct_congr N (fun d hd ↦
        BigWittVector.coeff_mk'_of_mem _ (TruncationSet.mem_Ioc_iff.mpr (mem_Ioc.mp hd))), ha, hf]⟩

/-- The reciprocal of the image under `truncatedPowerSeriesEquiv` is the product of the
Euler denominators in the jet algebra. -/
@[simp] theorem truncatedPowerSeriesEquiv_apply_inv (N : ℕ)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑((truncatedPowerSeriesEquiv R N x).val⁻¹) : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
      ∏ d ∈ Ioc 0 N, (1 - jet R (N + 1) (C (x.coeff d)) * AdjoinRoot.root _ ^ d) := by
  have hinv : (truncatedPowerSeriesEquiv R N x).val⁻¹ = (eulerUnit N x).val :=
    congrArg Subtype.val (inv_inv (eulerUnit N x))
  rw [hinv, coe_eulerUnit, eulerProduct, map_prod]
  simp only [map_sub, map_one, map_mul, map_pow, jet_X]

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
