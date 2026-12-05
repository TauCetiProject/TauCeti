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

`TauCeti.BigWitt.powerSeriesEquiv` identifies finite big Witt vectors with constant-one
units in the jet algebra of `PowerSeries.jet`. The finite product of the reciprocal Euler
factors is bijective by triangular recovery of coefficients.
-/

public section

open scoped PowerSeries Polynomial
open Finset PowerSeries

namespace TauCeti.BigWitt

/-- The truncation set of positive indices at most `N`. -/
def TruncationSet.Ioc (N : ℕ) : TruncationSet where
  carrier := Set.Ioc 0 N
  positive _ h := h.1
  divisor_closed hn hd h := ⟨hd, (Nat.le_of_dvd hn.1 h).trans hn.2⟩

/-- The constant coefficient on the quotient by `X ^ (N + 1)`. -/
noncomputable def jetConstantCoeff (R : Type*) [CommRing R] (N : ℕ) :
    AdjoinRoot (Polynomial.X ^ (N + 1) : R[X]) →+* R :=
  AdjoinRoot.lift (RingHom.id R) 0 (by simp)

variable {R : Type*} [CommRing R]

private noncomputable def eulerProduct (N : ℕ) (a : ℕ → R) : R⟦X⟧ :=
  ∏ d ∈ Ioc 0 N, (1 - C (a d) * X ^ d)

/-- Taking the constant coefficient after `PowerSeries.jet` recovers the original constant. -/
@[simp] theorem jetConstantCoeff_jet (N : ℕ) (f : R⟦X⟧) :
    jetConstantCoeff R N (jet R (N + 1) f) = constantCoeff f := by
  rw [jet_apply, jetConstantCoeff, AdjoinRoot.lift_mk, Polynomial.eval₂_at_zero,
    coeff_trunc, ite_eq_left (Nat.zero_lt_succ N), coeff_zero_eq_constantCoeff]
  rfl

private theorem constantCoeff_eulerProduct (N : ℕ) (a : ℕ → R) :
    constantCoeff (eulerProduct N a) = 1 := by
  rw [eulerProduct, map_prod]
  exact prod_eq_one fun d hd ↦ by simp [(mem_Ioc.mp hd).1.ne']

private theorem coeff_eulerProduct (N n : ℕ) (hn : 0 < n) (hN : n ≤ N) (a : ℕ → R) :
    coeff n (eulerProduct N a) = coeff n (eulerProduct (n - 1) a) - a n := by
  have hc : coeff n (eulerProduct N a) = coeff n (eulerProduct n a) := by
    apply coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    · exact Ioc_subset_Ioc_right hN
    · intro d hd
      have h := mem_sdiff.mp hd
      have hd' : n + 1 ≤ d := by
        have := (mem_Ioc.mp h.1).1
        simp only [mem_Ioc, this, true_and, not_le] at h
        omega
      simpa using (pow_dvd_pow (X : R⟦X⟧) hd').mul_left (C (a d))
  rw [hc]
  have hs : Ioc 0 n = insert n (Ioc 0 (n - 1)) := by ext d; simp [mem_Ioc]; omega
  rw [eulerProduct, hs, prod_insert (by simp [mem_Ioc, hn]), sub_mul, one_mul,
    map_sub, mul_comm (C _ * _), ← mul_assoc, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff, map_mul, constantCoeff_C]
  exact congrArg (fun c : R ↦ coeff n (eulerProduct (n - 1) a) - c * a n)
    (constantCoeff_eulerProduct _ _) |>.trans (by rw [one_mul])

private theorem eulerProduct_congr (N : ℕ) {a b : ℕ → R}
    (h : ∀ d ∈ Ioc 0 N, a d = b d) : eulerProduct N a = eulerProduct N b :=
  prod_congr rfl fun d hd ↦ by rw [h d hd]

private theorem exists_eulerProduct (N : ℕ) (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    ∃ a : ℕ → R, jet R (N + 1) (eulerProduct N a) = jet R (N + 1) f := by
  classical
  induction N with
  | zero =>
    exact ⟨0, jet_eq_jet_iff.mpr fun n hn ↦ by
      obtain rfl : n = 0 := by omega
      simp only [coeff_zero_eq_constantCoeff, constantCoeff_eulerProduct, hf]⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    let b := Function.update a (N + 1) (coeff (N + 1) (eulerProduct N a) - coeff (N + 1) f)
    have hb (m : ℕ) (hm : m ≤ N) : eulerProduct m b = eulerProduct m a :=
      eulerProduct_congr _ fun d hd ↦ Function.update_of_ne (by have := (mem_Ioc.mp hd).2; omega) ..
    refine ⟨b, jet_eq_jet_iff.mpr fun n hn ↦ ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn₀
    · simp only [coeff_zero_eq_constantCoeff, constantCoeff_eulerProduct, hf]
    by_cases h : n ≤ N
    · have hbn : b n = a n := Function.update_of_ne (by omega) ..
      rw [coeff_eulerProduct _ n hn₀ (by omega), hb _ (by omega), hbn,
        ← coeff_eulerProduct N n hn₀ h]
      exact jet_eq_jet_iff.mp ha n (by omega)
    · obtain rfl : n = N + 1 := by omega
      rw [coeff_eulerProduct _ _ (by omega) le_rfl, Nat.add_sub_cancel, hb N le_rfl]
      simp [b]

private theorem eulerProduct_injective (N : ℕ) :
    Function.Injective (fun x : BigWittVector (TruncationSet.Ioc N) R ↦
      jet R (N + 1) (eulerProduct N x.coeff)) := by
  intro x y h
  apply BigWittVector.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ∈ TruncationSet.Ioc N
    · have h₀ : 0 < n := hn.1
      have hN : n ≤ N := hn.2
      have hc := jet_eq_jet_iff.mp h n (Nat.lt_succ_of_le hN)
      rw [coeff_eulerProduct _ n h₀ hN, coeff_eulerProduct _ n h₀ hN,
        eulerProduct_congr (n - 1) fun d hd ↦ ih d (by have := (mem_Ioc.mp hd).2; omega)] at hc
      exact sub_right_inj.mp hc
    · rw [x.coeff_eq_zero_of_notMem _ hn, y.coeff_eq_zero_of_notMem _ hn]

private noncomputable def eulerUnit (N : ℕ) (x : BigWittVector (TruncationSet.Ioc N) R) :
    (Units.map (jetConstantCoeff R N : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X]) →* R)).ker := by
  let h : IsUnit (jet R (N + 1) (eulerProduct N x.coeff)) :=
    (isUnit_iff_constantCoeff.mpr ((constantCoeff_eulerProduct N x.coeff).symm ▸
      isUnit_one)).map (jet R (N + 1))
  refine ⟨h.unit, Units.ext ?_⟩
  have hconstant : jetConstantCoeff R N (↑h.unit) = 1 := by
    rw [h.unit_spec, jetConstantCoeff_jet, constantCoeff_eulerProduct]
  exact hconstant

private theorem coe_eulerUnit (N : ℕ) (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑(eulerUnit N x).val : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
      jet R (N + 1) (eulerProduct N x.coeff) := by
  unfold eulerUnit
  exact IsUnit.unit_spec _

/-- The bijection from finite big Witt vectors to constant-one units in the jet algebra
sends the coordinates `a_d` to the product of `(1 - a_d X^d)⁻¹` for `1 ≤ d ≤ N`
(Hesselholt, Proposition 1.14). -/
noncomputable def powerSeriesEquiv (R : Type*) [CommRing R] (N : ℕ) :
    BigWittVector (TruncationSet.Ioc N) R ≃
      (Units.map (jetConstantCoeff R N : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X]) →* R)).ker :=
  Equiv.ofBijective (fun x ↦ (eulerUnit N x)⁻¹) ⟨fun x y h ↦
    eulerProduct_injective N (by
      simpa only [coe_eulerUnit] using congrArg (fun z ↦ z.val.val) (inv_injective h)),
    fun u ↦ by
      obtain ⟨f, hf⟩ := jet_surjective (R := R) (N := N + 1) (u⁻¹).val.val
      have hc : constantCoeff f = 1 := by
        have h : jetConstantCoeff R N (u⁻¹).val.val = 1 :=
          congrArg Units.val (u⁻¹).property
        rwa [← hf, jetConstantCoeff_jet] at h
      obtain ⟨a, ha⟩ := exists_eulerProduct N f hc
      refine ⟨BigWittVector.mk' a, ?_⟩
      apply inv_injective
      simp only [inv_inv]
      apply Subtype.ext (Units.ext _)
      rw [coe_eulerUnit, eulerProduct_congr N (fun d hd ↦
        BigWittVector.coeff_mk'_of_mem _ (mem_Ioc.mp hd)), ha, hf]⟩

/-- The reciprocal of the image under `powerSeriesEquiv` is the product of the Euler
denominators in the truncated polynomial algebra. -/
@[simp] theorem powerSeriesEquiv_apply_inv (N : ℕ)
    (x : BigWittVector (TruncationSet.Ioc N) R) :
    (↑((powerSeriesEquiv R N x).val⁻¹) : AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
      ∏ d ∈ Ioc 0 N, (1 - jet R (N + 1) (C (x.coeff d) * X ^ d)) := by
  have hinv : (powerSeriesEquiv R N x).val⁻¹ = (eulerUnit N x).val :=
    congrArg Subtype.val (inv_inv (eulerUnit N x))
  rw [hinv, coe_eulerUnit, eulerProduct, map_prod]
  simp only [map_sub, map_one]

end TauCeti.BigWitt
