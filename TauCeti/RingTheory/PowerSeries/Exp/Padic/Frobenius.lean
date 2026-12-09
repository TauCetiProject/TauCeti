/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Exp.Padic.Integrality
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.PowerSeries.Cubic.Basic
import TauCeti.RingTheory.PowerSeries.GaussNorm.Substitution
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# From a low-degree congruence to a congruence in a formal parameter

For an integral coordinate of order `d` with leading coefficient of norm one, a bound on the
Taylor coefficients of a polynomial in that coordinate through `d` times the polynomial's degree
bounds the coefficients of the polynomial itself. On the normalized cubic, if
`exp(q g(z) - g(πz))` has the assumed polynomial formula and `g` satisfies the stated coefficient
bounds, this gives divisibility in the formal parameter `y` for both `exp(q g(z) - g(πz)) - 1`
and `q g(z) - g(πz)`. The intended application is `g = -log θ`, when the exponential is
`θ(πz) / θ(z)^q`.

The theta application follows `New.CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`
and `New.CMLattice.exists_negLogTheta_frobenius_congruence` in
`grh/src/New/Derivatives/FormalGroup/FrobeniusCongruence.lean` of
<https://github.com/lsernau/grh-lean> at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

namespace PowerSeries

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]

/-- Suppose `exp(G) = P(x(y))`, where `x` is an integral series of positive order `d` with leading
coefficient of norm one, and `y` has constant term zero and linear coefficient of norm one.
Assume `G` has constant term zero and `‖π‖` is at most the p-adic exponential radius.
If `d * P.natDegree < L` and, in degrees below `L`, the coefficients of `y` are integral
and those of `G` are divisible by `π`, then `exp(G) - 1` and `G` are `π` times integral
series in `y`. -/
theorem exists_subst_exp_eq_one_add_smul_subst_of_eq_aeval_subst
    {π : K} (hπ : ‖π‖ ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {G x y : K⟦X⟧} {P : Polynomial K} {d L : ℕ}
    (hd : 0 < d) (hxo : (d : ℕ∞) ≤ x.order) (hxd : ‖coeff d x‖ = 1)
    (hx : ∀ i, ‖coeff i x‖ ≤ 1) (hy0 : constantCoeff y = 0) (hy1 : ‖coeff 1 y‖ = 1)
    (hy : ∀ i < L, ‖coeff i y‖ ≤ 1) (hL : d * P.natDegree < L)
    (hG0 : constantCoeff G = 0) (hG : ∀ i < L, ‖coeff i G‖ ≤ ‖π‖)
    (h : (exp K).subst G = (Polynomial.aeval x P).subst y) :
    ∃ H H' : K⟦X⟧, (∀ i, ‖coeff i H‖ ≤ 1) ∧ (∀ i, ‖coeff i H'‖ ≤ 1) ∧
      (exp K).subst G = 1 + π • H.subst y ∧ G = π • H'.subst y := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hys : HasSubst y := .of_constantCoeff_zero' hy0
  have hx0 : constantCoeff x = 0 :=
    one_le_order_iff_constCoeff_eq_zero.mp ((Nat.one_le_cast.mpr hd).trans hxo)
  have hxs : HasSubst x := .of_constantCoeff_zero' hx0
  have hyo : (1 : ℕ∞) ≤ y.order := one_le_order_iff_constCoeff_eq_zero.mpr hy0
  let F : K⟦X⟧ := subst x (↑(P - 1) : K⟦X⟧)
  have hdiff : F.subst y = (exp K).subst G - 1 := by
    simp [F, subst_coe hxs, subst_sub hys, ← h]
  have he (i : ℕ) (hi : i < L) : ‖coeff i F‖ ≤ ‖π‖ := by
    apply norm_coeff_le_of_norm_coeff_subst_le (d := 1) Nat.one_pos hyo hy1
    · exact fun j hj ↦ hy j ((by simpa using hj : j ≤ i).trans_lt hi)
    · rw [hdiff]
      exact fun j hj ↦ norm_coeff_subst_exp_sub_one_le hG0 hπ hG j
        ((by simpa using hj : j ≤ i).trans_lt hi)
  have hP (i : ℕ) : ‖coeff i ((P - 1 : Polynomial K) : K⟦X⟧)‖ ≤ ‖π‖ := by
    by_cases hi : i ≤ P.natDegree
    · exact norm_coeff_le_of_norm_coeff_subst_le hd hxo hxd (fun j _ ↦ hx j)
        fun j hj ↦ he j (hj.trans_lt ((Nat.mul_le_mul_left d hi).trans_lt hL))
    · have hdeg : (P - 1).natDegree < i :=
        lt_of_le_of_lt (by simpa using Polynomial.natDegree_sub_le P 1) (lt_of_not_ge hi)
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, norm_zero]
      exact norm_nonneg π
  have hF (i : ℕ) : ‖coeff i F‖ ≤ ‖π‖ :=
    norm_coeff_subst_le_of_le hx0 (fun j _ ↦ hx j) (by simpa using hP)
  rcases eq_or_ne π 0 with rfl | hπ0
  · have hF0 : F = 0 := by ext i; simpa using hF i
    have hE : (exp K).subst G = 1 := sub_eq_zero.mp (by simpa [hF0] using hdiff.symm)
    have hzero : (exp K).subst (0 : K⟦X⟧) = 1 := by simp [subst_zero_eq_C_constantCoeff]
    have h0 := (subst_exp_inj hG0 (map_zero constantCoeff)).1 (hE.trans hzero.symm)
    exact ⟨0, 0, by simp, by simp, by simpa using hE, by simpa using h0⟩
  let H : K⟦X⟧ := π⁻¹ • F
  have hH (i : ℕ) : ‖coeff i H‖ ≤ 1 := by
    dsimp only [H]
    rw [coeff_smul, smul_eq_mul, norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_left (hF i) (inv_nonneg.mpr (norm_nonneg π))).trans_eq
      (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hπ0))
  have hE : (exp K).subst G = 1 + π • H.subst y := by
    rw [← subst_smul hys]
    dsimp only [H]
    rw [smul_inv_smul₀ hπ0, hdiff, add_sub_cancel]
  obtain ⟨H', hH', heq⟩ := exists_eq_subst_of_subst_exp_smul_eq hπ0 hπ hy0
    (G := π⁻¹ • G) (by simp [hG0]) hH (by rwa [smul_inv_smul₀ hπ0])
  exact ⟨H, H', hH, hH', hE, (smul_inv_smul₀ hπ0 G).symm.trans
    (congrArg (fun a : K⟦X⟧ ↦ π • a) heq)⟩

/-- On the normalized cubic `y² + axy = x³ + x`, suppose `g` has zero constant and
linear terms and satisfies the stated coefficient bounds. Given the polynomial formula
for `exp(q g(z) - g(πz))`, its difference from `1` and its formal logarithm are both
`π` times integral series in `y`. The intended application is `g = -log θ`, when the
exponential is `θ(πz) / θ(z)^q`. -/
theorem exists_subst_exp_frobenius_congruence_of_cubic
    {π a : K} (hπ : ‖π‖ ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {q : ℕ} (hq : ‖(q : K)‖ ≤ ‖π‖ ^ 2)
    {g x y : K⟦X⟧} (hg0 : constantCoeff g = 0) (hg1 : coeff 1 g = 0)
    (hg : ∀ i, 2 ≤ i → i < q → ‖π‖ * ‖coeff i g‖ ≤ 1)
    (ha : ‖a‖ ≤ 1) (hx0 : constantCoeff x = 0) (hy0 : constantCoeff y = 0)
    (hy1 : ‖coeff 1 y‖ = 1) (hy : ∀ i < q, ‖coeff i y‖ ≤ 1)
    (hc : y ^ 2 + C a * x * y = x ^ 3 + x)
    {P : Polynomial K} (hP : 2 * P.natDegree < q)
    (h : (exp K).subst (q • g - rescale π g) = Polynomial.aeval x P) :
    ∃ H H' : K⟦X⟧, (∀ i, ‖coeff i H‖ ≤ 1) ∧ (∀ i, ‖coeff i H'‖ ≤ 1) ∧
      (exp K).subst (q • g - rescale π g) = 1 + π • H.subst y ∧
      q • g - rescale π g = π • H'.subst y := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  let a₀ : Subring.unitClosedBall K := ⟨a, Subring.mem_unitClosedBall.mpr ha⟩
  obtain ⟨f, hf0, hf, he⟩ := (Subring.unitClosedBall K).subtype.exists_map_subst_eq_of_cubic_series
    a₀ hx0 hy0 hc
  let x₀ := f.map (Subring.unitClosedBall K).subtype
  have hf1 : coeff 1 f = 0 := TauCeti.coeff_one_eq_zero_of_cubic_series hf0 (by simp) hf
  have hf2 : coeff 2 f = 1 := by
    simpa using TauCeti.coeff_two_eq_of_cubic_series hf0 (by simp) hf
  have hxo : (2 : ℕ∞) ≤ x₀.order := by
    refine nat_le_order x₀ 2 (fun i hi ↦ ?_)
    interval_cases i
    · simp [x₀, coeff_map, coeff_zero_eq_constantCoeff_apply, hf0]
    · simp [x₀, coeff_map, hf1]
  have hx2 : ‖coeff 2 x₀‖ = 1 := by simp [x₀, coeff_map, hf2]
  have hx (i : ℕ) : ‖coeff i x₀‖ ≤ 1 := by
    dsimp only [x₀]
    rw [coeff_map]
    exact Subring.mem_unitClosedBall.mp (coeff i f).property
  have hp : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).one_lt.le
  have hπ1 : ‖π‖ ≤ 1 := hπ.trans (Real.rpow_le_one_of_one_le_of_nonpos hp
    (neg_nonpos.mpr (inv_nonneg.mpr (sub_nonneg.mpr hp))))
  have hys : HasSubst y := .of_constantCoeff_zero' hy0
  refine exists_subst_exp_eq_one_add_smul_subst_of_eq_aeval_subst hπ (by decide : 0 < 2)
    hxo hx2 hx hy0 hy1 hy hP (by simp [constantCoeff_rescale, hg0]) ?_ ?_
  · intro i hi
    rcases i with _ | _ | i
    · simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_rescale, hg0]
    · simp [coeff_rescale, hg1]
    have hcoeff : coeff (i + 2) (q • g - rescale π g) =
        ((q : K) - π ^ (i + 2)) * coeff (i + 2) g := by
      simp [coeff_rescale, nsmul_eq_mul, sub_mul]
    have hpow : ‖π‖ ^ (i + 2) ≤ ‖π‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg _) hπ1 (by omega)
    have hdiff : ‖(q : K) - π ^ (i + 2)‖ ≤ ‖π‖ ^ 2 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq (by simpa using hpow))
    rw [hcoeff, norm_mul]
    calc
      _ ≤ ‖π‖ ^ 2 * ‖coeff (i + 2) g‖ := mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      _ = ‖π‖ * (‖π‖ * ‖coeff (i + 2) g‖) := by ring
      _ ≤ ‖π‖ := mul_le_of_le_one_right (norm_nonneg _) (hg _ (by omega) hi)
  · calc
      _ = Polynomial.aeval x P := h
      _ = Polynomial.aeval ((substAlgHom hys) x₀) P := by
        rw [coe_substAlgHom hys, he]
      _ = (Polynomial.aeval x₀ P).subst y := by
        rw [Polynomial.aeval_algHom_apply (substAlgHom hys : K⟦X⟧ →ₐ[K] K⟦X⟧),
          coe_substAlgHom hys]

end PowerSeries
