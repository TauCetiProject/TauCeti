/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Exp.Padic.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
import TauCeti.RingTheory.PowerSeries.GaussNorm.CoeffBound
import Mathlib.Analysis.Normed.Algebra.Ultra

/-!
# Divisibility of `exp(G) - 1`, integral logarithms and prime-to-`p` roots

Let `K` be a normed field extending `ℚ_[p]` isometrically, and write `exp(G)` for the substitution
`(PowerSeries.exp K).subst G` of a power series `G` without constant term. A number `c` divides a
coefficient `a` when `‖a‖ ≤ ‖c‖`, and a series is integral when its coefficients have norm at most
`1`. The condition `v_p(c) ≥ 1 / (p - 1)` reads `‖c‖ ≤ p ^ (-1 / (p - 1))`.

* **Divisibility of `exp(G) - 1`.** If `c` divides the coefficients of `G` below a degree `l`, so
  does it divide those of `exp(G) - 1`. The terms are `G ^ j / j!`, and
  `‖c‖ ^ j / ‖j!‖ ≤ ‖c‖` for `j ≥ 1` by Legendre's bound `v_p(j!) ≤ (j - 1) / (p - 1)`.
* **Integral logarithms.** If `c ≠ 0` and `exp(c G) = 1 + c H` with `H` integral, then `G` is
  integral: `c G = log(1 + c H)` has terms `± (c H) ^ j / j`, and `‖c‖ ^ j / ‖j‖ ≤ ‖c‖`.
* **Prime-to-`p` roots.** If `exp(G) ^ m` is integral for some `m` not divisible by `p`, then
  `exp(G)` is integral. This is `PowerSeries.norm_coeff_le_one_of_norm_coeff_pow_le_one` and,
  in `T`, `PowerSeries.exists_eq_subst_of_pow_eq_subst`
  (`TauCeti/RingTheory/PowerSeries/GaussNorm/CoeffBound.lean`), for `‖m‖ = 1`.

For the exponential, the last two hold also for the integral series `F.subst T` in a series `T`
without constant term (the ring `𝒪[[T]]`): if `exp(c G) = 1 + c H₀(T)`, then `G = G₀(T)` with
`G₀ = log(1 + c H₀) / c` integral, and if `exp(G) ^ m = F(T)`, then `exp(G) = f₀(T)` with
the formal binomial power `f₀ = F ^ (1 / m)` integral.

## Main results

* `PowerSeries.norm_coeff_subst_exp_sub_one_mul_prod_le`: the weighted coefficientwise bound for
  `exp(B) - 1`, `B` a multivariate series.
* `PowerSeries.norm_coeff_subst_exp_sub_one_le`: `c` divides `exp(G) - 1` below the degree `l`
  if it divides `G` there.
* `PowerSeries.norm_coeff_le_one_of_subst_exp_smul_eq`,
  `PowerSeries.exists_eq_subst_of_subst_exp_smul_eq`: `exp(c G) = 1 + c H` with `H` integral
  (in `T`) forces `G` integral (in `T`).
* `PowerSeries.exists_subst_exp_eq_subst_of_pow_eq_subst`: `exp(G)` is integral in `T` when
  `exp(G) ^ m` is, for `m` prime to `p`.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., GTM 58,
  Chapter IV, §1.
* The statements follow the formal proof in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
  `Lib/General/Algebra/SeriesBounds.lean` (`New.norm_coeff_expSubst_sub_one_le`,
  `New.IsSeriesGenerator.mem_of_expSubst_smul_eq`,
  `New.IsSeriesGenerator.expSubst_mem_of_pow_mem`).
-/

public section

namespace PowerSeries

open Nat

/-- For `0 ≤ r ≤ r_0 = p ^ (-1 / (p - 1))` and `n ≠ 0`, if `r_0 ^ (n - 1) ≤ ‖x‖` then
`‖1 / x‖ r ^ n ≤ r`. For `x = n!` and `x = n` the hypothesis is
`TauCeti.amiceRadius_zero_pow_sub_one_le_norm_factorial` and
`TauCeti.amiceRadius_zero_pow_sub_one_le_norm_natCast`. -/
private theorem norm_inv_mul_pow_le {p : ℕ} {K : Type*} [NormedField K] {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {n : ℕ} (hn : n ≠ 0) {x : K}
    (hx : TauCeti.amiceRadius p 0 ^ (n - 1) ≤ ‖x‖) : ‖x⁻¹‖ * r ^ n ≤ r :=
  TauCeti.norm_mul_pow_le_of_norm_mul_pow_sub_one_le hr0 (absurd · hn) <| by
    rw [norm_inv]
    exact inv_mul_le_one_of_le₀
      ((pow_le_pow_left₀ hr0 (hr.trans_eq (by simp [TauCeti.amiceRadius_def])) _).trans hx)
      (norm_nonneg x)

/-! ### Divisibility of `exp(G) - 1` and integral logarithms -/

section Padic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [Algebra ℚ K] {σ : Type*} {c : σ → ℝ}

/-- **Divisibility of `exp(B) - 1`, coefficientwise.** Let `B` have no constant term, and let
`r ≤ p ^ (-1 / (p - 1))` bound the weighted coefficients `‖coeff m B‖ * ∏ᵢ cᵢ ^ mᵢ` for `m ≤ n`.
Then `r` bounds the weighted coefficient of `exp(B) - 1` at `n`. -/
theorem norm_coeff_subst_exp_sub_one_mul_prod_le (hc : 0 ≤ c) {B : MvPowerSeries σ K}
    (hB : MvPowerSeries.constantCoeff B = 0) {r : ℝ} (hr : r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {n : σ →₀ ℕ} (hBn : ∀ m ≤ n, ‖MvPowerSeries.coeff m B‖ * m.prod (c · ^ ·) ≤ r) :
    ‖MvPowerSeries.coeff n ((exp K).subst B - 1)‖ * n.prod (c · ^ ·) ≤ r := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hsub : HasSubst B := .of_constantCoeff_zero hB
  have hr0 : 0 ≤ r := by simpa [hB] using hBn 0 (_root_.zero_le)
  rw [← subst_one (R := K) B, ← subst_sub hsub]
  refine norm_coeff_subst_mul_prod_le hc hsub hBn fun j ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using hr0
  · rw [coeff_exp_sub_one_of_ne_zero hj]
    exact norm_inv_mul_pow_le hr0 hr hj
      (TauCeti.amiceRadius_zero_pow_sub_one_le_norm_factorial hj)

/-- **Divisibility of `exp(G) - 1`.** If `G` has no constant term, `r ≤ p ^ (-1 / (p - 1))` and
`‖coeff k G‖ ≤ r` in the degrees `k < l`, then `‖coeff k (exp(G) - 1)‖ ≤ r` there. With `r = ‖c‖`:
if `c` divides the coefficients of `G` below `l`, it divides those of `exp(G) - 1`. -/
theorem norm_coeff_subst_exp_sub_one_le {G : K⟦X⟧} (hG : constantCoeff G = 0) {r : ℝ}
    (hr : r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {l : ℕ} (hGl : ∀ k < l, ‖coeff k G‖ ≤ r) :
    ∀ k < l, ‖coeff k ((exp K).subst G - 1)‖ ≤ r := fun k hk ↦
  (norm_coeff_single_mul_prod_one _ k).symm.trans_le <| norm_coeff_subst_exp_sub_one_mul_prod_le
    (c := fun _ : Unit ↦ 1) (fun _ ↦ zero_le_one) hG hr
    (norm_coeff_mul_prod_le_of_le fun i hi ↦ hGl i (hi.trans_lt hk))

/-- **Integral logarithms, coefficientwise.** Let `a ≠ 0` with `‖a‖ ≤ p ^ (-1 / (p - 1))`, and
let `G` have no constant term. If `exp(a G) = 1 + a H` and `H` is integral in the degrees at most
`n`, then the coefficient of `G` of degree `n` is integral. -/
theorem norm_coeff_le_one_of_subst_exp_smul_eq {a : K} (ha0 : a ≠ 0)
    (ha : ‖a‖ ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {G H : K⟦X⟧} (hG : constantCoeff G = 0)
    (h : (exp K).subst (a • G) = 1 + a • H) {n : ℕ} (hH : ∀ k ≤ n, ‖coeff k H‖ ≤ 1) :
    ‖coeff n G‖ ≤ 1 := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have haG : constantCoeff (a • G) = 0 := by simp [hG]
  have haH : constantCoeff (a • H) = 0 := by
    have h0 := congrArg constantCoeff h
    rw [constantCoeff_subst_exp haG, map_add, map_one, left_eq_add] at h0
    exact h0
  -- `a G = log (exp (a G)) = log (1 + a H)`.
  have hlog : a • G = (log K).subst (a • H) := by
    rw [← logOf_subst_exp haG, h, logOf_eq, add_sub_cancel_left]
  have key : ‖coeff n (a • G)‖ ≤ ‖a‖ := by
    rw [hlog]
    refine norm_coeff_subst_le_of_le haH (ρ := ‖a‖) (fun k hk ↦ ?_) fun j ↦ ?_
    · rw [coeff_smul, smul_eq_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg a) (hH k hk)
    · rcases eq_or_ne j 0 with rfl | hj
      · simp
      simpa [coeff_log_eq_neg_one_pow_div, hj] using norm_inv_mul_pow_le (norm_nonneg a) ha hj
        (TauCeti.amiceRadius_zero_pow_sub_one_le_norm_natCast (L := K) hj)
  rw [coeff_smul, smul_eq_mul, norm_mul] at key
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (norm_pos_iff.2 ha0)

end Padic

/-! ### Integral series in a series `T` without constant term -/

section Padic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K]
  [NormedAlgebra ℚ_[p] K]

/-- **Integral logarithms in `T`.** Let `a ≠ 0` with `‖a‖ ≤ p ^ (-1 / (p - 1))`, let `G` and `T`
have no constant term, and let `exp(a G) = 1 + a H₀(T)` with `H₀` integral. Then `G = G₀(T)` for
an integral `G₀`, namely `G₀ = log(1 + a H₀) / a`. -/
theorem exists_eq_subst_of_subst_exp_smul_eq {a : K} (ha0 : a ≠ 0)
    (ha : ‖a‖ ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {T : K⟦X⟧} (hT0 : constantCoeff T = 0)
    {G H₀ : K⟦X⟧} (hG : constantCoeff G = 0) (hH₀ : ∀ k, ‖coeff k H₀‖ ≤ 1)
    (h : (exp K).subst (a • G) = 1 + a • H₀.subst T) :
    ∃ G₀ : K⟦X⟧, (∀ k, ‖coeff k G₀‖ ≤ 1) ∧ G = G₀.subst T := by
  have hT : HasSubst T := .of_constantCoeff_zero' hT0
  have hH₀0 : constantCoeff H₀ = 0 := by
    have h0 := congrArg constantCoeff h
    simpa [hG, constantCoeff_subst_of_constantCoeff_zero' hT0, ha0] using h0
  have h1 : constantCoeff (1 + a • H₀) = 1 := by simp [hH₀0]
  set G₀ := a⁻¹ • logOf (1 + a • H₀)
  have hG₀ : constantCoeff G₀ = 0 := by simp [G₀, constantCoeff_logOf h1]
  have hexp : (exp K).subst (a • G₀) = 1 + a • H₀ := by
    rw [smul_inv_smul₀ ha0, subst_exp_logOf h1]
  refine ⟨G₀, fun k ↦ norm_coeff_le_one_of_subst_exp_smul_eq ha0 ha hG₀ hexp fun j _ ↦ hH₀ j,
    smul_right_injective _ ha0 ((subst_exp_inj (by simp [hG]) ?_).1 ?_)⟩
  · simp [constantCoeff_subst_of_constantCoeff_zero' hT0, hG₀]
  · have haG₀ : HasSubst (a • G₀) := .of_constantCoeff_zero' (by simp [hG₀])
    -- the goal is stated with `(fun x ↦ a • x) G`; reduce it to `a • G` so that `h` rewrites
    beta_reduce
    rw [h, ← subst_smul hT a G₀, ← subst_comp_subst_apply haG₀ hT, hexp, subst_add hT,
      subst_one, subst_smul hT]

/-- **Prime-to-`p` roots of exponentials in `T`.** Let `G` and `T` have no constant term and `m`
be prime to `p`. If `exp(G) ^ m = F(T)` with `F` integral, then `exp(G) = f₀(T)` for an integral
`f₀`, namely the formal binomial power `f₀ = F ^ (1 / m)`: this is
`PowerSeries.exists_eq_subst_of_pow_eq_subst` with `‖m‖ = 1`. For `T = X`: if `exp(G) ^ m` is
integral, so is `exp(G)`. -/
theorem exists_subst_exp_eq_subst_of_pow_eq_subst {T : K⟦X⟧} (hT0 : constantCoeff T = 0)
    {G : K⟦X⟧} (hG : constantCoeff G = 0) {m : ℕ} (hm : ¬p ∣ m) {F : K⟦X⟧}
    (hF : ∀ k, ‖coeff k F‖ ≤ 1) (h : (exp K).subst G ^ m = F.subst T) :
    ∃ f₀ : K⟦X⟧, (∀ k, ‖coeff k f₀‖ ≤ 1) ∧ (exp K).subst G = f₀.subst T := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hm' : ‖(m : K)‖ = 1 := by
    rwa [TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_one_iff,
      Nat.Prime.coprime_iff_not_dvd hp.out]
  exact exists_eq_subst_of_pow_eq_subst hT0 (constantCoeff_subst_exp hG) hm' hF h

end Padic

end PowerSeries
