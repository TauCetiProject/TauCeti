/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.SparseRecovery.Robust.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.LpSparsity
import Mathlib.Analysis.MeanInequalities

/-!
# Error bounds in `ℓᵖ`, `1 ≤ p ≤ 2`, under the robust null space property

Under the `ℓ²`-robust null space property of order `s ≥ 1` with constants `0 ≤ ρ < 1` and `τ`
(`Matrix.HasRobustNullspace`), the error of `ℓ¹` minimization is controlled in every `ℓᵖ` norm with
`1 ≤ p ≤ 2`, interpolating between the `ℓ¹` and `ℓ²` bounds of `Matrix.stable_recovery`
(Foucart–Rauhut, Theorems 4.22 and 4.25 with `q = 2`).

For a vector `v`, let `S` be a set of `s` largest coordinates of `|v|`. Stechkin's bound gives
`‖v_{Sᶜ}‖_p ≤ s^{1/p - 1} ‖v‖₁`, the power mean inequality on `S` gives
`‖v_S‖_p ≤ s^{1/p - 1/2} ‖v_S‖₂`, and the robust null space property bounds `‖v_S‖₂`; so
`‖v‖_p ≤ (1 + ρ) s^{1/p - 1} ‖v‖₁ + τ s^{1/p - 1/2} ‖A v‖`
(`Matrix.HasRobustNullspace.lpNorm_le`). Combined with the `ℓ¹` comparison inequality this is the
`ℓᵖ` comparison inequality (`Matrix.lpNorm_sub_le_of_hasRobustNullspace`), and at a feasible
`ℓ¹` minimizer the robustness bound (`Matrix.lpNorm_sub_le_of_isMinOn`).

## Main statements

* `EuclideanSpace.restrictedLpNorm_le_card_rpow_mul`: for `0 < p ≤ q`,
  `‖x_S‖_p ≤ |S|^{1/p - 1/q} ‖x_S‖_q`.
* `Matrix.HasRobustNullspace.lpNorm_le`: the `ℓᵖ` bound by the `ℓ¹` norm and the measurements.
* `Matrix.lpNorm_sub_le_of_hasRobustNullspace`: the `ℓᵖ` comparison inequality.
* `Matrix.lpNorm_sub_le_of_isMinOn`: robustness of quadratically constrained basis pursuit in
  `ℓᵖ`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Theorem 4.22, p. 88, and Theorem 4.25, p. 89.
-/

public section

open Finset

namespace EuclideanSpace

variable {ι : Type*}

/-- **Comparison of restricted `ℓᵖ` norms** (power mean inequality). For `0 < p ≤ q` and a finite
set `S` of coordinates, `‖x_S‖_p ≤ |S|^{1/p - 1/q} ‖x_S‖_q`. -/
theorem restrictedLpNorm_le_card_rpow_mul (x : EuclideanSpace ℝ ι) {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (S : Finset ι) :
    x.restrictedLpNorm p S ≤ (#S : ℝ) ^ (p⁻¹ - q⁻¹) * x.restrictedLpNorm q S := by
  have hq : 0 < q := hp.trans_le hpq
  have hsum : 0 ≤ ∑ j ∈ S, |x j| ^ p := sum_nonneg fun _ _ ↦ by positivity
  -- With `r = q / p ≥ 1`: `(∑ |xⱼ|ᵖ)^r ≤ |S|^{r - 1} ∑ |xⱼ|^q`.
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := S) (f := fun j ↦ |x j| ^ p)
    ((one_le_div hp).2 hpq) fun _ _ ↦ by positivity
  simp_rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne'] at h
  rw [restrictedLpNorm_def, restrictedLpNorm_def]
  calc (∑ j ∈ S, |x j| ^ p) ^ p⁻¹ = ((∑ j ∈ S, |x j| ^ p) ^ (q / p)) ^ q⁻¹ := by
        rw [← Real.rpow_mul hsum]
        congr 1
        field_simp
    _ ≤ ((#S : ℝ) ^ (q / p - 1) * ∑ j ∈ S, |x j| ^ q) ^ q⁻¹ :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (sum_nonneg fun _ _ ↦ by positivity),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 2
        field_simp

end EuclideanSpace

namespace Matrix

open EuclideanSpace

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

namespace HasRobustNullspace

variable {A : Matrix m ι ℝ} {s : ℕ} {ρ τ : ℝ}

/-- **The `ℓᵖ` bound** (Foucart–Rauhut, proof of Theorem 4.25). Under the `ℓ²`-robust null space
property of order `s > 0` with `ρ ≥ 0`, for `1 ≤ p ≤ 2` every `v` satisfies
`‖v‖_p ≤ (1 + ρ) s^{1/p - 1} ‖v‖₁ + τ s^{1/p - 1/2} ‖A v‖`. At `p = 2` this is
`Matrix.HasRobustNullspace.norm_le`. -/
theorem lpNorm_le (hA : A.HasRobustNullspace s ρ τ) (hs : 0 < s) (hρ : 0 ≤ ρ) {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (v : EuclideanSpace ℝ ι) :
    v.lpNorm p ≤ (1 + ρ) * (s : ℝ) ^ (p⁻¹ - 1) * v.restrictedL1Norm univ +
      τ * (s : ℝ) ^ (p⁻¹ - 1 / 2) * ‖toEuclideanLin A v‖ := by
  set L := v.restrictedL1Norm univ
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have he : 0 ≤ p⁻¹ - 2⁻¹ := sub_nonneg.2 (inv_anti₀ (by linarith) hp2)
  -- A set `S` of `min s N` largest coordinates of `|v|`.
  obtain ⟨S, hS, hmax⟩ := v.exists_card_eq_and_forall_abs_le (min_le_right s (Fintype.card ι))
  have hSs : #S ≤ s := hS ▸ min_le_left _ _
  -- The tail: Stechkin's bound, or `0` when `S` is everything.
  have htail : v.restrictedLpNorm p Sᶜ ≤ (s : ℝ) ^ (p⁻¹ - 1) * L := by
    by_cases hfull : S = univ
    · rw [hfull, compl_univ, restrictedLpNorm_empty v (by linarith)]
      exact mul_nonneg (by positivity) (v.restrictedL1Norm_nonneg _)
    have hSs' : #S = s := by
      have := (card_lt_iff_ne_univ S).2 hfull
      omega
    exact restrictedLpNorm_compl_le hp1 hs v S hSs' hmax
  -- The head: the power mean inequality, then the robust null space property.
  have hS2 : v.restrictedLpNorm 2 S = √(∑ j ∈ S, v j ^ 2) := by
    rw [← restrictedLpNorm_sq, Real.sqrt_sq (v.restrictedLpNorm_nonneg 2 S)]
  have hhead : v.restrictedLpNorm p S ≤
      (s : ℝ) ^ (p⁻¹ - 2⁻¹) * (ρ / √(s : ℝ) * L + τ * ‖toEuclideanLin A v‖) := by
    have hb : √(∑ j ∈ S, v j ^ 2) ≤ ρ / √(s : ℝ) * L + τ * ‖toEuclideanLin A v‖ := by
      refine ((hasRobustNullspace_def A s ρ τ).1 hA v S hSs).trans ?_
      rw [mul_div_right_comm]
      gcongr
      exact v.restrictedL1Norm_mono (subset_univ _)
    calc v.restrictedLpNorm p S ≤ (#S : ℝ) ^ (p⁻¹ - 2⁻¹) * √(∑ j ∈ S, v j ^ 2) := by
          simpa only [hS2] using v.restrictedLpNorm_le_card_rpow_mul (by linarith) hp2 S
      _ ≤ (s : ℝ) ^ (p⁻¹ - 2⁻¹) * √(∑ j ∈ S, v j ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast hSs) he) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  -- `v` is the sum of its truncations to `S` and `Sᶜ`.
  have hsplit : v = WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp v)) +
      WithLp.toLp 2 (((Sᶜ : Finset ι) : Set ι).indicator (WithLp.ofLp v)) := by
    ext j
    by_cases hj : j ∈ S <;> simp [hj]
  have hv : v.lpNorm p ≤ v.restrictedLpNorm p S + v.restrictedLpNorm p Sᶜ := by
    conv_lhs => rw [hsplit]
    exact (lpNorm_add_le _ _ hp1).trans_eq (by rw [lpNorm_toLp_indicator, lpNorm_toLp_indicator])
  have hrs : (s : ℝ) ^ (p⁻¹ - 2⁻¹) / √(s : ℝ) = (s : ℝ) ^ (p⁻¹ - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hs']
    congr 1
    ring
  refine hv.trans ((add_le_add hhead htail).trans_eq ?_)
  rw [one_div, ← hrs]
  ring

end HasRobustNullspace

/-- **The `ℓᵖ` comparison inequality** (Foucart–Rauhut, Theorem 4.25 with `q = 2`). Under the
`ℓ²`-robust null space property of order `s ≥ 1` with `0 ≤ ρ < 1`, for `1 ≤ p ≤ 2` and all `x`,
`z`, `‖z - x‖_p ≤ C s^{1/p - 1} (‖z‖₁ - ‖x‖₁ + 2 σₛ(x)₁) + D s^{1/p - 1/2} ‖A (z - x)‖` with
`C = (1 + ρ)² / (1 - ρ)` and `D = (3 + ρ) τ / (1 - ρ)`. -/
theorem lpNorm_sub_le_of_hasRobustNullspace {A : Matrix m ι ℝ} {s : ℕ} {ρ τ p : ℝ}
    (hs : 1 ≤ s) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hA : A.HasRobustNullspace s ρ τ) (x z : EuclideanSpace ℝ ι) :
    (z - x).lpNorm p ≤
      (1 + ρ) ^ 2 / (1 - ρ) / (s : ℝ) ^ (1 - p⁻¹) *
          (z.restrictedL1Norm univ - x.restrictedL1Norm univ + 2 * x.bestSparseL1Error s) +
        (3 + ρ) * τ / (1 - ρ) * (s : ℝ) ^ (p⁻¹ - 1 / 2) *
          ‖toEuclideanLin A (z - x)‖ := by
  have hs0 : 0 < s := hs
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs0
  -- The `ℓ¹` comparison inequality at a set `T` attaining `σₛ(x)₁`.
  obtain ⟨T, hT, hσ⟩ := x.exists_restrictedL1Norm_compl_eq_bestSparseL1Error s
  have hcmp := (hasRobustNullspaceAt_iff (by linarith) hρ).1 (hA.hasRobustNullspaceAt hs0 hT) x z
  rw [hσ] at hcmp
  have hc : 0 ≤ (1 + ρ) * (s : ℝ) ^ (p⁻¹ - 1) := by positivity
  have hpow : (s : ℝ) ^ (p⁻¹ - 1 / 2) = (s : ℝ) ^ (p⁻¹ - 1) * √(s : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs']
    congr 1
    ring
  have hdiv : 1 / (s : ℝ) ^ (1 - p⁻¹) = (s : ℝ) ^ (p⁻¹ - 1) := by
    rw [one_div, ← Real.rpow_neg hs'.le, neg_sub]
  refine ((hA.lpNorm_le hs0 hρ0 hp1 hp2 (z - x)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hcmp hc) _)).trans_eq ?_
  rw [div_eq_mul_one_div _ ((s : ℝ) ^ (1 - p⁻¹)), hdiv, hpow]
  field_simp
  ring

/-- **Robustness in `ℓᵖ`** (Foucart–Rauhut, Theorem 4.22 with the constants of Theorem 4.25).
Under the `ℓ²`-robust null space property of order `s ≥ 1` with `0 ≤ ρ < 1`, let
`‖A x - y‖ ≤ η`, and let `x♯` be feasible, `‖A x♯ - y‖ ≤ η`, and minimize the `ℓ¹` norm on the
feasible set. Then for `1 ≤ p ≤ 2`,
`‖x - x♯‖_p ≤ 2 C s^{1/p - 1} σₛ(x)₁ + 2 D s^{1/p - 1/2} η` with `C = (1 + ρ)² / (1 - ρ)` and
`D = (3 + ρ) τ / (1 - ρ)`, `τ ≥ 0`. -/
theorem lpNorm_sub_le_of_isMinOn {A : Matrix m ι ℝ} {s : ℕ} {ρ τ p : ℝ}
    (hs : 1 ≤ s) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hτ : 0 ≤ τ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hA : A.HasRobustNullspace s ρ τ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ m) {η : ℝ}
    (hx : ‖toEuclideanLin A x - y‖ ≤ η) {xs : EuclideanSpace ℝ ι}
    (hxs : ‖toEuclideanLin A xs - y‖ ≤ η)
    (hmin : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ z.restrictedL1Norm univ)
      {z | ‖toEuclideanLin A z - y‖ ≤ η} xs) :
    (x - xs).lpNorm p ≤
      2 * (1 + ρ) ^ 2 / (1 - ρ) / (s : ℝ) ^ (1 - p⁻¹) * x.bestSparseL1Error s +
        2 * (3 + ρ) * τ / (1 - ρ) * (s : ℝ) ^ (p⁻¹ - 1 / 2) * η := by
  have hAv : ‖toEuclideanLin A (xs - x)‖ ≤ 2 * η := by
    rw [map_sub, show toEuclideanLin A xs - toEuclideanLin A x =
      (toEuclideanLin A xs - y) - (toEuclideanLin A x - y) by abel]
    linarith [norm_sub_le (toEuclideanLin A xs - y) (toEuclideanLin A x - y)]
  have hl1 : xs.restrictedL1Norm univ ≤ x.restrictedL1Norm univ := hmin hx
  have h := lpNorm_sub_le_of_hasRobustNullspace hs hρ0 hρ hp1 hp2 hA x xs
  rw [← lpNorm_neg, neg_sub]
  refine h.trans ?_
  -- The `ℓ¹` difference is `≤ 0` and `‖A (x♯ - x)‖ ≤ 2 η`.
  calc _ ≤ (1 + ρ) ^ 2 / (1 - ρ) / (s : ℝ) ^ (1 - p⁻¹) * (2 * x.bestSparseL1Error s) +
        (3 + ρ) * τ / (1 - ρ) * (s : ℝ) ^ (p⁻¹ - 1 / 2) * (2 * η) := by
        gcongr
        linarith
    _ = _ := by ring

end Matrix
