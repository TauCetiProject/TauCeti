/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Simple
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Prediction under a misspecified second-order structure

Let the observations `Y` and the predictand `ψ` be centred and square integrable under a true law
`P₀` and a presumed law `P₁`, and let the second moments under the two laws be comparable on the
linear span of `ψ` and `Y`: `a E₀ h² ≤ E₁ h² ≤ b E₀ h²` with `a > 0`. Write `e₀` and `e₁` for the
errors of the best affine predictors computed under `P₀` and `P₁`. Then

* `E₀ e₁² = E₀ e₀² + E₀ (e₁ − e₀)²` (Pythagoras: `e₁ − e₀` is a combination of the observations);
* `E₀ e₁² / E₀ e₀² ≤ 1 + (b − a)² / (4ab)` (Cleveland's bound on the loss of efficiency);
* `a ≤ E₁ e₁² / E₀ e₁² ≤ b` (the presumed mean squared error of the presumed predictor is
  comparable with its true one).

## Main results

* `TauCeti.four_mul_mul_mul_le_sq_sub_mul_of_forall_quadratic_le`: the inequality between real
  quadratic polynomials behind Cleveland's bound.
* `TauCeti.four_mul_mul_mul_integral_sq_le`: for `e` and `d` in `L²` of both laws, with `e ⊥ d`
  under `P₀` and `e + d ⊥ d` under `P₁`, comparability on the line `e + t d` gives
  `4ab E₀ d² ≤ (b − a)² E₀ e²`, for any real `a` and `b`.
* `TauCeti.integral_add_sq_div_bounds`: the three statements above for such `e` and `d`.
* `TauCeti.misspecified_prediction_bounds`: the three statements for the prediction errors.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §3.2: (1), p. 58; (3)–(4), p. 59; Theorem 1, (5), p. 60, with its
  proof on pp. 60–61.

## Provenance

Adapted from `MSSS/Geostatistics/Equivalence.lean` in B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

/-- **Cleveland's inequality for quadratic polynomials.** If
`a (Q + D t²) ≤ α − 2 β t + β t² ≤ b (Q + D t²)` for every real `t`, with `D > 0`, then
`4 a b D ≤ (b − a)² Q`. Here `Q + D t²` and `α − 2 β t + β t²` are the second moments of
`e + t d` under two laws, with `e ⊥ d` under the first and `e + d ⊥ d` under the second. No sign
condition on `a` and `b` is needed. -/
theorem four_mul_mul_mul_le_sq_sub_mul_of_forall_quadratic_le {a b Q D α β : ℝ} (hD : 0 < D)
    (h : ∀ t : ℝ, a * (Q + D * (t * t)) ≤ α - 2 * β * t + β * (t * t) ∧
      α - 2 * β * t + β * (t * t) ≤ b * (Q + D * (t * t))) :
    4 * a * b * D ≤ (b - a) ^ 2 * Q := by
  have hlow (t : ℝ) : 0 ≤ (β - a * D) * (t * t) + -(2 * β) * t + (α - a * Q) := by
    linarith [(h t).1]
  have hhigh (t : ℝ) : 0 ≤ (b * D - β) * (t * t) + 2 * β * t + (b * Q - α) := by
    linarith [(h t).2]
  have hu := nonneg_of_forall_quadratic_nonneg hlow
  have hv := nonneg_of_forall_quadratic_nonneg hhigh
  have h₁ : β ^ 2 ≤ (β - a * D) * (α - a * Q) := by
    have hd := discrim_le_zero hlow
    rw [discrim] at hd
    linarith
  have h₂ : β ^ 2 ≤ (b * D - β) * (b * Q - α) := by
    have hd := discrim_le_zero hhigh
    rw [discrim] at hd
    linarith
  have hba : 0 ≤ b - a := le_of_mul_le_mul_right (by linarith : 0 * D ≤ (b - a) * D) hD
  rcases hba.eq_or_lt with hab | hab
  · -- `a = b` forces `β = a D` and `β = 0`, hence `a = b = 0`.
    obtain rfl : a = b := by linarith
    have hu0 : β - a * D = 0 := by linarith
    rw [hu0, zero_mul] at h₁
    have hβ : β = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg β))
    have ha : a = 0 := (mul_eq_zero.1 (by linarith : a * D = 0)).resolve_right hD.ne'
    simp [ha]
  · have hQ : 0 ≤ Q :=
      le_of_mul_le_mul_left (by linarith [(h 0).1, (h 0).2] : (b - a) * 0 ≤ (b - a) * Q) hab
    have hbound : D * β ^ 2 ≤ Q * ((β - a * D) * (b * D - β)) := by
      refine le_of_mul_le_mul_left ?_ hab
      linarith [mul_le_mul_of_nonneg_right h₁ hv, mul_le_mul_of_nonneg_right h₂ hu]
    have hK : 4 * a * b * ((β - a * D) * (b * D - β)) ≤ (b - a) ^ 2 * β ^ 2 := by
      nlinarith [sq_nonneg ((a + b) * β - 2 * a * b * D)]
    rcases le_or_gt (a * b) 0 with hab0 | hab0
    · nlinarith [mul_nonneg (sq_nonneg (b - a)) hQ, mul_nonneg (neg_nonneg.2 hab0) hD.le]
    · have hβ : β ≠ 0 := by
        rintro rfl
        nlinarith [mul_nonneg hu hv, mul_pos hab0 (mul_pos hD hD)]
      refine le_of_mul_le_mul_right ?_ (sq_pos_iff.2 hβ)
      calc 4 * a * b * D * β ^ 2 = 4 * (a * b) * (D * β ^ 2) := by ring
        _ ≤ 4 * (a * b) * (Q * ((β - a * D) * (b * D - β))) :=
            mul_le_mul_of_nonneg_left hbound (by linarith)
        _ = Q * (4 * a * b * ((β - a * D) * (b * D - β))) := by ring
        _ ≤ Q * ((b - a) ^ 2 * β ^ 2) := mul_le_mul_of_nonneg_left hK hQ
        _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {P₀ P₁ : Measure Ω}

/-- **Cleveland's inequality.** Let `e` and `d` be square integrable under `P₀` and `P₁`, with
`e ⊥ d` under `P₀` and `e + d ⊥ d` under `P₁`. If the second moments under `P₁` of the functions
`e + t d` lie between `a` and `b` times those under `P₀`, then
`4 a b E₀ d² ≤ (b − a)² E₀ e²`. -/
theorem four_mul_mul_mul_integral_sq_le {e d : Ω → ℝ} (he₀ : MemLp e 2 P₀) (he₁ : MemLp e 2 P₁)
    (hd₀ : MemLp d 2 P₀) (hd₁ : MemLp d 2 P₁) (hor₀ : ∫ ω, e ω * d ω ∂P₀ = 0)
    (hor₁ : ∫ ω, (e ω + d ω) * d ω ∂P₁ = 0) {a b : ℝ}
    (hcomp : ∀ t : ℝ,
      a * ∫ ω, (e ω + t * d ω) ^ 2 ∂P₀ ≤ ∫ ω, (e ω + t * d ω) ^ 2 ∂P₁ ∧
        ∫ ω, (e ω + t * d ω) ^ 2 ∂P₁ ≤ b * ∫ ω, (e ω + t * d ω) ^ 2 ∂P₀) :
    4 * a * b * ∫ ω, d ω ^ 2 ∂P₀ ≤ (b - a) ^ 2 * ∫ ω, e ω ^ 2 ∂P₀ := by
  rcases (integral_nonneg fun ω ↦ sq_nonneg (d ω) : 0 ≤ ∫ ω, d ω ^ 2 ∂P₀).eq_or_lt with hD0 | hD
  · rw [← hD0, mul_zero]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hcross : ∫ ω, e ω * d ω ∂P₁ = -∫ ω, d ω ^ 2 ∂P₁ := by
      have hsum : ∫ ω, (e ω + d ω) * d ω ∂P₁ = ∫ ω, e ω * d ω ∂P₁ + ∫ ω, d ω ^ 2 ∂P₁ := by
        have hed : Integrable (fun ω ↦ e ω * d ω) P₁ := he₁.integrable_mul hd₁
        rw [← integral_add hed hd₁.integrable_sq]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      linarith
    refine four_mul_mul_mul_le_sq_sub_mul_of_forall_quadratic_le (α := ∫ ω, e ω ^ 2 ∂P₁)
      (β := ∫ ω, d ω ^ 2 ∂P₁) hD fun t ↦ ?_
    have ht := hcomp t
    rw [he₀.integral_add_const_mul_sq hd₀, he₁.integral_add_const_mul_sq hd₁, hor₀, hcross]
      at ht
    constructor <;> linarith [ht.1, ht.2]

/-- **Pythagoras, Cleveland's bound and the presumed-error bounds**, for functions `e` and `d`
square integrable under `P₀` and `P₁` with `e ⊥ d` under `P₀` and `e + d ⊥ d` under `P₁`. If the
second moments under `P₁` of the functions `e + t d` lie between `a` and `b` times those under
`P₀`, with `a > 0`, and `E₀ e² > 0`, then
`1 ≤ E₀ (e + d)² / E₀ e² = 1 + E₀ d² / E₀ e² ≤ 1 + (b − a)² / (4ab)` and
`a ≤ E₁ (e + d)² / E₀ (e + d)² ≤ b`. -/
theorem integral_add_sq_div_bounds {e d : Ω → ℝ} (he₀ : MemLp e 2 P₀) (he₁ : MemLp e 2 P₁)
    (hd₀ : MemLp d 2 P₀) (hd₁ : MemLp d 2 P₁) (hor₀ : ∫ ω, e ω * d ω ∂P₀ = 0)
    (hor₁ : ∫ ω, (e ω + d ω) * d ω ∂P₁ = 0) {a b : ℝ} (ha : 0 < a)
    (hQ : 0 < ∫ ω, e ω ^ 2 ∂P₀)
    (hcomp : ∀ t : ℝ,
      a * ∫ ω, (e ω + t * d ω) ^ 2 ∂P₀ ≤ ∫ ω, (e ω + t * d ω) ^ 2 ∂P₁ ∧
        ∫ ω, (e ω + t * d ω) ^ 2 ∂P₁ ≤ b * ∫ ω, (e ω + t * d ω) ^ 2 ∂P₀) :
    1 ≤ (∫ ω, (e ω + d ω) ^ 2 ∂P₀) / ∫ ω, e ω ^ 2 ∂P₀ ∧
      (∫ ω, (e ω + d ω) ^ 2 ∂P₀) / (∫ ω, e ω ^ 2 ∂P₀) =
        1 + (∫ ω, d ω ^ 2 ∂P₀) / ∫ ω, e ω ^ 2 ∂P₀ ∧
      (∫ ω, (e ω + d ω) ^ 2 ∂P₀) / (∫ ω, e ω ^ 2 ∂P₀) ≤ 1 + (b - a) ^ 2 / (4 * a * b) ∧
      a ≤ (∫ ω, (e ω + d ω) ^ 2 ∂P₁) / ∫ ω, (e ω + d ω) ^ 2 ∂P₀ ∧
      (∫ ω, (e ω + d ω) ^ 2 ∂P₁) / (∫ ω, (e ω + d ω) ^ 2 ∂P₀) ≤ b := by
  have hD : 0 ≤ ∫ ω, d ω ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsplit : ∫ ω, (e ω + d ω) ^ 2 ∂P₀ = ∫ ω, e ω ^ 2 ∂P₀ + ∫ ω, d ω ^ 2 ∂P₀ := by
    have h1 := he₀.integral_add_const_mul_sq hd₀ 1
    simpa only [one_mul, hor₀, mul_zero, add_zero, one_pow] using h1
  have hcmp := hcomp 1
  simp only [one_mul] at hcmp
  have hE : 0 < ∫ ω, (e ω + d ω) ^ 2 ∂P₀ := by
    rw [hsplit]
    exact add_pos_of_pos_of_nonneg hQ hD
  have hb : 0 < b :=
    (mul_pos_iff_of_pos_right hE).1 ((mul_pos ha hE).trans_le (hcmp.1.trans hcmp.2))
  have hbound := four_mul_mul_mul_integral_sq_le he₀ he₁ hd₀ hd₁ hor₀ hor₁ hcomp
  have hratio : (∫ ω, d ω ^ 2 ∂P₀) / (∫ ω, e ω ^ 2 ∂P₀) ≤ (b - a) ^ 2 / (4 * a * b) :=
    (div_le_div_iff₀ hQ (by positivity)).2 (by linarith)
  refine ⟨(le_div_iff₀ hQ).2 ?_, ?_, ?_, (le_div_iff₀ hE).2 hcmp.1, (div_le_iff₀ hE).2 hcmp.2⟩
  · rw [hsplit, one_mul]
    exact le_add_of_nonneg_right hD
  · rw [hsplit, add_div, div_self hQ.ne']
  · rw [hsplit, add_div, div_self hQ.ne']
    linarith

variable {ι : Type*} [Fintype ι]

/-- **Pythagoras, Cleveland's bound and the presumed-error bounds.** Let the observations `Y` and
the predictand `ψ` be centred and square integrable under the true law `P₀` and the presumed law
`P₁`, and let `a ≤ E₁ h² / E₀ h² ≤ b` for every `h` in their linear span with `E₀ h² > 0`. With
`eⱼ` the error of the best affine predictor computed under `Pⱼ`,
`1 ≤ E₀ e₁² / E₀ e₀² = 1 + E₀ (e₁ − e₀)² / E₀ e₀² ≤ 1 + (b − a)² / (4ab)` and
`a ≤ E₁ e₁² / E₀ e₁² ≤ b`. -/
theorem misspecified_prediction_bounds [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} (hY₀ : ∀ i, MemLp (Y i) 2 P₀) (hY₁ : ∀ i, MemLp (Y i) 2 P₁)
    (hψ₀ : MemLp ψ 2 P₀) (hψ₁ : MemLp ψ 2 P₁) (hcY₀ : ∀ i, P₀[Y i] = 0)
    (hcY₁ : ∀ i, P₁[Y i] = 0) (hcψ₀ : P₀[ψ] = 0) (hcψ₁ : P₁[ψ] = 0) {a b : ℝ} (ha : 0 < a)
    (hcomp : ∀ (c₀ : ℝ) (c : ι → ℝ),
      0 < ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀ →
        a * ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀ ≤
            ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₁ ∧
          ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₁ ≤
            b * ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀)
    (he : 0 < ∫ ω, predictionError P₀ Y ψ ω ^ 2 ∂P₀) :
    let e₀ := predictionError P₀ Y ψ
    let e₁ := predictionError P₁ Y ψ
    1 ≤ (∫ ω, e₁ ω ^ 2 ∂P₀) / ∫ ω, e₀ ω ^ 2 ∂P₀ ∧
      (∫ ω, e₁ ω ^ 2 ∂P₀) / (∫ ω, e₀ ω ^ 2 ∂P₀) =
        1 + (∫ ω, (e₁ ω - e₀ ω) ^ 2 ∂P₀) / ∫ ω, e₀ ω ^ 2 ∂P₀ ∧
      (∫ ω, e₁ ω ^ 2 ∂P₀) / (∫ ω, e₀ ω ^ 2 ∂P₀) ≤ 1 + (b - a) ^ 2 / (4 * a * b) ∧
      a ≤ (∫ ω, e₁ ω ^ 2 ∂P₁) / ∫ ω, e₁ ω ^ 2 ∂P₀ ∧
      (∫ ω, e₁ ω ^ 2 ∂P₁) / (∫ ω, e₁ ω ^ 2 ∂P₀) ≤ b := by
  dsimp only
  -- `e₁ = e₀ + d`, where `d` is the difference of the two predictors.
  let u : ι → ℝ := (bestAffineWeights P₀ Y ψ).2 - (bestAffineWeights P₁ Y ψ).2
  have he₀ := predictionError_apply_of_integral_eq_zero hY₀ hψ₀ hcY₀ hcψ₀
  have hrel (ω : Ω) :
      predictionError P₁ Y ψ ω = predictionError P₀ Y ψ ω + (0 + ∑ i, u i * Y i ω) := by
    simp only [u, he₀, predictionError_apply_of_integral_eq_zero hY₁ hψ₁ hcY₁ hcψ₁,
      Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hd (P : Measure Ω) [IsProbabilityMeasure P] (hY : ∀ i, MemLp (Y i) 2 P) :
      MemLp (fun ω ↦ 0 + ∑ i, u i * Y i ω) 2 P :=
    (memLp_const 0).add (memLp_finsetSum Finset.univ fun i _ ↦ (hY i).const_mul (u i))
  have hLp₀ := memLp_predictionError P₀ hY₀ hψ₀
  have hor₀ := integral_predictionError_mul hY₀ hψ₀ 0 u
  have hor₁ := integral_predictionError_mul hY₁ hψ₁ 0 u
  simp only [hrel] at hor₁
  have key := integral_add_sq_div_bounds (b := b) hLp₀ (memLp_predictionError P₀ hY₁ hψ₁)
    (hd P₀ hY₀) (hd P₁ hY₁) hor₀ hor₁ ha he fun t ↦ ?_
  · simpa only [hrel, add_sub_cancel_left] using key
  · have hspan (ω : Ω) : predictionError P₀ Y ψ ω + t * (0 + ∑ i, u i * Y i ω) =
        1 * ψ ω + ∑ i, (t * u i - (bestAffineWeights P₀ Y ψ).2 i) * Y i ω := by
      simp only [he₀, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    simp only [hspan]
    refine hcomp 1 _ ?_
    simp only [← hspan]
    rw [hLp₀.integral_add_const_mul_sq (hd P₀ hY₀), hor₀, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg he
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))

end TauCeti
