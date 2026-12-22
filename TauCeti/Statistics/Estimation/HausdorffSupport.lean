/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.MissedSet
import TauCeti.MeasureTheory.Covering.PackingNumber

/-!
# Estimating the support of a standard law in the Hausdorff distance

Let `μ` be a probability measure carried by a set `S` (`μ Sᶜ = 0`; for instance the support of
`μ`). The law `μ` is `(a, b)`-standard on `S` if `μ (closedBall x r) ≥ min 1 (a r^b)` for every
`x ∈ S` and `r > 0`. The sample `X₁, …, Xₙ` of `n` independent draws from `μ` estimates `S` by
the finite set `{X₁, …, Xₙ}`, and this file bounds the Hausdorff distance `hausdorffDist` between
the two.

The sampling bound: for `ε > 0`,
`P(d_H({X₁, …, Xₙ}, S) > ε) ≤ max(1, 4^b / (a ε^b)) · exp(-n min(1, a ε^b / 2^b))`.
For `a > 0`, a maximal `ε/2`-separated subset of `S` has at most `max(1, 4^b / (a ε^b))` points. The
disjoint balls of radius `ε/4` about them each carry mass at least `min(1, a (ε/4)^b)`. If each
ball of radius `ε/2` about these points contains a sample point, every point of `S` is within `ε`
of the sample, and the sample lies in `S` almost surely; a union bound and `(1 - u)^n ≤ e^{-nu}`
give the bound.

For `a > 0` and `b > 0`, there is a constant `C > 0` depending only on `a` and `b` such that
`E d_H({X₁, …, Xₙ}, S) ≤ C (log n / n)^{1/b}` for every `(a, b)`-standard law and every `n ≥ 2`.
The expectation is the lower Lebesgue integral, so no measurability of the Hausdorff distance is
needed. Almost surely the distance is at most `2 a^{-1/b}`, since the balls of radius `a^{-1/b}`
about the points of `S` have mass `1`; split the expectation at `ε_n` with
`a ε_n^b / 2^b = (1 + 1/b) log n / n` and apply the sampling bound.

For an i.i.d. sequence `X₀, X₁, …` with such a law and `a > 0`, the sampling bound at the level
`2 (2/a)^{1/b} (log (n + 1) / n)^{1/b}` tends to `0`. A lower bound `μ (ball x r) ≥ c r^d` for
`x ∈ S` and only for `0 < r < r₀` makes `μ` `(a, d)`-standard for some `a > 0`; hence under this
local bound `d_H({X₀, …, X_{n-1}}, S) = O_P((log (n + 1) / n)^{1/d})`.

Neither compactness nor closedness of `S` is used. For `a > 0`, standardness implies that `S` is
totally bounded. The sampling bound holds for every real `a` and `b` (for `a ≤ 0` the right side
is at least `1`).

## Main results

* `TauCeti.measure_hausdorffDist_gt_le`: the sampling bound.
* `TauCeti.lintegral_hausdorffDist_le`: the rate `C (log n / n)^{1/b}`.
* `TauCeti.exists_pos_forall_min_one_le_measure_closedBall`: a lower bound `c r^b` for the mass of
  the balls of radius `r < r₀` about the points of `S` makes the law standard on `S`.
* `TauCeti.tendsto_measure_hausdorffDist_gt`: for an i.i.d. sequence, with probability tending to
  `1` the Hausdorff distance is at most `2 (2/a)^{1/b} (log (n + 1) / n)^{1/b}`.
* `TauCeti.isBoundedInProbabilityAlong_hausdorffDist`: under the local lower bound for the mass of
  balls, the Hausdorff distance divided by `(log (n + 1) / n)^{1/d}` is bounded in probability.

## References

* F. Chazal, M. Glisse, C. Labruère and B. Michel, *Convergence rates for persistence diagram
  estimation in topological data analysis*, J. Mach. Learn. Res. **16** (2015), 3603–3635.
* A. Cuevas and A. Rodríguez-Casal, *On boundary estimation*, Adv. in Appl. Probab. **36** (2004),
  340–354.
-/

public section

open MeasureTheory Metric Set
open scoped NNReal

namespace TauCeti

universe u

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

variable [PseudoMetricSpace E] [OpensMeasurableSpace E] {S : Set E} {a b : ℝ}

/-- For a law that is `(a, b)`-standard on `S` with `a > 0` and every `r > 0`, the set `S` has a
finite `2 r`-net inside `S` with at most `1 / min(1, a r^b)` points. -/
private theorem exists_finset_net
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset E, ↑T ⊆ S ∧ T.card * min 1 (a * r ^ b) ≤ 1 ∧
      ∀ x ∈ S, ∃ p ∈ T, dist x p ≤ 2 * r := by
  have hc : 0 < min 1 (a * r ^ b) := lt_min one_pos (mul_pos ha (Real.rpow_pos_of_pos hr b))
  lift r to ℝ≥0 using hr.le
  obtain ⟨T, hTS, hcov, -, hcard⟩ := exists_finset_isCover_pairwiseDisjoint_closedBall
    (μ := μ) (A := S) (ε := 2 * r) (m := ENNReal.ofReal (min 1 (a * r ^ b)))
    (fun x hx ↦ by simpa using hstd x hx r hr) (ENNReal.ofReal_pos.2 hc).ne' (measure_ne_top _ _)
  refine ⟨T, hTS, ENNReal.ofReal_le_one.1 ?_, fun x hx ↦ ?_⟩
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact hcard.trans prob_le_one
  · simpa using hcov.subset_iUnion_closedBall hx

/-- The packing count of the sampling bound: `1 / min(1, a (ε/4)^b) = max(1, 4^b / (a ε^b))`. -/
private theorem one_div_min_one_mul_div_four_rpow (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    1 / min 1 (a * (ε / 4) ^ b) = max 1 (4 ^ b / (a * ε ^ b)) := by
  rw [Real.div_rpow hε.le (by norm_num), ← mul_div_assoc, one_div]
  rcases le_total 1 (a * ε ^ b / 4 ^ b) with h | h
  · rw [min_eq_left h, inv_one, max_eq_left]
    rw [div_le_one (by positivity)]
    rwa [le_div_iff₀ (by positivity), one_mul] at h
  · rw [min_eq_right h, max_eq_right, inv_div]
    rw [one_le_div (by positivity)]
    rwa [div_le_one (by positivity)] at h

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Outside the null event that some draw leaves `S`, a sample at Hausdorff distance more than
`ε` from `S` misses the ball of radius `ε / 2` about some point of an `ε / 2`-net of `S`. -/
private theorem setOf_lt_hausdorffDist_subset {T : Finset E} {ε : ℝ} (hε : 0 ≤ ε)
    (hcov : ∀ x ∈ S, ∃ p ∈ T, dist x p ≤ ε / 2) (n : ℕ) :
    {X : Fin n → E | ε < hausdorffDist (range X) S} ⊆
      (⋃ i, (fun X : Fin n → E ↦ X i) ⁻¹' Sᶜ) ∪
        ⋃ p ∈ T, Set.pi univ fun _ ↦ (closedBall p (ε / 2))ᶜ := by
  intro X hX
  by_contra h
  simp only [mem_union, mem_iUnion, mem_preimage, mem_compl_iff, not_or, not_exists, not_not,
    mem_pi, mem_univ, true_implies, exists_prop] at h
  obtain ⟨hXS, hT⟩ := h
  refine (hausdorffDist_le_of_mem_dist hε ?_ fun s hs ↦ ?_).not_gt hX
  · rintro _ ⟨i, rfl⟩
    exact ⟨X i, hXS i, by simp [hε]⟩
  · obtain ⟨p, hp, hsp⟩ := hcov s hs
    obtain ⟨i, hi⟩ : ∃ i, X i ∈ closedBall p (ε / 2) := by
      by_contra! h
      exact hT p ⟨hp, h⟩
    refine ⟨X i, mem_range_self i, (dist_triangle s p (X i)).trans ?_⟩
    rw [mem_closedBall, dist_comm] at hi
    linarith

/-- **The sampling bound** for the Hausdorff estimator of a set `S` carrying a probability measure
`μ` that is `(a, b)`-standard on `S`: for `ε > 0` and `n` independent draws,
`P(d_H({X₁, …, Xₙ}, S) > ε) ≤ max(1, 4^b / (a ε^b)) · exp(-n min(1, a ε^b / 2^b))`. No sign
condition on `a` or `b` is needed. -/
theorem measure_hausdorffDist_gt_le (hμS : μ Sᶜ = 0)
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ μ) {X | ε < hausdorffDist (range X) S} ≤
      ENNReal.ofReal (max 1 (4 ^ b / (a * ε ^ b)) *
        Real.exp (-(n * min 1 (a * ε ^ b / 2 ^ b)))) := by
  rcases le_or_gt a 0 with ha | ha
  · -- For `a ≤ 0` the right side is at least `1`.
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg ?_))))
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)) (by positivity))
  obtain ⟨T, hTS, hTc, hcov⟩ := exists_finset_net hstd ha (by positivity : 0 < ε / 4)
  set m := min 1 (a * ε ^ b / 2 ^ b)
  have h24 : 2 * (ε / 4) = ε / 2 := by ring
  have hsub := setOf_lt_hausdorffDist_subset hε.le (fun x hx ↦ h24 ▸ hcov x hx) n
  -- Each net ball of radius `ε / 2` has mass at least `m`.
  have hm (p) (hp : p ∈ T) : ENNReal.ofReal m ≤ μ (closedBall p (ε / 2)) := by
    simpa only [m, Real.div_rpow hε.le zero_le_two, mul_div_assoc] using
      hstd p (hTS hp) (ε / 2) (by positivity)
  -- The net has at most `max(1, 4^b / (a ε^b))` points.
  have hcard : (T.card : ℝ) ≤ max 1 (4 ^ b / (a * ε ^ b)) := by
    rw [← one_div_min_one_mul_div_four_rpow ha hε, le_div_iff₀ (lt_min one_pos (by positivity))]
    simpa only [h24] using hTc
  calc Measure.pi (fun _ : Fin n ↦ μ) {X | ε < hausdorffDist (range X) S}
      ≤ Measure.pi (fun _ : Fin n ↦ μ) (⋃ i, (fun X : Fin n → E ↦ X i) ⁻¹' Sᶜ) +
          ∑ p ∈ T, Measure.pi (fun _ : Fin n ↦ μ) (Set.pi univ fun _ ↦ (closedBall p (ε / 2))ᶜ) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le T _)))
    _ ≤ ∑ _p ∈ T, ENNReal.ofReal (Real.exp (-(n * m))) := by
        rw [measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null _ hμS, zero_add]
        exact Finset.sum_le_sum fun p hp ↦ by
          simpa only [Fintype.card_fin] using
            measure_pi_univ_pi_compl_le_exp_neg (ι := Fin n)
              measurableSet_closedBall.nullMeasurableSet (hm p hp)
    _ ≤ ENNReal.ofReal (max 1 (4 ^ b / (a * ε ^ b)) * Real.exp (-(n * m))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left (ENNReal.ofReal_natCast _ ▸ ENNReal.ofReal_le_ofReal hcard) _

/-- At the level `ε = 2 (u/a)^{1/b}` the two quantities of the sampling bound are `a ε^b / 2^b = u`
and `4^b / (a ε^b) = 2^b / u`. -/
private theorem sampling_bound_level_eq (ha : 0 < a) (hb : b ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    a * (2 * (u / a) ^ b⁻¹) ^ b / 2 ^ b = u ∧
      4 ^ b / (a * (2 * (u / a) ^ b⁻¹) ^ b) = 2 ^ b / u := by
  have hεb : a * (2 * (u / a) ^ b⁻¹) ^ b = 2 ^ b * u := by
    rw [Real.mul_rpow zero_le_two (by positivity), Real.rpow_inv_rpow (by positivity) hb]
    field_simp
  rw [hεb]
  refine ⟨mul_div_cancel_left₀ u (by positivity), ?_⟩
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two,
    mul_div_mul_left _ _ (by positivity)]

/-- The real inequality behind the rate: with `a ε^b / 2^b = c t` for `t = log n / n` and
`c = 1 + 1/b`, the sampling bound gives `ε + D · max(1, 4^b / (a ε^b)) e^{-n c t} ≤ C t^{1/b}`. -/
private theorem add_mul_sampling_bound_le {c L D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c = 1 + b⁻¹) (hD : 0 ≤ D) {n : ℕ} (hn : 2 ≤ n) (hL : L = Real.log n)
    (hct : c * (L / n) ≤ 1) {ε : ℝ} (hε : ε = 2 * (c * (L / n) / a) ^ b⁻¹) :
    ε + D * (max 1 (4 ^ b / (a * ε ^ b)) * Real.exp (-(n * min 1 (a * ε ^ b / 2 ^ b)))) ≤
      (2 * (c / a) ^ b⁻¹ + D * (1 + 2 ^ b / (c * Real.log 2)) * (Real.log 2)⁻¹ ^ b⁻¹) *
          (L / n) ^ b⁻¹ := by
  have hc0 : 0 < c := by rw [hc]; positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2 : Real.log 2 ≤ L := hL ▸ Real.log_le_log two_pos (by exact_mod_cast hn)
  have hL0 : 0 < L := hl2.trans_le hL2
  have ht : 0 < L / n := div_pos hL0 hn0
  obtain ⟨hm, h4⟩ := hε ▸ sampling_bound_level_eq ha hb.ne' (by positivity : 0 ≤ c * (L / n))
  have hexp : Real.exp (-(n * (c * (L / n)))) = (n : ℝ)⁻¹ * ((n : ℝ) ^ b⁻¹)⁻¹ := by
    rw [show n * (c * (L / n)) = L + L * b⁻¹ by rw [hc]; field_simp, neg_add,
      Real.exp_add, Real.exp_neg, Real.exp_neg, hL, Real.exp_log hn0,
      ← Real.rpow_def_of_pos hn0]
  have htb : (L / n) ^ b⁻¹ = L ^ b⁻¹ * ((n : ℝ) ^ b⁻¹)⁻¹ := by
    rw [Real.div_rpow hL0.le hn0.le, div_eq_mul_inv]
  have hεt : ε = 2 * (c / a) ^ b⁻¹ * (L / n) ^ b⁻¹ := by
    rw [hε, mul_div_right_comm, Real.mul_rpow (by positivity) ht.le, mul_assoc]
  rw [hm, h4, min_eq_right hct, hexp, hεt, add_mul]
  refine add_le_add le_rfl ?_
  -- The tail term.
  have hy : 0 < ((n : ℝ) ^ b⁻¹)⁻¹ := by positivity
  have hmax : max 1 (2 ^ b / (c * (L / n))) * (n : ℝ)⁻¹ ≤ 1 + 2 ^ b / (c * Real.log 2) := by
    calc max 1 (2 ^ b / (c * (L / n))) * (n : ℝ)⁻¹
        ≤ (1 + 2 ^ b / (c * (L / n))) * (n : ℝ)⁻¹ := by
          gcongr
          exact max_le (le_add_of_nonneg_right (by positivity))
            (le_add_of_nonneg_left zero_le_one)
      _ = (n : ℝ)⁻¹ + 2 ^ b / (c * L) := by field_simp
      _ ≤ 1 + 2 ^ b / (c * Real.log 2) := by
          gcongr
          exact inv_le_one_of_one_le₀ hn1
  have hlog : (1 : ℝ) ≤ (Real.log 2)⁻¹ ^ b⁻¹ * L ^ b⁻¹ := by
    rw [← Real.mul_rpow (by positivity) hL0.le]
    exact Real.one_le_rpow (by rw [inv_mul_eq_div, one_le_div hl2]; exact hL2) (by positivity)
  calc D * (max 1 (2 ^ b / (c * (L / n))) * ((n : ℝ)⁻¹ * ((n : ℝ) ^ b⁻¹)⁻¹))
      = D * (max 1 (2 ^ b / (c * (L / n))) * (n : ℝ)⁻¹) * ((n : ℝ) ^ b⁻¹)⁻¹ := by ring
    _ ≤ D * (1 + 2 ^ b / (c * Real.log 2)) *
          ((Real.log 2)⁻¹ ^ b⁻¹ * L ^ b⁻¹ * ((n : ℝ) ^ b⁻¹)⁻¹) := by
        gcongr
        exact le_mul_of_one_le_left hy.le hlog
    _ = _ := by rw [htb]; ring

/-- The constant of the rate: `2 (c/a)^{1/b} + D (1 + 2^b / (c log 2)) (log 2)^{-1/b} + D c^{1/b}`
with `c = 1 + 1/b` and `D = 2 a^{-1/b}`. -/
private noncomputable def rateConst (a b : ℝ) : ℝ :=
  2 * ((1 + b⁻¹) / a) ^ b⁻¹ + 2 * (a⁻¹) ^ b⁻¹ * (1 + 2 ^ b / ((1 + b⁻¹) * Real.log 2)) *
    (Real.log 2)⁻¹ ^ b⁻¹ + 2 * (a⁻¹) ^ b⁻¹ * (1 + b⁻¹) ^ b⁻¹

private theorem rateConst_pos (ha : 0 < a) (hb : 0 < b) : 0 < rateConst a b := by
  have := Real.log_pos one_lt_two
  rw [rateConst]
  positivity

/-- Almost surely the Hausdorff distance of the sample to `S` is at most `2 a^{-1/b}`: the balls
of radius `a^{-1/b}` about the points of `S` have mass `1`, so almost surely the sample lies in all
the balls of this radius about the points of a finite `a^{-1/b}`-net of `S`. -/
private theorem ae_hausdorffDist_le
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∀ᵐ X ∂Measure.pi (fun _ : Fin n ↦ μ), hausdorffDist (range X) S ≤ 2 * (a⁻¹) ^ b⁻¹ := by
  set r := (a⁻¹) ^ b⁻¹
  have hr : 0 < r := by positivity
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · exact ae_of_all _ fun X ↦ by simp [range_eq_empty, hr.le]
  obtain ⟨T, hTS, -, hcov⟩ := exists_finset_net hstd ha (half_pos hr)
  have hone (p) (hp : p ∈ S) : ∀ᵐ x ∂μ, x ∈ closedBall p r := by
    refine (prob_compl_eq_zero_iff measurableSet_closedBall).2 (le_antisymm prob_le_one ?_)
    have h := hstd p hp r hr
    rwa [Real.rpow_inv_rpow (inv_nonneg.2 ha.le) hb.ne', mul_inv_cancel₀ ha.ne', min_self,
      ENNReal.ofReal_one] at h
  have hae : ∀ᵐ X ∂Measure.pi (fun _ : Fin n ↦ μ), ∀ i, ∀ p ∈ T, X i ∈ closedBall p r :=
    Measure.ae_pi_of_ae fun _ ↦ (ae_ball_iff T.countable_toSet).2 fun p hp ↦ hone p (hTS hp)
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ae_of_all _ fun X ↦ by simp [hr.le]
  obtain ⟨p₀, hp₀, -⟩ := hcov s₀ hs₀
  refine hae.mono fun X hX ↦ hausdorffDist_le_of_mem_dist (by positivity) ?_ fun s hs ↦ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨p₀, hTS hp₀, (mem_closedBall.1 (hX i p₀ hp₀)).trans (by linarith)⟩
  · obtain ⟨p, hp, hsp⟩ := hcov s hs
    refine ⟨X i₀, mem_range_self _, (dist_triangle s p (X i₀)).trans ?_⟩
    linarith [mem_closedBall'.1 (hX i₀ p hp)]

/-- Splitting the expectation at a level `ε > 0`:
`E d_H ≤ ε + 2 a^{-1/b} · P(d_H > ε)`, with the sampling bound for the probability. -/
private theorem lintegral_hausdorffDist_le_add (hμS : μ Sᶜ = 0)
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) (hb : 0 < b) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ X, ENNReal.ofReal (hausdorffDist (range X) S) ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal (ε + 2 * (a⁻¹) ^ b⁻¹ * (max 1 (4 ^ b / (a * ε ^ b)) *
        Real.exp (-(n * min 1 (a * ε ^ b / 2 ^ b))))) := by
  set D := 2 * (a⁻¹) ^ b⁻¹
  have hD0 : 0 ≤ D := by positivity
  calc ∫⁻ X, ENNReal.ofReal (hausdorffDist (range X) S) ∂Measure.pi (fun _ : Fin n ↦ μ)
      ≤ ∫⁻ X, ENNReal.ofReal ε + {X : Fin n → E | ε < hausdorffDist (range X) S}.indicator
          (fun _ ↦ ENNReal.ofReal D) X ∂Measure.pi (fun _ : Fin n ↦ μ) := by
        refine lintegral_mono_ae ((ae_hausdorffDist_le hstd ha hb n).mono fun X hX ↦ ?_)
        by_cases hXε : ε < hausdorffDist (range X) S
        · rw [indicator_of_mem hXε]
          exact (ENNReal.ofReal_le_ofReal hX).trans le_add_self
        · rw [indicator_of_notMem hXε, add_zero]
          exact ENNReal.ofReal_le_ofReal (not_lt.1 hXε)
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal D * ENNReal.ofReal
          (max 1 (4 ^ b / (a * ε ^ b)) * Real.exp (-(n * min 1 (a * ε ^ b / 2 ^ b)))) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        refine add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans ?_)
        gcongr
        exact measure_hausdorffDist_gt_le hμS hstd hε n
    _ = _ := by rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_add hε.le (by positivity)]

/-- The rate with the explicit constant `rateConst a b`. -/
private theorem lintegral_hausdorffDist_le_rateConst (hμS : μ Sᶜ = 0)
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ X, ENNReal.ofReal (hausdorffDist (range X) S) ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal (rateConst a b * (Real.log n / n) ^ b⁻¹) := by
  set D := 2 * (a⁻¹) ^ b⁻¹
  set c := 1 + b⁻¹ with hc
  set t := Real.log n / n
  have hD0 : 0 ≤ D := by positivity
  have hc0 : 0 < c := by positivity
  have ht0 : 0 < t := div_pos (Real.log_pos (by exact_mod_cast hn)) (by positivity)
  have hC : rateConst a b = 2 * (c / a) ^ b⁻¹ +
      D * (1 + 2 ^ b / (c * Real.log 2)) * (Real.log 2)⁻¹ ^ b⁻¹ + D * c ^ b⁻¹ := by
    rw [rateConst]
  rcases le_or_gt (c * t) 1 with hct | hct
  · -- For `c t ≤ 1`, split at the level `ε` with `a ε^b / 2^b = c t`.
    set ε := 2 * (c * t / a) ^ b⁻¹ with hε
    have hε0 : 0 < ε := by positivity
    refine (lintegral_hausdorffDist_le_add hμS hstd ha hb n hε0).trans
      (ENNReal.ofReal_le_ofReal ((add_mul_sampling_bound_le ha hb hc hD0 hn rfl hct hε).trans ?_))
    rw [hC, add_mul _ (D * c ^ b⁻¹)]
    exact le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ D * c ^ b⁻¹ * t ^ b⁻¹)
  · -- For `c t > 1` the bound `D` already suffices.
    calc ∫⁻ X, ENNReal.ofReal (hausdorffDist (range X) S) ∂Measure.pi (fun _ : Fin n ↦ μ)
        ≤ ∫⁻ _, ENNReal.ofReal D ∂Measure.pi (fun _ : Fin n ↦ μ) :=
          lintegral_mono_ae ((ae_hausdorffDist_le hstd ha hb n).mono fun _ hX ↦
            ENNReal.ofReal_le_ofReal hX)
      _ = ENNReal.ofReal D := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (rateConst a b * t ^ b⁻¹) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ c ^ b⁻¹ * t ^ b⁻¹ := by
            rw [← Real.mul_rpow hc0.le ht0.le]
            exact Real.one_le_rpow hct.le (by positivity)
          rw [hC, add_mul _ (D * c ^ b⁻¹)]
          refine le_add_of_nonneg_of_le (by positivity) ?_
          rw [mul_assoc]
          exact le_mul_of_one_le_right hD0 h1

/-- **The rate of the Hausdorff estimator**: for `a, b > 0` there is `C > 0` with
`E d_H({X₁, …, Xₙ}, S) ≤ C (log n / n)^{1/b}` for every probability measure carried by a set `S`
and `(a, b)`-standard on it, and every `n ≥ 2`. The expectation is the lower Lebesgue integral. -/
theorem lintegral_hausdorffDist_le (ha : 0 < a) (hb : 0 < b) :
    ∃ C > 0, ∀ (E : Type u) [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
      (μ : Measure E) [IsProbabilityMeasure μ] (S : Set E), μ Sᶜ = 0 →
      (∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r)) →
      ∀ n : ℕ, 2 ≤ n →
        ∫⁻ X, ENNReal.ofReal (hausdorffDist (range X) S) ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
          ENNReal.ofReal (C * (Real.log n / n) ^ (1 / b)) :=
  ⟨rateConst a b, rateConst_pos ha hb, fun _ _ _ _ _ _ _ hμS hstd _ hn ↦ by
    simpa only [one_div] using lintegral_hausdorffDist_le_rateConst hμS hstd ha hb hn⟩

/-- The rate `log (n + 1) / n` is positive for `n ≠ 0`. -/
private theorem log_add_one_div_pos {n : ℕ} (hn : n ≠ 0) : 0 < Real.log (n + 1) / n := by
  have hn0 : (0 : ℝ) < n := by positivity
  exact div_pos (Real.log_pos (by linarith)) hn0

/-- At the level `ε = 2 (2/a)^{1/b} (log (n + 1) / n)^{1/b}` the sampling bound is at most
`(1 + 2^b) / (n + 1)`. -/
private theorem max_mul_exp_sampling_bound_le (ha : 0 < a) (hb : b ≠ 0) (n : ℕ) {ε : ℝ}
    (hε : ε = 2 * (2 * (Real.log (n + 1) / n) / a) ^ b⁻¹) :
    max 1 (4 ^ b / (a * ε ^ b)) * Real.exp (-(n * min 1 (a * ε ^ b / 2 ^ b))) ≤
      (1 + 2 ^ b) * (1 / ((n : ℝ) + 1)) := by
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  set u := 2 * (Real.log (n + 1) / n) with hu
  have hu0 : 0 ≤ u := by positivity
  obtain ⟨hm, h4⟩ := hε ▸ sampling_bound_level_eq ha hb hu0
  have hmax : max 1 (2 ^ b / u) ≤ 1 + 2 ^ b * u⁻¹ :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)
  rw [hm, h4]
  rcases le_or_gt u 1 with hu1 | hu1
  · -- The exponential is `(n + 1)⁻²`, and `1 / u ≤ n + 1`.
    have hexp : Real.exp (-(n * u)) = (1 / ((n : ℝ) + 1)) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      rw [show (n : ℝ) * u = (2 : ℕ) * Real.log (n + 1) by rw [hu]; push_cast; field_simp,
        ← mul_neg, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hinv : u⁻¹ ≤ n + 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hu]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      have hL2 : 1 / 2 ≤ Real.log (n + 1) := by
        have h2 : 1 / 2 ≤ Real.log 2 := by
          simpa [← one_div, sub_half] using Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
        exact h2.trans (Real.log_le_log two_pos (by linarith))
      rw [inv_le_comm₀ (by positivity) (by positivity), ← one_div, hu, ← mul_div_assoc]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
    rw [min_eq_right hu1, hexp, pow_two, ← mul_assoc]
    gcongr
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    calc max 1 (2 ^ b / u) ≤ 1 + 2 ^ b * (n + 1) := hmax.trans (by gcongr)
      _ ≤ (1 + 2 ^ b) * (n + 1) := by linarith [n.cast_nonneg (α := ℝ)]
  · rw [min_eq_left hu1.le, mul_one, Real.exp_neg, ← one_div]
    gcongr
    · exact hmax.trans (add_le_add_right (mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ hu1.le)) 1)
    · exact Real.add_one_le_exp _

/-- If a probability measure `μ` carried by `S` gives every open ball of radius `r < r₀` about a
point of `S` mass at least `c r^b`, where `c, r₀ > 0`, then it is `(a, b)`-standard on `S`, at every
radius, for some `a > 0`. -/
theorem exists_pos_forall_min_one_le_measure_closedBall (hμS : μ Sᶜ = 0) {c r₀ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀)
    (hball : ∀ x ∈ S, ∀ r ∈ Ioo 0 r₀, ENNReal.ofReal (c * r ^ b) ≤ μ (ball x r)) :
    ∃ a > 0, ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r) := by
  have hbdd : Bornology.IsBounded S := by
    lift r₀ to ℝ≥0 using hr₀.le
    obtain ⟨T, -, hcov, -⟩ := exists_finset_isCover_pairwiseDisjoint_closedBall
      (μ := μ) (A := S) (ε := r₀) (m := ENNReal.ofReal (c * (r₀ / 2 : ℝ) ^ b))
      (fun x hx ↦ (hball x hx _ ⟨half_pos hr₀, half_lt_self hr₀⟩).trans
        (measure_mono ball_subset_closedBall))
      (ENNReal.ofReal_pos.2 (by positivity)).ne' (measure_ne_top _ _)
    exact ((Bornology.isBounded_biUnion_finset T).2 fun _ _ ↦ isBounded_closedBall).subset
      hcov.subset_iUnion_closedBall
  set R := max r₀ (diam S)
  have hR : 0 < R := hr₀.trans_le (le_max_left _ _)
  refine ⟨c * (r₀ / 2 / R) ^ b, by positivity, fun x hx r hr ↦ ?_⟩
  rcases le_or_gt r R with hrR | hRr
  · -- The ball of radius `r r₀ / (2 R)`, at most `r` and less than `r₀`, has enough mass.
    have hle : r₀ / 2 / R * r ≤ r := by
      refine mul_le_of_le_one_left hr.le ((div_le_one hR).2 ?_)
      linarith [le_max_left r₀ (diam S)]
    have hlt : r₀ / 2 / R * r < r₀ := by
      calc r₀ / 2 / R * r ≤ r₀ / 2 / R * R := by gcongr
        _ = r₀ / 2 := div_mul_cancel₀ _ hR.ne'
        _ < r₀ := half_lt_self hr₀
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by positivity) hr.le]
    exact (hball x hx _ ⟨by positivity, hlt⟩).trans
      (measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hle)))
  · have hS : S ⊆ closedBall x r := fun y hy ↦
      (dist_le_diam_of_mem hbdd hy hx).trans ((le_max_right _ _).trans hRr.le)
    have hone : μ (closedBall x r) = 1 := (prob_compl_eq_zero_iff measurableSet_closedBall).1
      (measure_mono_null (compl_subset_compl.2 hS) hμS)
    rw [hone]
    exact ENNReal.ofReal_le_one.2 (min_le_left _ _)

section Sequence

open Filter ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E}

omit [PseudoMetricSpace E] [OpensMeasurableSpace E] [IsProbabilityMeasure μ] in
/-- The common law of a sequence of independent random variables is a probability measure. -/
private theorem isProbabilityMeasure_of_iIndepFun (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) : IsProbabilityMeasure μ :=
  have := hindep.isProbabilityMeasure
  (hX 0).isProbabilityMeasure_iff.1 this

omit [IsProbabilityMeasure μ]

/-- The sampling bound for the first `n` terms of an i.i.d. sequence with law `μ`. -/
private theorem measure_hausdorffDist_range_gt_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (hμS : μ Sᶜ = 0)
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    P {ω | ε < hausdorffDist (range fun i : Fin n ↦ X i ω) S} ≤
      ENNReal.ofReal (max 1 (4 ^ b / (a * ε ^ b)) *
        Real.exp (-(n * min 1 (a * ε ^ b / 2 ^ b)))) := by
  have := isProbabilityMeasure_of_iIndepFun hindep hX
  have hlaw := (hindep.precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦ hX i
  refine le_trans ?_ (measure_hausdorffDist_gt_le hμS hstd hε n)
  rw [← hlaw.map_eq]
  exact Measure.le_map_apply hlaw.aemeasurable {Y | ε < hausdorffDist (range Y) S}

/-- For every real exponent `b`, with probability tending to `1` the first `n` terms of an i.i.d.
sequence whose law is `(a, b)`-standard on `S` are within Hausdorff distance `1` of `S`. -/
private theorem tendsto_measure_hausdorffDist_gt_one (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (hμS : μ Sᶜ = 0)
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ P {ω | 1 < hausdorffDist (range fun i : Fin n ↦ X i ω) S})
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n * min 1 (a * 1 ^ b / 2 ^ b)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (lt_min one_pos (by positivity)))
  have hlim := ENNReal.tendsto_ofReal (hexp.const_mul (max 1 (4 ^ b / (a * 1 ^ b))))
  rw [mul_zero, ENNReal.ofReal_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ measure_hausdorffDist_range_gt_le hindep hX hμS hstd one_pos n

/-- **The rate of the Hausdorff estimator, in probability.** Let `X 0, X 1, …` be independent with
common law `μ`, carried by a set `S` and `(a, b)`-standard on it, where `a > 0`. Then with
probability tending to `1` the Hausdorff distance of `{X 0, …, X (n - 1)}` to `S` is at most
`2 (2/a)^{1/b} (log (n + 1) / n)^{1/b}`. For `b > 0` this level tends to `0`; for `b ≤ 0` it is
eventually at least `2`. -/
theorem tendsto_measure_hausdorffDist_gt (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (hμS : μ Sᶜ = 0)
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ P {ω | 2 * (2 / a) ^ (1 / b) * (Real.log (n + 1) / n) ^ (1 / b) <
      hausdorffDist (range fun i : Fin n ↦ X i ω) S}) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n + 1) / n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_log_add_one_div_atTop.comp tendsto_natCast_atTop_atTop).const_mul 2
  have hlevel {n : ℕ} (hn : n ≠ 0) :
      2 * (2 / a) ^ (1 / b) * (Real.log (n + 1) / n) ^ (1 / b) =
        2 * (2 * (Real.log (n + 1) / n) / a) ^ b⁻¹ := by
    rw [one_div, mul_assoc, ← Real.mul_rpow (by positivity) (log_add_one_div_pos hn).le,
      mul_div_right_comm]
  rcases le_or_gt b 0 with hb | hb
  · -- For `b ≤ 0` the level is eventually at least `1`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_measure_hausdorffDist_gt_one hindep hX hμS hstd ha) (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hlog.eventually_le_const ha, eventually_ne_atTop 0] with n hn hn0
    have hone : 1 ≤ (2 * (Real.log (n + 1) / n) / a) ^ b⁻¹ :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (div_pos (mul_pos two_pos (log_add_one_div_pos hn0)) ha)
        ((div_le_one ha).2 hn) (inv_nonpos.2 hb)
    have hle : 1 ≤ 2 * (2 / a) ^ (1 / b) * (Real.log (n + 1) / n) ^ (1 / b) := by
      rw [hlevel hn0]
      linarith
    exact measure_mono fun ω ↦ hle.trans_lt
  · have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        ((1 + 2 ^ b) * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + (2 : ℝ) ^ b))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn0
    have := log_add_one_div_pos hn0
    exact (measure_hausdorffDist_range_gt_le hindep hX hμS hstd (by positivity) n).trans
      (ENNReal.ofReal_le_ofReal (max_mul_exp_sampling_bound_le ha hb.ne' n (hlevel hn0)))

/-- **Hausdorff estimation of a support under a local small-ball bound.** Let `X 0, X 1, …` be
independent with common law `μ`, carried by a set `S`, and suppose that `μ (ball x r) ≥ c r^d` for
every `x ∈ S` and `0 < r < r₀`, where `c, r₀ > 0`. Then the Hausdorff distance of
`{X 0, …, X (n - 1)}` to `S`, divided by `(log (n + 1) / n)^{1/d}`, is bounded in probability. -/
theorem isBoundedInProbabilityAlong_hausdorffDist (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (hμS : μ Sᶜ = 0) {c d r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hball : ∀ x ∈ S, ∀ r ∈ Ioo 0 r₀, ENNReal.ofReal (c * r ^ d) ≤ μ (ball x r)) :
    IsBoundedInProbabilityAlong (fun _ ↦ P) (fun (n : ℕ) ω ↦
      hausdorffDist (range fun i : Fin n ↦ X i ω) S / (Real.log (n + 1) / n) ^ (1 / d)) atTop := by
  have := isProbabilityMeasure_of_iIndepFun hindep hX
  obtain ⟨a, ha, hstd⟩ := exists_pos_forall_min_one_le_measure_closedBall hμS hc hr₀ hball
  refine isBoundedInProbabilityAlong_iff.2 fun ε hε ↦
    ⟨2 * (2 / a) ^ (1 / d), by positivity, ?_⟩
  filter_upwards [(tendsto_measure_hausdorffDist_gt hindep hX hμS hstd ha).eventually_le_const
    (ENNReal.ofReal_pos.2 hε), eventually_ne_atTop 0] with n hn hn0
  have hrate : 0 < (Real.log (n + 1) / n) ^ (1 / d) :=
    Real.rpow_pos_of_pos (log_add_one_div_pos hn0) _
  refine ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono fun ω hω ↦ ?_).trans hn)
  rwa [mem_ofPred_eq, Real.norm_of_nonneg (div_nonneg hausdorffDist_nonneg hrate.le),
    lt_div_iff₀ hrate] at hω

end Sequence

end TauCeti
