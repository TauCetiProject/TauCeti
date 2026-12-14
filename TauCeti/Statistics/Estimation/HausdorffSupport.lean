/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.HausdorffDistance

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
needed. Two points of `S` are within `2 a^{-1/b}` of each other, since the balls of radius
`a^{-1/b}` about them both have mass `1`; split the expectation at `ε_n` with
`a ε_n^b / 2^b = (1 + 1/b) log n / n` and apply the sampling bound.

Neither compactness nor closedness of `S` is used. For `a > 0`, standardness implies that `S` is
totally bounded. The sampling bound holds for every real `a` and `b` (for `a ≤ 0` the right side
is at least `1`).

## Main results

* `TauCeti.measure_hausdorffDist_gt_le`: the sampling bound.
* `TauCeti.lintegral_hausdorffDist_le`: the rate `C (log n / n)^{1/b}`.

## References

* F. Chazal, M. Glisse, C. Labruère and B. Michel, *Convergence rates for persistence diagram
  estimation in topological data analysis*, J. Mach. Learn. Res. **16** (2015), 3603–3635.
-/

public section

open MeasureTheory Metric Set

namespace TauCeti

universe u

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

/-- A set of mass at least `m ∈ [0, 1]` is missed by `n` independent draws with probability at
most `exp(-n m)`. -/
private theorem measure_compl_pow_le {s : Set E} (hs : MeasurableSet s) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) (h : ENNReal.ofReal m ≤ μ s) (n : ℕ) :
    μ sᶜ ^ n ≤ ENNReal.ofReal (Real.exp (-(n * m))) := by
  have hle : μ sᶜ ≤ ENNReal.ofReal (1 - m) := by
    rw [prob_compl_eq_one_sub hs, ENNReal.ofReal_sub _ hm0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h 1
  calc μ sᶜ ^ n ≤ ENNReal.ofReal (1 - m) ^ n := pow_le_pow_left hle n
    _ = ENNReal.ofReal ((1 - m) ^ n) := (ENNReal.ofReal_pow (sub_nonneg.2 hm1) n).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(n * m))) := by
      rw [neg_mul_eq_mul_neg, Real.exp_natCast_mul]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (sub_nonneg.2 hm1) (Real.one_sub_le_exp_neg m) n)

variable [PseudoMetricSpace E] [OpensMeasurableSpace E] {S : Set E} {a b : ℝ}

/-- For an `(a, b)`-standard law on `S` and `r > 0`, any finite subset `T` of `S` whose points
are more than `2 r` apart satisfies `T.card * min 1 (a * r ^ b) ≤ 1`. -/
private theorem card_mul_min_le_one
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    {r : ℝ} (hr : 0 < r) {T : Finset E} (hTS : ↑T ⊆ S)
    (hT : (T : Set E).Pairwise fun x y ↦ 2 * r < dist x y) :
    T.card * min 1 (a * r ^ b) ≤ 1 := by
  refine ENNReal.ofReal_le_one.1 ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
    ← Finset.sum_const]
  calc ∑ _p ∈ T, ENNReal.ofReal (min 1 (a * r ^ b))
      ≤ ∑ p ∈ T, μ (closedBall p r) := Finset.sum_le_sum fun p hp ↦ hstd p (hTS hp) r hr
    _ = μ (⋃ p ∈ T, closedBall p r) := (measure_biUnion_finset
        (fun p hp q hq hpq ↦ closedBall_disjoint_closedBall (by linarith [hT hp hq hpq]))
        fun _ _ ↦ measurableSet_closedBall).symm
    _ ≤ 1 := prob_le_one

/-- For a law that is `(a, b)`-standard on `S` with `a > 0` and every `r > 0`, the set `S` has a
finite `2 r`-net inside `S` with at most `1 / min(1, a r^b)` points: a maximal `2 r`-separated
subset. -/
private theorem exists_finset_net
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset E, ↑T ⊆ S ∧ T.card * min 1 (a * r ^ b) ≤ 1 ∧
      ∀ x ∈ S, ∃ p ∈ T, dist x p ≤ 2 * r := by
  classical
  have hc : 0 < min 1 (a * r ^ b) := lt_min one_pos (mul_pos ha (Real.rpow_pos_of_pos hr b))
  -- The separated subsets of `S` with `n` points.
  let P (n : ℕ) : Prop := ∃ T : Finset E, ↑T ⊆ S ∧
    (T : Set E).Pairwise (fun x y ↦ 2 * r < dist x y) ∧ T.card = n
  have hbound {n : ℕ} (hn : P n) : n ≤ ⌊1 / min 1 (a * r ^ b)⌋₊ := by
    obtain ⟨T, hTS, hT, rfl⟩ := hn
    exact Nat.le_floor ((le_div_iff₀ hc).2 (card_mul_min_le_one hstd hr hTS hT))
  obtain ⟨T, hTS, hT, hcard⟩ : P (Nat.findGreatest P ⌊1 / min 1 (a * r ^ b)⌋₊) :=
    Nat.findGreatest_spec (Nat.zero_le _) ⟨∅, by simp, by simp, rfl⟩
  refine ⟨T, hTS, card_mul_min_le_one hstd hr hTS hT, fun x hx ↦ ?_⟩
  by_contra! hfar
  -- Adding a far point gives a larger separated subset.
  have hxT : x ∉ T := fun hxT ↦ (hfar x hxT).not_ge (by simp [hr.le])
  have hP : P (T.card + 1) := by
    refine ⟨insert x T, ?_, ?_, Finset.card_insert_of_notMem hxT⟩
    · rw [Finset.coe_insert]
      exact insert_subset hx hTS
    · rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hT, fun y hy _ ↦ ⟨hfar y hy, dist_comm x y ▸ hfar y hy⟩⟩
  exact Nat.findGreatest_is_greatest (by omega) (hcard ▸ hbound hP) (hcard ▸ hP)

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
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  -- The net has at most `max(1, 4^b / (a ε^b))` points.
  have hcard : (T.card : ℝ) ≤ max 1 (4 ^ b / (a * ε ^ b)) := by
    rw [← one_div_min_one_mul_div_four_rpow ha hε, le_div_iff₀ (lt_min one_pos (by positivity))]
    simpa only [h24] using hTc
  calc Measure.pi (fun _ : Fin n ↦ μ) {X | ε < hausdorffDist (range X) S}
      ≤ Measure.pi (fun _ : Fin n ↦ μ) (⋃ i, (fun X : Fin n → E ↦ X i) ⁻¹' Sᶜ) +
          ∑ p ∈ T, Measure.pi (fun _ : Fin n ↦ μ) (Set.pi univ fun _ ↦ (closedBall p (ε / 2))ᶜ) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le T _)))
    _ = ∑ p ∈ T, μ (closedBall p (ε / 2))ᶜ ^ n := by
        rw [measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null _ hμS, zero_add]
        simp only [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ _p ∈ T, ENNReal.ofReal (Real.exp (-(n * m))) := Finset.sum_le_sum fun p hp ↦
        measure_compl_pow_le measurableSet_closedBall hm0 (min_le_left _ _) (hm p hp) n
    _ ≤ ENNReal.ofReal (max 1 (4 ^ b / (a * ε ^ b)) * Real.exp (-(n * m))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left (ENNReal.ofReal_natCast _ ▸ ENNReal.ofReal_le_ofReal hcard) _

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
  -- `ε^b = 2^b c t / a`.
  have hεb : ε ^ b = 2 ^ b * (c * (L / n) / a) := by
    rw [hε, Real.mul_rpow zero_le_two (by positivity), Real.rpow_inv_rpow (by positivity) hb.ne']
  have hm : a * ε ^ b / 2 ^ b = c * (L / n) := by
    rw [hεb]; field_simp
  have h4 : 4 ^ b / (a * ε ^ b) = 2 ^ b / (c * (L / n)) := by
    rw [hεb, show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two]
    field_simp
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

/-- For a probability measure that is `(a, b)`-standard on `S` with `a, b > 0`, two points of `S`
are at distance at most `2 a^{-1/b}`: the balls of radius `a^{-1/b}` about them both have
mass `1`. -/
private theorem dist_le_of_standard
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) (hb : 0 < b) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ 2 * (a⁻¹) ^ b⁻¹ := by
  set r := (a⁻¹) ^ b⁻¹
  have hr : 0 < r := by positivity
  have hone (z) (hz : z ∈ S) : μ (closedBall z r) = 1 := by
    refine le_antisymm prob_le_one ?_
    have h := hstd z hz r hr
    rwa [Real.rpow_inv_rpow (inv_nonneg.2 ha.le) hb.ne', mul_inv_cancel₀ ha.ne', min_self,
      ENNReal.ofReal_one] at h
  by_contra! h
  have hdisj : Disjoint (closedBall x r) (closedBall y r) :=
    closedBall_disjoint_closedBall (by linarith)
  have h2 := measure_union hdisj measurableSet_closedBall (μ := μ)
  rw [hone x hx, hone y hy, one_add_one_eq_two] at h2
  exact absurd (h2 ▸ prob_le_one) (by norm_num)

/-- The constant of the rate: `2 (c/a)^{1/b} + D (1 + 2^b / (c log 2)) (log 2)^{-1/b} + D c^{1/b}`
with `c = 1 + 1/b` and `D = 2 a^{-1/b}`. -/
private noncomputable def rateConst (a b : ℝ) : ℝ :=
  2 * ((1 + b⁻¹) / a) ^ b⁻¹ + 2 * (a⁻¹) ^ b⁻¹ * (1 + 2 ^ b / ((1 + b⁻¹) * Real.log 2)) *
    (Real.log 2)⁻¹ ^ b⁻¹ + 2 * (a⁻¹) ^ b⁻¹ * (1 + b⁻¹) ^ b⁻¹

private theorem rateConst_pos (ha : 0 < a) (hb : 0 < b) : 0 < rateConst a b := by
  have := Real.log_pos one_lt_two
  rw [rateConst]
  positivity

/-- Almost surely the sample lies in `S`, and then its Hausdorff distance to `S` is at most
`2 a^{-1/b}`. -/
private theorem ae_hausdorffDist_le (hμS : μ Sᶜ = 0)
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ X ∂Measure.pi (fun _ : Fin n ↦ μ), hausdorffDist (range X) S ≤ 2 * (a⁻¹) ^ b⁻¹ := by
  have hD0 : 0 ≤ 2 * (a⁻¹) ^ b⁻¹ := by positivity
  have hae : ∀ᵐ X ∂Measure.pi (fun _ : Fin n ↦ μ), ∀ i, X i ∈ S := by
    rw [ae_all_iff]
    exact fun i ↦ measure_mono_null (fun X hX ↦ hX)
      (Measure.pi_eval_preimage_null (fun _ : Fin n ↦ μ) (i := i) hμS)
  refine hae.mono fun X hX ↦ hausdorffDist_le_of_mem_dist hD0 ?_ fun s hs ↦ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨X i, hX i, by simp [hD0]⟩
  · exact ⟨X ⟨0, by omega⟩, mem_range_self _, dist_le_of_standard hstd ha hb hs (hX _)⟩

/-- Splitting the expectation at a level `ε > 0`:
`E d_H ≤ ε + 2 a^{-1/b} · P(d_H > ε)`, with the sampling bound for the probability. -/
private theorem lintegral_hausdorffDist_le_add (hμS : μ Sᶜ = 0)
    (hstd : ∀ x ∈ S, ∀ r > 0, ENNReal.ofReal (min 1 (a * r ^ b)) ≤ μ (closedBall x r))
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ X, ENNReal.ofReal (hausdorffDist (range X) S) ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal (ε + 2 * (a⁻¹) ^ b⁻¹ * (max 1 (4 ^ b / (a * ε ^ b)) *
        Real.exp (-(n * min 1 (a * ε ^ b / 2 ^ b))))) := by
  set D := 2 * (a⁻¹) ^ b⁻¹
  have hD0 : 0 ≤ D := by positivity
  calc ∫⁻ X, ENNReal.ofReal (hausdorffDist (range X) S) ∂Measure.pi (fun _ : Fin n ↦ μ)
      ≤ ∫⁻ X, ENNReal.ofReal ε + {X : Fin n → E | ε < hausdorffDist (range X) S}.indicator
          (fun _ ↦ ENNReal.ofReal D) X ∂Measure.pi (fun _ : Fin n ↦ μ) := by
        refine lintegral_mono_ae ((ae_hausdorffDist_le hμS hstd ha hb hn).mono fun X hX ↦ ?_)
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
    refine (lintegral_hausdorffDist_le_add hμS hstd ha hb (by omega) hε0).trans
      (ENNReal.ofReal_le_ofReal ((add_mul_sampling_bound_le ha hb hc hD0 hn rfl hct hε).trans ?_))
    rw [hC, add_mul _ (D * c ^ b⁻¹)]
    exact le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ D * c ^ b⁻¹ * t ^ b⁻¹)
  · -- For `c t > 1` the bound `D` already suffices.
    calc ∫⁻ X, ENNReal.ofReal (hausdorffDist (range X) S) ∂Measure.pi (fun _ : Fin n ↦ μ)
        ≤ ∫⁻ _, ENNReal.ofReal D ∂Measure.pi (fun _ : Fin n ↦ μ) :=
          lintegral_mono_ae ((ae_hausdorffDist_le hμS hstd ha hb (by omega)).mono fun _ hX ↦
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

end TauCeti
