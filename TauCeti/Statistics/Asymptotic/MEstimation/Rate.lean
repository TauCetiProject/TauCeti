/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.MeasureTheory.Integral.OuterIntegral.LIntegral

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The rate of convergence of M-estimators

Let `Mₙ(ω, ·)` be random criterion functions on a pseudometric parameter space `Θ`, defined on
measure spaces `(Ω n, μ n)` that vary with `n`, and let `M` be a deterministic criterion with
`M(θ) - M(θ₀) ≤ -c d(θ, θ₀)²` for `d(θ, θ₀) < δ₀`. Suppose that the local modulus of the centred
criterion `Mₙ - M`, the supremum of `|(Mₙ - M)(θ) - (Mₙ - M)(θ₀)|` over the open ball of radius
`δ` about `θ₀`, has extended outer expectation `outerLIntegral` at most `C φₙ(δ) / √n` for
`n ≥ 1` and `0 < δ < δ₀`, where `δ ↦ φₙ(δ) / δ^a` is antitone on `(0, ∞)` for one `a < 2`, and
that `rₙ² φₙ(1 / rₙ) ≤ √n`. Then every estimator `θ̂ₙ` that maximizes `Mₙ` up to `Rₙ` with
`rₙ² Rₙ = O_P(1)` and converges to `θ₀` in probability satisfies `rₙ d(θ̂ₙ, θ₀) = O_P(1)`.

No measurability of `θ̂ₙ`, `Rₙ` or the suprema is assumed: probabilities of events are outer
measures, and the modulus is controlled through the outer Lebesgue integral, which is `∞` when the
modulus has no integrable measurable majorant.

## Main results

* `TauCeti.isBoundedInProbability_rate_mEstimator`: the rate theorem for M-estimators on varying
  finite measure spaces.

## Implementation notes

The proof is the peeling argument: the event `2^N < rₙ d(θ̂ₙ, θ₀)` is covered by the events
`rₙ² Rₙ > K`, `d(θ̂ₙ, θ₀) ≥ δ₀ / 2` and the dyadic shells `2^{k-1} ≤ rₙ d(θ̂ₙ, θ₀) < 2^k`,
`k > N`. On a shell the curvature and the near-maximality force the modulus at radius `2^k / rₙ`
to be at least `c 4^{k-1} / (2 rₙ²)`, so Markov's inequality for `outerLIntegral` bounds its
probability by a multiple of `(2^a / 4)^k`, and the shell probabilities sum to a tail of a
convergent geometric series.

The proof is adapted from B. Braams, `lean-CKSD`, `CKSD/Asymptotics/RatesOfConvergence.lean`
(`isBoundedInProbability_rate_mEstimator`, `exists_le_centredCriterionModulus_of_lt_mul_dist`,
`mul_le_of_antitoneOn_div_rpow`), <https://github.com/bjbraams/lean-CKSD>, which works on one
probability space with a fixed sequence of estimators.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 5.52,
  p. 75.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd edition,
  Springer, 2023, Theorem 3.2.5, p. 397.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

/-- Peeling step: if `t` lies beyond `2^N / r` and within `δ₀ / 2` of `θ₀`, where the criterion
`M` is quadratically separated, and `t` maximizes `f` up to `R ≤ K / r²` with `2K ≤ c 4^N`, then
for some `j` the radius `2^{j+N+1} / r` is below `δ₀` and the modulus of `f - M` at that radius is
at least `c 4^{j+N} / (2 r²)`. -/
private theorem exists_shell_le_iSup {Θ : Type*} [PseudoMetricSpace Θ] {M f : Θ → ℝ}
    {θ₀ t : Θ} {c r R K δ₀ : ℝ} {N : ℕ}
    (hcurv : M t - M θ₀ ≤ -c * dist t θ₀ ^ 2) (hopt : f θ₀ ≤ f t + R) (hRK : R ≤ K / r ^ 2)
    (hN : 2 * K ≤ c * 4 ^ N) (ht : (2 : ℝ) ^ N < r * dist t θ₀) (hδ₀ : 2 * dist t θ₀ < δ₀) :
    ∃ j : ℕ, (2 : ℝ) ^ (j + N + 1) / r < δ₀ ∧
      ENNReal.ofReal (c * 4 ^ (j + N) / (2 * r ^ 2)) ≤
        ⨆ θ : {θ // dist θ θ₀ < (2 : ℝ) ^ (j + N + 1) / r},
          ENNReal.ofReal |(f θ - M θ) - (f θ₀ - M θ₀)| := by
  set d := dist t θ₀
  have hr : 0 < r := by
    by_contra h
    nlinarith [dist_nonneg (x := t) (y := θ₀), pow_pos (two_pos (α := ℝ)) N, not_lt.1 h]
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (le_trans (one_le_pow₀ (by norm_num)) ht.le)
    (show (1 : ℝ) < 2 by norm_num)
  have hkN : N ≤ k := by
    by_contra hlt
    have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + N := ⟨k - N, by omega⟩
  have hdδ : d < (2 : ℝ) ^ (j + N + 1) / r := by
    rw [lt_div_iff₀ hr, mul_comm]
    exact hk2
  refine ⟨j, ?_, le_iSup_of_le ⟨t, hdδ⟩ (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [div_lt_iff₀ hr, pow_succ]
    nlinarith
  rcases le_or_gt c 0 with hc | hc
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity))
      (by positivity)).trans (abs_nonneg _)
  refine le_trans ?_ (le_abs_self _)
  have hd2 : c * (4 : ℝ) ^ (j + N) ≤ c * (r ^ 2 * d ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hk1 2
  have h4N : c * (4 : ℝ) ^ N ≤ c * 4 ^ (j + N) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hc.le
  have hK : K ≤ c * 4 ^ (j + N) / 2 := by linarith
  have hRK' : R ≤ c * 4 ^ (j + N) / (2 * r ^ 2) := by
    rw [← div_div]
    exact hRK.trans (div_le_div_of_nonneg_right hK (by positivity))
  have hcd : c * 4 ^ (j + N) / (2 * r ^ 2) ≤ c * d ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- Scaling step: if `δ ↦ φ(δ) / δ^a` is antitone on `(0, ∞)` and `r² φ(1/r) ≤ s`, then
`φ(2^{k+1} / r) ≤ (2^a)^{k+1} s / r²`. -/
private theorem le_of_antitoneOn_div_rpow {φ : ℝ → ℝ} {a r s : ℝ}
    (hφ : AntitoneOn (fun δ ↦ φ δ / δ ^ a) (Ioi 0)) (hr : 0 < r)
    (hrate : r ^ 2 * φ r⁻¹ ≤ s) (k : ℕ) :
    φ (2 ^ (k + 1) / r) ≤ (2 ^ a) ^ (k + 1) * (s / r ^ 2) := by
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have hδ : (2 : ℝ) ^ (k + 1) / r = 2 ^ (k + 1) * r⁻¹ := div_eq_mul_inv _ _
  have hpow : ((2 : ℝ) ^ (k + 1) / r) ^ a = (2 ^ a) ^ (k + 1) * r⁻¹ ^ a := by
    rw [hδ, Real.mul_rpow (by positivity) hr'.le, Real.rpow_pow_comm (by norm_num)]
  have hle : r⁻¹ ≤ (2 : ℝ) ^ (k + 1) / r := by
    rw [hδ]
    exact le_mul_of_one_le_left hr'.le (one_le_pow₀ (by norm_num))
  have hanti : φ (2 ^ (k + 1) / r) / ((2 : ℝ) ^ (k + 1) / r) ^ a ≤ φ r⁻¹ / r⁻¹ ^ a :=
    hφ hr' (hr'.trans_le hle) hle
  have hpos : 0 < r⁻¹ ^ a := Real.rpow_pos_of_pos hr' a
  rw [hpow, div_le_div_iff₀ (by positivity) hpos] at hanti
  have h1 : φ r⁻¹ ≤ s / r ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hrate
  calc φ (2 ^ (k + 1) / r) ≤ (2 ^ a) ^ (k + 1) * φ r⁻¹ :=
        le_of_mul_le_mul_right (hanti.trans_eq (by ring)) hpos
    _ ≤ (2 ^ a) ^ (k + 1) * (s / r ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The ratio `2^a / 4` of the geometric series of shell bounds is below `1` when `a < 2`. -/
private theorem two_rpow_div_four_lt_one {a : ℝ} (ha : a < 2) : (2 : ℝ) ^ a / 4 < 1 := by
  rw [div_lt_one (by norm_num)]
  calc (2 : ℝ) ^ a < 2 ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ha
    _ = 4 := by norm_num

/-- Shell bound: if the outer expectation of the modulus `Z δ` is at most `C φ(δ) / s` for
`0 < δ < δ₀`, then the outer probability that the radius `2^{k+1} / r` is below `δ₀` and the
modulus there reaches `c 4^k / (2 r²)` is at most `(2 · 2^a C / c) (2^a / 4)^k`. -/
private theorem measure_shell_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ℝ → Ω → ℝ≥0∞} {φ : ℝ → ℝ} {a C c r s δ₀ : ℝ}
    (hφ : AntitoneOn (fun δ ↦ φ δ / δ ^ a) (Ioi 0)) (hC : 0 ≤ C) (hc : 0 < c) (hr : 0 < r)
    (hs : 0 < s) (hrate : r ^ 2 * φ r⁻¹ ≤ s)
    (hmod : ∀ δ ∈ Ioo 0 δ₀, outerLIntegral μ (Z δ) ≤ ENNReal.ofReal (C * φ δ / s)) (k : ℕ) :
    μ {ω | (2 : ℝ) ^ (k + 1) / r < δ₀ ∧
        ENNReal.ofReal (c * 4 ^ k / (2 * r ^ 2)) ≤ Z (2 ^ (k + 1) / r) ω} ≤
      ENNReal.ofReal (2 * 2 ^ a * C / c * (2 ^ a / 4) ^ k) := by
  by_cases hδ : (2 : ℝ) ^ (k + 1) / r < δ₀
  swap
  · simp [hδ]
  have ht : 0 < c * 4 ^ k / (2 * r ^ 2) := by positivity
  rw [ofPred_and]
  refine (measure_mono inter_subset_right).trans <|
    (meas_ge_le_outerLIntegral_div μ _ (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top).trans <|
    (ENNReal.div_le_div_right (hmod _ ⟨by positivity, hδ⟩) _).trans <|
    ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hs]
  calc C * φ (2 ^ (k + 1) / r) ≤ C * ((2 ^ a) ^ (k + 1) * (s / r ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_of_antitoneOn_div_rpow hφ hr hrate k) hC
    _ = _ := by
        rw [div_pow, pow_succ]
        field_simp

/-- The rate bound for one sample size: the outer probability that `r d(θ̂, θ₀) > 2^N` is at most
the probabilities of `r² R > K` and of `d(θ̂, θ₀) ≥ η` plus the geometric tail
`(2 · 2^a C / c) (2^a / 4)^N / (1 - 2^a / 4)`. -/
private theorem measureReal_rate_le {Θ : Type*} [PseudoMetricSpace Θ] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Mn : Ω → Θ → ℝ} {M : Θ → ℝ}
    {θ₀ : Θ} {c δ₀ : ℝ} (hc : 0 < c)
    (hcurv : ∀ θ, dist θ θ₀ < δ₀ → M θ - M θ₀ ≤ -c * dist θ θ₀ ^ 2)
    {φ : ℝ → ℝ} {a C s : ℝ} (ha : a < 2) (hC : 0 ≤ C)
    (hφ : AntitoneOn (fun δ ↦ φ δ / δ ^ a) (Ioi 0)) (hs : 0 < s)
    (hmod : ∀ δ ∈ Ioo 0 δ₀, outerLIntegral μ (fun ω ↦ ⨆ θ : {θ // dist θ θ₀ < δ},
        ENNReal.ofReal |(Mn ω θ - M θ) - (Mn ω θ₀ - M θ₀)|) ≤ ENNReal.ofReal (C * φ δ / s))
    {r : ℝ} (hr : 0 < r) (hrate : r ^ 2 * φ r⁻¹ ≤ s) {θhat : Ω → Θ} {R : Ω → ℝ}
    (hmax : ∀ ω, Mn ω θ₀ ≤ Mn ω (θhat ω) + R ω) {K η : ℝ} (hη : 2 * η ≤ δ₀) {N : ℕ}
    (hN : 2 * K ≤ c * 4 ^ N) :
    μ.real {ω | 2 ^ N < ‖r * dist (θhat ω) θ₀‖} ≤
      μ.real {ω | K < ‖r ^ 2 * R ω‖} + μ.real {ω | η ≤ dist (θhat ω) θ₀} +
        2 * 2 ^ a * C / c * (2 ^ a / 4) ^ N / (1 - 2 ^ a / 4) := by
  set ρ : ℝ := 2 ^ a / 4
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := two_rpow_div_four_lt_one ha
  set b : ℝ := 2 * 2 ^ a * C / c
  set A : ℕ → Set Ω := fun k ↦ {ω | (2 : ℝ) ^ (k + 1) / r < δ₀ ∧
    ENNReal.ofReal (c * 4 ^ k / (2 * r ^ 2)) ≤ ⨆ θ : {θ // dist θ θ₀ < 2 ^ (k + 1) / r},
      ENNReal.ofReal |(Mn ω θ - M θ) - (Mn ω θ₀ - M θ₀)|}
  have hsub : {ω | 2 ^ N < ‖r * dist (θhat ω) θ₀‖} ⊆
      {ω | K < ‖r ^ 2 * R ω‖} ∪ {ω | η ≤ dist (θhat ω) θ₀} ∪ ⋃ j, A (j + N) := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_lt,
      not_le, Real.norm_eq_abs] at hcon hω
    obtain ⟨⟨hRK, hdη⟩, hA⟩ := hcon
    have hd0 : 0 ≤ dist (θhat ω) θ₀ := dist_nonneg
    rw [abs_of_nonneg (by positivity)] at hω
    have hRle : R ω ≤ K / r ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (le_abs_self _).trans hRK
    obtain ⟨j, hj⟩ := exists_shell_le_iSup (δ₀ := δ₀) (hcurv _ (by linarith)) (hmax ω)
      hRle hN hω (by linarith)
    exact hA j hj
  have hsum : HasSum (fun j : ℕ ↦ b * ρ ^ (j + N)) (b * ρ ^ N / (1 - ρ)) := by
    simp_rw [pow_add, div_eq_mul_inv, mul_comm (ρ ^ _) (ρ ^ N), ← mul_assoc]
    exact (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hU : μ.real (⋃ j, A (j + N)) ≤ b * ρ ^ N / (1 - ρ) := by
    refine ENNReal.toReal_le_of_le_ofReal (hsum.nonneg fun j ↦ by positivity) ?_
    calc μ (⋃ j, A (j + N)) ≤ ∑' j, μ (A (j + N)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (b * ρ ^ (j + N)) := tsum_le_tsum fun j ↦
          measure_shell_le hφ hC hc hr hs hrate hmod (j + N)
      _ = ENNReal.ofReal (b * ρ ^ N / (1 - ρ)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum.summable, hsum.tsum_eq]
  calc μ.real {ω | 2 ^ N < ‖r * dist (θhat ω) θ₀‖}
      ≤ μ.real ({ω | K < ‖r ^ 2 * R ω‖} ∪ {ω | η ≤ dist (θhat ω) θ₀} ∪ ⋃ j, A (j + N)) :=
        measureReal_mono hsub
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) hU)

/-- **The rate theorem for M-estimators.** Let the criterion `M` satisfy
`M(θ) - M(θ₀) ≤ -c d(θ, θ₀)²` for `d(θ, θ₀) < δ₀`, and let the outer expectation
`outerLIntegral` of the local modulus `sup_{d(θ, θ₀) < δ} |(Mₙ - M)(θ) - (Mₙ - M)(θ₀)|` be at
most `C φₙ(δ) / √n` for `n ≥ 1` and `0 < δ < δ₀`, where `C ≥ 0` and `δ ↦ φₙ(δ) / δ^a` is antitone
on `(0, ∞)` for one `a < 2`. If `rₙ ≥ 0` satisfies `rₙ² φₙ(rₙ⁻¹) ≤ √n` for `n ≥ 1`, and
`θ̂ₙ` converges to `θ₀` in probability and satisfies `Mₙ(θ₀) ≤ Mₙ(θ̂ₙ) + Rₙ` with
`rₙ² Rₙ = O_P(1)`, then `rₙ d(θ̂ₙ, θ₀) = O_P(1)`. The measures `μ n` are finite, and no
measurability is assumed. -/
theorem isBoundedInProbability_rate_mEstimator {Θ : Type*} [PseudoMetricSpace Θ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsFiniteMeasure (μ n)] (Mn : ∀ n, Ω n → Θ → ℝ) (M : Θ → ℝ) (θ₀ : Θ)
    (c δ₀ : ℝ) (hc : 0 < c) (hδ₀ : 0 < δ₀)
    (hcurv : ∀ θ, dist θ θ₀ < δ₀ → M θ - M θ₀ ≤ -c * dist θ θ₀ ^ 2)
    (φ : ℕ → ℝ → ℝ) (a C : ℝ) (ha : a < 2) (hC : 0 ≤ C)
    (hφ : ∀ n, AntitoneOn (fun δ ↦ φ n δ / δ ^ a) (Ioi 0))
    (hmod : ∀ n, 1 ≤ n → ∀ δ ∈ Ioo 0 δ₀,
      outerLIntegral (μ n) (fun ω ↦ ⨆ θ : {θ // dist θ θ₀ < δ},
        ENNReal.ofReal |(Mn n ω θ - M θ) - (Mn n ω θ₀ - M θ₀)|) ≤
        ENNReal.ofReal (C * φ n δ / Real.sqrt n))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hrate : ∀ n, 1 ≤ n → r n ^ 2 * φ n (r n)⁻¹ ≤ Real.sqrt n)
    (θhat : ∀ n, Ω n → Θ) (hcons : TendstoInProbability μ θhat atTop θ₀) (R : ∀ n, Ω n → ℝ)
    (hR : IsBoundedInProbabilityAlong μ (fun (n : ℕ) ω ↦ r n ^ 2 * R n ω) atTop)
    (hmax : ∀ n ω, Mn n ω θ₀ ≤ Mn n ω (θhat n ω) + R n ω) :
    IsBoundedInProbabilityAlong μ (fun (n : ℕ) ω ↦ r n * dist (θhat n ω) θ₀) atTop := by
  rw [isBoundedInProbabilityAlong_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨K, -, hK⟩ := isBoundedInProbabilityAlong_iff.1 hR (ε / 3) hε3
  have hρ1 := two_rpow_div_four_lt_one ha
  have htail : Tendsto (fun N : ℕ ↦ 2 * 2 ^ a * C / c * (2 ^ a / 4) ^ N / (1 - 2 ^ a / 4))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ1).const_mul
      (2 * 2 ^ a * C / c)).div_const (1 - 2 ^ a / 4)
  have h4 : Tendsto (fun N : ℕ ↦ c * (4 : ℝ) ^ N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hc
  obtain ⟨N, hN1, hN2⟩ := ((htail.eventually (eventually_le_nhds hε3)).and
    (h4.eventually_ge_atTop (2 * K))).exists
  refine ⟨2 ^ N, by positivity, ?_⟩
  filter_upwards [hK, (tendstoInProbability_iff_dist.1 hcons (δ₀ / 2) (by positivity)).eventually
    (eventually_le_nhds (ENNReal.ofReal_pos.2 hε3)), eventually_ge_atTop 1] with n hKn hcn hn
  rcases (hr n).eq_or_lt with h0 | hrn
  · simp [← h0, hε.le, not_lt.2 (pow_nonneg zero_le_two N : (0 : ℝ) ≤ 2 ^ N)]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hcn' : (μ n).real {ω | δ₀ / 2 ≤ dist (θhat n ω) θ₀} ≤ ε / 3 :=
    ENNReal.toReal_le_of_le_ofReal hε3.le hcn
  have := measureReal_rate_le (μ := μ n) hc hcurv ha hC (hφ n) hs (hmod n hn) hrn (hrate n hn)
    (hmax n) (η := δ₀ / 2) (by linarith) hN2
  linarith

end TauCeti
