/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Statistics.Nonparametric.KernelDensity
public import TauCeti.Statistics.Nonparametric.Smoothing.HolderClass
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.Moments.Variance

/-!
# The risk of kernel density estimators over a Hölder class

Let `p̂` be the kernel density estimator with kernel `K` and bandwidth `h > 0` of a sample of size
`n ≥ 1`, drawn independently from the law with density `p`. For a density `p` of the Hölder class
`𝒫(β, L)`, `β ≥ 0`, and a kernel of order `ℓ = ⌈β⌉ - 1` with `∫ |u|^β |K u| du < ∞` and
`∫ K² < ∞`, the mean of `p̂` at a point `x₀` differs from `p x₀` by at most
`(L / ℓ!) ∫ |u|^β |K u| du h^β`. The variance of `p̂` at `x₀` is at most `M ∫ K² / (n h)` for every
density bounded by `M`. The densities of `𝒫(β, L)` have a common bound, and with a
bandwidth proportional to `n^(-1/(2β+1))` the two terms balance: the mean squared error at a point
is at most `C n^(-2β/(2β+1))`, uniformly in the point and in the density.

The expectations and variances are those of the product measure `Measure.pi` on the samples.

## Main results

* `TauCeti.abs_integral_finiteKernelDensityEstimator_sub_le`: the bound for the bias.
* `TauCeti.variance_finiteKernelDensityEstimator_le`: the bound for the variance.
* `TauCeti.integral_finiteKernelDensityEstimator_sub_sq_le`: the bound for the mean squared error
  at every bandwidth `h > 0`.
* `TauCeti.kde_risk_le`: the rate `n^(-2β/(2β+1))`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Proposition 1.1
  (p. 4), Proposition 1.2 (p. 6) and Theorem 1.1 (p. 9).

For `0 < β ≤ 1` the rate is also in B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Nonparametric/Density/HolderMinimax.lean`,
whose choice of the bandwidth is followed here.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace TauCeti

variable {κ : Type*} [Fintype κ] {K p : ℝ → ℝ} {β h : ℝ} {L : ℝ≥0}

/-- At a point `x₀`, the kernel density estimator is the sample mean of `y ↦ h⁻¹ K((x₀ - y)/h)`. -/
private theorem finiteKernelDensityEstimator_eq_finiteMean (K : ℝ → ℝ) (h : ℝ) (x : κ → ℝ)
    (x₀ : ℝ) :
    finiteKernelDensityEstimator K h x x₀ = finiteMean ℝ fun i ↦ h⁻¹ * K ((x₀ - x i) / h) := by
  rw [finiteKernelDensityEstimator_def, Fintype.expect_eq_sum_div_card, finiteMean_eq_inv_smul_sum,
    smul_eq_mul, div_eq_inv_mul]

/-- The substitution `y = x₀ - h u` in an integral against `h⁻¹ K((x₀ - y)/h) dy`. -/
private theorem comp_sub_mul_div (p K : ℝ → ℝ) (h x₀ y : ℝ) :
    p y * (h⁻¹ * K ((x₀ - y) / h)) =
      h⁻¹ * (fun u ↦ p (x₀ - h * u) * K u) ((x₀ - y) / h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  simp only [mul_div_cancel₀ _ hh, sub_sub_cancel]
  ring

/-- **The bias of a kernel density estimator over a Hölder class** (Tsybakov, Proposition 1.2).
For `β ≥ 0`, let `K` be a kernel of order `ℓ = ⌈β⌉ - 1` with `∫ |u|^β |K u| du < ∞`. For a
nonempty sample from a density `p` of the class `𝒫(β, L)` and a bandwidth `h > 0`, the mean of the
estimator at `x₀` differs from `p x₀` by at most `(L / ℓ!) ∫ |u|^β |K u| du h^β`. -/
theorem abs_integral_finiteKernelDensityEstimator_sub_le [Nonempty κ] (hβ : 0 ≤ β)
    (hK : IsKernelOfOrder K (⌈β⌉₊ - 1)) (hKβ : Integrable fun u ↦ |u| ^ β * |K u|)
    (hp : p ∈ holderDensityClass β L) (hh : 0 < h) (x₀ : ℝ) :
    |(∫ x, finiteKernelDensityEstimator K h x x₀
        ∂(Measure.pi fun _ : κ ↦ volume.withDensity fun y ↦ ENNReal.ofReal (p y))) - p x₀| ≤
      L / (⌈β⌉₊ - 1)! * (∫ u, |u| ^ β * |K u|) * h ^ β := by
  obtain ⟨hpH, hp0, hp1⟩ := mem_holderDensityClass_iff.1 hp
  have hpm : AEMeasurable p := (continuous_of_mem_holderClass hpH).aemeasurable
  have := MeasureTheory.isProbabilityMeasure_withDensity_ofReal (μ := volume)
    (.of_forall hp0) hp1
  have hi : Integrable (fun y ↦ h⁻¹ * K ((x₀ - y) / h))
      (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) := by
    rw [MeasureTheory.integrable_withDensity_ofReal_iff hpm (.of_forall hp0)]
    simp only [smul_eq_mul, comp_sub_mul_div]
    exact (((hK.integrable_comp_sub_mul_mul hKβ hpH x₀ h).comp_div hh.ne').comp_sub_left
      x₀).const_mul _
  have hmean : ∫ x, finiteKernelDensityEstimator K h x x₀
      ∂(Measure.pi fun _ : κ ↦ volume.withDensity fun y ↦ ENNReal.ofReal (p y)) =
        ∫ u, p (x₀ - h * u) * K u := by
    simp only [finiteKernelDensityEstimator_eq_finiteMean]
    rw [integral_finiteMean_pi hi, MeasureTheory.integral_withDensity_ofReal hpm (.of_forall hp0)]
    simp only [smul_eq_mul, comp_sub_mul_div]
    rw [integral_const_mul, integral_sub_left_eq_self
      (fun y ↦ (fun u ↦ p (x₀ - h * u) * K u) (y / h)),
      Measure.integral_comp_div (fun u ↦ p (x₀ - h * u) * K u), abs_of_pos hh,
      smul_eq_mul, inv_mul_cancel_left₀ hh.ne']
  rw [hmean]
  simpa only [abs_of_pos hh] using hK.abs_integral_comp_sub_mul_mul_sub_le hβ hKβ hpH x₀ h

/-- For a square-integrable kernel and a density bounded by `M`, the function
`y ↦ h⁻¹ K((x₀ - y)/h)` is square-integrable against the law with that density, with second moment
at most `M ∫ K² / |h|`. -/
private theorem memLp_two_and_integral_sq_le (hK : MemLp K 2) (hp0 : 0 ≤ᵐ[volume] p) {M : ℝ}
    (hpM : ∀ᵐ x, p x ≤ M) (h x₀ : ℝ) :
    MemLp (fun y ↦ h⁻¹ * K ((x₀ - y) / h)) 2 (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) ∧
      ∫ y, (h⁻¹ * K ((x₀ - y) / h)) ^ 2 ∂(volume.withDensity fun y ↦ ENNReal.ofReal (p y)) ≤
        M * (∫ u, K u ^ 2) / |h| := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hM : 0 ≤ M := by
    obtain ⟨x, hx0, hxM⟩ := (hp0.and hpM).exists
    exact hx0.trans hxM
  have hle : (volume.withDensity fun y ↦ ENNReal.ofReal (p y)) ≤ ENNReal.ofReal M • volume := by
    rw [← withDensity_const]
    exact withDensity_mono (hpM.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
  have hm : AEStronglyMeasurable fun y ↦ h⁻¹ * K ((x₀ - y) / h) := by
    have := ((hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hh))).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x₀)).const_mul h⁻¹
    simpa only [Function.comp_def, smul_eq_mul, ← div_eq_inv_mul] using this
  have hi : Integrable fun y ↦ (h⁻¹ * K ((x₀ - y) / h)) ^ 2 := by
    simp only [mul_pow]
    exact ((hK.integrable_sq.comp_div hh).comp_sub_left x₀).const_mul _
  refine ⟨((memLp_two_iff_integrable_sq hm).2 hi).of_measure_le_smul ENNReal.ofReal_ne_top hle, ?_⟩
  calc _ ≤ ∫ y, (h⁻¹ * K ((x₀ - y) / h)) ^ 2 ∂(ENNReal.ofReal M • volume) :=
        integral_mono_measure hle (.of_forall fun _ ↦ sq_nonneg _)
          (hi.smul_measure ENNReal.ofReal_ne_top)
    _ = M * (∫ u, K u ^ 2) / |h| := by
        simp only [mul_pow]
        rw [integral_smul_measure, ENNReal.toReal_ofReal hM, integral_const_mul,
          integral_sub_left_eq_self (fun y ↦ K (y / h) ^ 2) volume x₀,
          Measure.integral_comp_div (fun u ↦ K u ^ 2) h, smul_eq_mul, smul_eq_mul, inv_pow,
          ← sq_abs h]
        have := abs_pos.2 hh
        field_simp

/-- **The variance of a kernel density estimator** (Tsybakov, Proposition 1.1). For a sample of
size `n` from a density `p ≤ M` and a square-integrable kernel `K`, the variance of the estimator
with bandwidth `h` at `x₀` is at most `M ∫ K² / (n |h|)`. For `n = 0` or `h = 0` both sides are
`0`. -/
theorem variance_finiteKernelDensityEstimator_le (hK : MemLp K 2) (hp0 : 0 ≤ᵐ[volume] p)
    (hp1 : ∫ x, p x = 1) {M : ℝ} (hpM : ∀ᵐ x, p x ≤ M) (h x₀ : ℝ) :
    Var[fun x ↦ finiteKernelDensityEstimator K h x x₀;
        Measure.pi fun _ : κ ↦ volume.withDensity fun y ↦ ENNReal.ofReal (p y)] ≤
      M * (∫ u, K u ^ 2) / (Fintype.card κ * |h|) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [← Pi.zero_def]
  have := MeasureTheory.isProbabilityMeasure_withDensity_ofReal hp0 hp1
  obtain ⟨hL2, hle⟩ := memLp_two_and_integral_sq_le hK hp0 hpM h x₀
  simp only [finiteKernelDensityEstimator_eq_finiteMean]
  rw [variance_finiteMean_pi hL2, mul_comm (Fintype.card κ : ℝ), ← div_div, div_eq_inv_mul _
    (Fintype.card κ : ℝ)]
  gcongr
  exact (variance_le_expectation_sq hL2.aestronglyMeasurable).trans hle

/-- **The mean squared error of a kernel density estimator over a Hölder class.** For `β ≥ 0`, let
`K` be a square-integrable kernel of order `ℓ = ⌈β⌉ - 1` with `∫ |u|^β |K u| du < ∞`. For a
nonempty sample of size `n` from a density `p ≤ M` of the class `𝒫(β, L)` and a bandwidth `h > 0`,
the mean squared error at `x₀` is at most
`((L / ℓ!) ∫ |u|^β |K u| du h^β)² + M ∫ K² / (n h)`. -/
theorem integral_finiteKernelDensityEstimator_sub_sq_le [Nonempty κ] (hβ : 0 ≤ β)
    (hK : IsKernelOfOrder K (⌈β⌉₊ - 1)) (hK2 : MemLp K 2)
    (hKβ : Integrable fun u ↦ |u| ^ β * |K u|) (hp : p ∈ holderDensityClass β L) {M : ℝ}
    (hpM : ∀ᵐ x, p x ≤ M) (hh : 0 < h) (x₀ : ℝ) :
    ∫ x, (finiteKernelDensityEstimator K h x x₀ - p x₀) ^ 2
        ∂(Measure.pi fun _ : κ ↦ volume.withDensity fun y ↦ ENNReal.ofReal (p y)) ≤
      (L / (⌈β⌉₊ - 1)! * (∫ u, |u| ^ β * |K u|) * h ^ β) ^ 2 +
        M * (∫ u, K u ^ 2) / (Fintype.card κ * h) := by
  obtain ⟨-, hp0, hp1⟩ := mem_holderDensityClass_iff.1 hp
  have hp0' : 0 ≤ᵐ[volume] p := .of_forall hp0
  have := MeasureTheory.isProbabilityMeasure_withDensity_ofReal hp0' hp1
  have hvar := variance_finiteKernelDensityEstimator_le (κ := κ) hK2 hp0' hp1 hpM h x₀
  rw [abs_of_pos hh] at hvar
  have hL2 : MemLp (fun x ↦ finiteKernelDensityEstimator K h x x₀) 2
      (Measure.pi fun _ : κ ↦ volume.withDensity fun y ↦ ENNReal.ofReal (p y)) := by
    simp only [finiteKernelDensityEstimator_eq_finiteMean]
    exact (memLp_two_and_integral_sq_le hK2 hp0' hpM h x₀).1.finiteMean_pi
  rw [integral_sub_sq_eq_variance_add hL2, add_comm]
  gcongr ?_ + ?_
  rw [← sq_abs]
  gcongr
  exact abs_integral_finiteKernelDensityEstimator_sub_le hβ hK hKβ hp hh x₀

/-- **The pointwise risk of kernel density estimators over a Hölder class** (Tsybakov,
Theorem 1.1). For `β ≥ 0`, let `K` be a square-integrable kernel of order `⌈β⌉ - 1` with
`∫ |u|^β |K u| du < ∞`, and let `c > 0`. There is a constant `C`, depending on `β`, `L`, `K` and `c`
only, such that the estimator with bandwidth `c n^(-1/(2β+1))` of a sample of size `n ≥ 1` has mean
squared error at most `C n^(-2β/(2β+1))` at every point and for every density of the class
`𝒫(β, L)`. -/
theorem kde_risk_le (hβ : 0 ≤ β) (L : ℝ≥0) (hK : IsKernelOfOrder K (⌈β⌉₊ - 1))
    (hK2 : MemLp K 2) (hKβ : Integrable fun u ↦ |u| ^ β * |K u|) {c : ℝ} (hc : 0 < c) :
    ∃ C, ∀ n : ℕ, 1 ≤ n → ∀ x₀ : ℝ, ∀ p ∈ holderDensityClass β L,
      ∫ x, (finiteKernelDensityEstimator K (c * (n : ℝ) ^ (-1 / (2 * β + 1))) x x₀ - p x₀) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity fun y ↦ ENNReal.ofReal (p y)) ≤
        C * (n : ℝ) ^ (-2 * β / (2 * β + 1)) := by
  obtain ⟨M, hM⟩ := exists_forall_le_of_mem_holderDensityClass β L
  refine ⟨(L / (⌈β⌉₊ - 1)! * (∫ u, |u| ^ β * |K u|) * c ^ β) ^ 2 + M * (∫ u, K u ^ 2) / c,
    fun n hn x₀ p hp ↦ ?_⟩
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.1 hn⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd : 2 * β + 1 ≠ 0 := by positivity
  refine (integral_finiteKernelDensityEstimator_sub_sq_le hβ hK hK2 hKβ hp (.of_forall (hM p hp))
    (by positivity) x₀).trans_eq ?_
  generalize L / (⌈β⌉₊ - 1)! * (∫ u, |u| ^ β * |K u|) = A
  -- Both terms are multiples of `n ^ (-2β / (2β + 1))`.
  have h1 : ((c * (n : ℝ) ^ (-1 / (2 * β + 1))) ^ β) ^ 2 =
      (c ^ β) ^ 2 * (n : ℝ) ^ (-2 * β / (2 * β + 1)) := by
    rw [Real.mul_rpow hc.le (by positivity), mul_pow, ← Real.rpow_mul hn0.le,
      ← Real.rpow_mul_natCast hn0.le]
    congr 2
    push_cast
    ring
  have h2 : (n : ℝ) * (n : ℝ) ^ (-1 / (2 * β + 1)) = ((n : ℝ) ^ (-2 * β / (2 * β + 1)))⁻¹ := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
    congr 1
    field_simp
    ring
  rw [Fintype.card_fin, mul_pow, h1, mul_left_comm (n : ℝ), h2]
  field_simp

end TauCeti
