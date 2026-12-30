/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.MeasureTheory.Measure.WithDensity.DensityLaw
public import TauCeti.Statistics.Nonparametric.KernelDensity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Kernel density estimation in several variables and `L¹` consistency

For a kernel `K` on `ℝ^d`, a bandwidth `h` and a sample `x₁, …, xₙ`, the kernel density estimator is
`f̂(t) = (n h^d)⁻¹ ∑ᵢ K((t - xᵢ) / h)`. For an integrable kernel, `h > 0` and `n ≥ 1` it integrates
to `∫ K`.

Let `K` have integral one; it need be neither nonnegative, nor bounded, nor of compact support. For
every probability density `f`, without any smoothness assumption, the estimator is consistent in
`L¹` in mean: `E ∫ |f̂ - f| → 0` for `n` independent observations with density `f`, as `h → 0`
and `n h^d → ∞`.

## The argument

Write `K_h(y) = h^(-d) K(y / h)`, so that `f̂(t)` is the sample mean of `K_h(t - xᵢ)`, with
expectation `(K_h ⋆ f)(t)`. The bias `∫ |K_h ⋆ f - f|` tends to zero because the dilations `K_h`
form an approximate identity in `L¹`. For the random part, approximate `K` in `L¹` by a continuous
function `g` of compact support. This costs at most `∫ |K - g|` in the estimator, for every
sample, and `|∫ g - 1|` in the bias. For `g`, bounded by `B`, the mean absolute deviation
of the sample mean at `t` is at most `min (2 a(t), √(δ a(t)))` with `a = |g|_h ⋆ f` and
`δ = B / (n h^d) → 0`, by the triangle inequality and by the variance. As `a → (∫ |g|) f` in `L¹`,
the integral of this minimum tends to zero by dominated convergence. No set of finite volume has to
be singled out. A negative bandwidth with `h^d > 0` is the bandwidth `|h|` for the kernel `K(-·)`.

## Main definitions

* `TauCeti.kdeEuclidean K h x t`: the kernel density estimator on `ℝ^d`.

## Main results

* `TauCeti.integral_kdeEuclidean`, `TauCeti.integrable_kdeEuclidean`: the estimator of an
  integrable kernel is integrable, and integrates to `∫ K` for `h > 0` and a nonempty sample.
* `TauCeti.lintegral_eNorm_kdeEuclidean_le`: its `L¹` norm is at most `∫ |K|`.
* `TauCeti.kdeEuclidean_def`, `TauCeti.kdeEuclidean_eq_finiteMean`, `TauCeti.kdeEuclidean_sub`,
  `TauCeti.kdeEuclidean_nonneg`, `TauCeti.measurable_uncurry_kdeEuclidean`: the closed form, the
  form as a sample mean, linearity in the kernel for differences, nonnegativity for a nonnegative
  kernel and `h ≥ 0`, and joint measurability in the sample and the point for a measurable kernel.
* `TauCeti.kdeEuclidean_fin_zero`, `TauCeti.kdeEuclidean_zero_bandwidth`: the estimator vanishes
  for an empty sample, and for `h = 0` in positive dimension.
* `TauCeti.kdeEuclidean_one_eq_finiteKernelDensityEstimator`: for `d = 1` it is the estimator on
  the line.
* `TauCeti.tendsto_integral_abs_conv_sub`: the bias tends to zero in `L¹` as `h → 0⁺`, for a kernel
  of integral one and an integrable `f`.
* `TauCeti.tendsto_lintegral_lintegral_eNorm_kdeEuclidean_sub`: universal consistency in mean, with
  extended integrals and along any filter on the pairs (sample size, bandwidth).
* `TauCeti.tendsto_integral_integral_abs_kde_sub`: universal consistency in mean for a sequence of
  bandwidths, with Bochner integrals.

## References

* L. Devroye, G. Lugosi, *Combinatorial Methods in Density Estimation*, Springer, 2001,
  Theorems 9.1 (p. 79) and 9.2 (p. 81).

The case `d = 1` for bounded kernels of compact support is in B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Nonparametric/Density/KernelL1.lean`. The
splitting into bias and random part and the use of the variance follow it; the treatment of
unbounded kernels and of the tails is new.
-/

public section

noncomputable section

open MeasureTheory Filter Module
open scoped ENNReal Topology Convolution

namespace TauCeti

variable {d n : ℕ}

/-- The kernel density estimator `(n h^d)⁻¹ ∑ᵢ K((t - xᵢ) / h)` on `ℝ^d` of a sample `x` of size
`n`, with kernel `K` and bandwidth `h`. -/
def kdeEuclidean (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((n : ℝ) * h ^ d)⁻¹ * ∑ i, K (h⁻¹ • (t - x i))

/-- The kernel density estimator is `(n h^d)⁻¹ ∑ᵢ K((t - xᵢ) / h)`. -/
theorem kdeEuclidean_def (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) :
    kdeEuclidean K h x t = ((n : ℝ) * h ^ d)⁻¹ * ∑ i, K (h⁻¹ • (t - x i)) :=
  (rfl)

/-- The kernel density estimator is the sample mean of the translates `K_h(t - xᵢ)` of the dilated
kernel `K_h(y) = h^(-d) K(y / h)`. -/
theorem kdeEuclidean_eq_finiteMean (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) :
    kdeEuclidean K h x t = finiteMean ℝ fun i ↦ (h ^ d)⁻¹ • K (h⁻¹ • (t - x i)) := by
  rw [kdeEuclidean_def, finiteMean_eq_inv_smul_sum, Fintype.card_fin, ← Finset.smul_sum, mul_inv,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The kernel density estimator of an empty sample vanishes. -/
@[simp]
theorem kdeEuclidean_fin_zero (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin 0 → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) :
    kdeEuclidean K h x t = 0 := by
  simp [kdeEuclidean_def]

/-- In positive dimension the kernel density estimator with bandwidth zero vanishes. -/
@[simp]
theorem kdeEuclidean_zero_bandwidth [NeZero d] (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) :
    kdeEuclidean K 0 x t = 0 := by
  simp [kdeEuclidean_def, NeZero.ne d]

/-- The kernel density estimator depends linearly on the kernel: differences. -/
theorem kdeEuclidean_sub (K₁ K₂ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) :
    kdeEuclidean (K₁ - K₂) h x t = kdeEuclidean K₁ h x t - kdeEuclidean K₂ h x t := by
  simp only [kdeEuclidean_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- The kernel density estimator of a nonnegative kernel with bandwidth `h ≥ 0` is nonnegative. -/
theorem kdeEuclidean_nonneg {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ u, 0 ≤ K u) {h : ℝ}
    (hh : 0 ≤ h) (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) :
    0 ≤ kdeEuclidean K h x t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hK _)

/-- For `d = 1` the kernel density estimator is the estimator `finiteKernelDensityEstimator` on the
line. -/
theorem kdeEuclidean_one_eq_finiteKernelDensityEstimator (K : EuclideanSpace ℝ (Fin 1) → ℝ)
    (h : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 1)) (t : EuclideanSpace ℝ (Fin 1)) :
    kdeEuclidean K h x t =
      finiteKernelDensityEstimator (fun u ↦ K !₂[u]) h (fun i ↦ x i 0) (t 0) := by
  rw [kdeEuclidean_def, finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin, pow_one]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg K ?_)
  ext j
  simp [Subsingleton.elim j 0, div_eq_inv_mul]

/-- For a measurable kernel the kernel density estimator is jointly measurable in the sample and
the point of evaluation. -/
theorem measurable_uncurry_kdeEuclidean {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    (h : ℝ) : Measurable (Function.uncurry (kdeEuclidean (n := n) K h)) := by
  simp only [Function.uncurry_def, kdeEuclidean_def]
  fun_prop

/-- The kernel density estimator of an integrable kernel is integrable, for every sample and
every bandwidth. -/
theorem integrable_kdeEuclidean {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Integrable K) (h : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Integrable (kdeEuclidean K h x) := by
  have hk := hK.inv_pow_finrank_smul_comp_inv_smul h
  rw [finrank_euclideanSpace_fin] at hk
  rw [funext (kdeEuclidean_eq_finiteMean K h x)]
  simp only [finiteMean_eq_inv_smul_sum]
  exact (integrable_finsetSum _ fun i _ ↦ hk.comp_sub_right (x i)).smul (_ : ℝ)

/-- For `h > 0` and a nonempty sample, the kernel density estimator integrates to `∫ K`. -/
theorem integral_kdeEuclidean (hn : 1 ≤ n) {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Integrable K)
    {h : ℝ} (hh : 0 < h) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ t, kdeEuclidean K h x t = ∫ u, K u := by
  have hk := hK.inv_pow_finrank_smul_comp_inv_smul h
  have hint := integral_inv_pow_finrank_smul_comp_inv_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hh K
  rw [finrank_euclideanSpace_fin] at hk hint
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)
  have htr (i : Fin n) : ∫ t, (h ^ d)⁻¹ • K (h⁻¹ • (t - x i)) = ∫ u, (h ^ d)⁻¹ • K (h⁻¹ • u) :=
    integral_sub_right_eq_self (fun u ↦ (h ^ d)⁻¹ • K (h⁻¹ • u)) (x i)
  simp only [kdeEuclidean_eq_finiteMean, finiteMean_eq_inv_smul_sum]
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ hk.comp_sub_right (x i)]
  simp only [htr, hint]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ hn0]

/-- The kernel density estimator has `L¹` norm at most `∫ |K|`, for every sample and bandwidth. -/
theorem lintegral_eNorm_kdeEuclidean_le {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : AEStronglyMeasurable K) (h : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫⁻ t, ‖kdeEuclidean K h x t‖ₑ ≤ ∫⁻ u, ‖K u‖ₑ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hk := hK.inv_pow_finrank_smul_comp_inv_smul h
  have hle := lintegral_eNorm_inv_pow_finrank_smul_comp_inv_smul_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) K h
  rw [finrank_euclideanSpace_fin] at hk hle
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have htr (i : Fin n) : ∫⁻ t, ‖(h ^ d)⁻¹ • K (h⁻¹ • (t - x i))‖ₑ =
      ∫⁻ u, ‖(h ^ d)⁻¹ • K (h⁻¹ • u)‖ₑ :=
    lintegral_sub_right_eq_self (fun u ↦ ‖(h ^ d)⁻¹ • K (h⁻¹ • u)‖ₑ) (x i)
  calc ∫⁻ t, ‖kdeEuclidean K h x t‖ₑ
      ≤ ∫⁻ t, (n : ℝ≥0∞)⁻¹ * ∑ i, ‖(h ^ d)⁻¹ • K (h⁻¹ • (t - x i))‖ₑ := by
        refine lintegral_mono fun t ↦ ?_
        rw [kdeEuclidean_eq_finiteMean, finiteMean_eq_inv_smul_sum, eNorm_smul, Fintype.card_fin,
          eNorm_inv hn0, Real.eNorm_natCast]
        gcongr
        exact eNorm_sum_le _ _
    _ = (n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n, ∫⁻ u, ‖(h ^ d)⁻¹ • K (h⁻¹ • u)‖ₑ := by
        rw [lintegral_const_mul' _ _ (by simp [hn.ne']), lintegral_finsetSum'
          (f := fun i t ↦ ‖(h ^ d)⁻¹ • K (h⁻¹ • (t - x i))‖ₑ) _ fun i _ ↦
            (hk.comp_quasiMeasurePreserving
              (measurePreserving_sub_right volume (x i)).quasiMeasurePreserving).eNorm]
        simp only [htr]
    _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n, ∫⁻ u, ‖K u‖ₑ := by gcongr
    _ = ∫⁻ u, ‖K u‖ₑ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp [hn.ne']) (ENNReal.natCast_ne_top n), one_mul]

/-! ### The bias -/

/-- The convolution of the dilated kernel with `f`, in the form with the kernel translated. -/
private lemma convolution_eq_integral_mul (k f : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) t = ∫ y, k (t - y) * f y := by
  rw [convolution_def, ← integral_sub_left_eq_self _ volume t]
  simp

/-- The dilated convolution `K_h ⋆ f` of integrable functions is integrable. -/
private lemma integrable_conv {K f : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Integrable K)
    (hf : Integrable f) (h : ℝ) :
    Integrable fun t ↦ ∫ y, ((h ^ d)⁻¹ • K (h⁻¹ • (t - y))) * f y := by
  have h1 := (hK.inv_pow_finrank_smul_comp_inv_smul h).integrable_convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hf
  rw [finrank_euclideanSpace_fin] at h1
  exact h1.congr (ae_of_all _ fun t ↦ convolution_eq_integral_mul _ _ t)

/-- The dilated convolutions `K_h ⋆ f` converge to `(∫ K) f` in `L¹`, with extended integrals. -/
private lemma tendsto_lintegral_eNorm_conv_sub {K f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Integrable K) (hf : Integrable f) :
    Tendsto (fun h : ℝ ↦ ∫⁻ t, ‖(∫ y, ((h ^ d)⁻¹ • K (h⁻¹ • (t - y))) * f y) - (∫ u, K u) * f t‖ₑ)
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_eLpNorm_convolution_comp_inv_smul_sub ENNReal.one_ne_top hK
    (memLp_one_iff_integrable.2 hf)).congr fun h ↦ ?_
  have hk := hK.inv_pow_finrank_smul_comp_inv_smul h
  rw [eLpNorm_one_eq_lintegral_eNorm
    ((hk.integrable_convolution _ hf).sub (hf.smul _)).aestronglyMeasurable]
  simp only [Pi.sub_apply, Pi.smul_apply, convolution_eq_integral_mul, finrank_euclideanSpace_fin,
    smul_eq_mul]

/-- **The bias of the kernel density estimator tends to zero in `L¹`.** For a kernel `K` with
`∫ K = 1` and an integrable `f`, `∫ |K_h ⋆ f - f| → 0` as `h → 0⁺`, where
`K_h(y) = h^(-d) K(y / h)`. -/
theorem tendsto_integral_abs_conv_sub {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK1 : ∫ u, K u = 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) :
    Tendsto (fun h : ℝ ↦ ∫ t, |(∫ y, (h ^ d)⁻¹ * K (h⁻¹ • (t - y)) * f y) - f t|) (𝓝[>] 0)
      (𝓝 0) := by
  have hlim := tendsto_lintegral_eNorm_conv_sub (integrable_of_integral_eq_one hK1) hf
  refine tendsto_zero_iff_eNorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ ↦ zero_le) fun h ↦ ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simp only [Real.eNorm_abs, hK1, one_mul, smul_eq_mul]

/-! ### The random part for a continuous kernel of compact support -/

/-- For a bounded measurable kernel `k` and an independent sample of size `n` from `P`, the mean
absolute deviation of the sample mean of `k (t - xᵢ)` is at most `2 a` and at most
`(δ a) ^ (1 / 2)`, with `a = ∫ |k (t - y)| dP(y)` and `δ` the bound of `k` divided by `n`.
Therefore, if `a ≤ b + r`, it is at most `min (4 b) ((2 δ b) ^ (1 / 2)) + 4 r`. -/
private lemma lintegral_eNorm_finiteMean_sub_le {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : Measurable k) {B : ℝ≥0∞}
    (hkB : ∀ u, ‖k u‖ₑ ≤ B) (t : EuclideanSpace ℝ (Fin d)) {b r : ℝ≥0∞}
    (ha : ∫⁻ y, ‖k (t - y)‖ₑ ∂P ≤ b + r) :
    ∫⁻ x, ‖finiteMean ℝ (fun i ↦ k (t - x i)) - ∫ y, k (t - y) ∂P‖ₑ
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      min (4 * b) ((2 * ((n : ℝ≥0∞)⁻¹ * B) * b) ^ (1 / 2 : ℝ)) + 4 * r := by
  have hkt : Measurable fun y ↦ k (t - y) := by fun_prop
  set a := ∫⁻ y, ‖k (t - y)‖ₑ ∂P
  have h1 := lintegral_eNorm_finiteMean_pi_sub_integral_le (ι := Fin n) (ν := P) fun y ↦ k (t - y)
  have h2 := lintegral_eNorm_finiteMean_pi_sub_integral_le_rpow (ι := Fin n) (ν := P)
    hkt.aestronglyMeasurable
  have h3 : ∫⁻ y, ‖k (t - y)‖ₑ ^ 2 ∂P ≤ B * a := by
    rw [← lintegral_const_mul _ hkt.eNorm]
    refine lintegral_mono fun y ↦ ?_
    rw [sq]
    gcongr
    exact hkB _
  rw [Fintype.card_fin] at h2
  rcases le_total r b with hrb | hrb
  · have hab : a ≤ 2 * b := ha.trans (by rw [two_mul]; gcongr)
    refine le_add_right (le_min (h1.trans ?_) (h2.trans ?_))
    · calc 2 * a ≤ 2 * (2 * b) := by gcongr
        _ = 4 * b := by rw [← mul_assoc]; norm_num
    · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      calc (n : ℝ≥0∞)⁻¹ * ∫⁻ y, ‖k (t - y)‖ₑ ^ 2 ∂P ≤ (n : ℝ≥0∞)⁻¹ * (B * (2 * b)) := by
            gcongr
            exact h3.trans (by gcongr)
        _ = 2 * ((n : ℝ≥0∞)⁻¹ * B) * b := by ring
  · have hab : a ≤ 2 * r := ha.trans (by rw [two_mul]; gcongr)
    refine le_add_left (h1.trans ?_)
    calc 2 * a ≤ 2 * (2 * r) := by gcongr
      _ = 4 * r := by rw [← mul_assoc]; norm_num

/-- For an integrable `φ`, `∫ min (4 |φ|) ((2 δ |φ|) ^ (1 / 2)) → 0` as `δ → 0`. -/
private lemma tendsto_lintegral_min_rpow {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Integrable φ) :
    Tendsto (fun δ : ℝ≥0∞ ↦ ∫⁻ t, min (4 * ‖φ t‖ₑ) ((2 * δ * ‖φ t‖ₑ) ^ (1 / 2 : ℝ))) (𝓝 0)
      (𝓝 0) := by
  set b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun t ↦ ‖φ t‖ₑ
  have hb : AEMeasurable b := hφ.aestronglyMeasurable.eNorm
  have hb' : ∫⁻ t, b t ≠ ∞ := hφ.2.ne
  have h := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume) (l := 𝓝 (0 : ℝ≥0∞))
    (F := fun δ t ↦ min (4 * b t) ((2 * δ * b t) ^ (1 / 2 : ℝ))) (f := fun _ ↦ 0)
    (fun t ↦ 4 * b t) (.of_forall fun δ ↦ by fun_prop)
    (.of_forall fun δ ↦ ae_of_all _ fun t ↦ min_le_left _ _)
    (by
      rw [lintegral_const_mul'' _ hb]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hb') ?_
  · simpa using h
  filter_upwards [ae_lt_top' hb hb'] with t ht
  have h1 : Tendsto (fun δ : ℝ≥0∞ ↦ 2 * δ * b t) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))
      (.inr (ENNReal.ofNat_ne_top (n := 2)))) (.inr ht.ne)
    simpa using this
  have h2 := h1.ennrpow_const (1 / 2)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun δ ↦ min_le_right _ _

/-- For a bounded measurable kernel `k` and an independent sample of size `n` from `P`, the mean of
the `L¹` distance of the sample mean of `k (· - xᵢ)` from its expectation, if `∫ |k (t - y)| dP(y)`
is at most `b t + r t`: the integral over `t` of the bound at `t`. -/
private lemma lintegral_lintegral_eNorm_finiteMean_sub_le
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : Measurable k) {B : ℝ≥0∞} (hkB : ∀ u, ‖k u‖ₑ ≤ B)
    {b r : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hb : AEMeasurable b)
    (ha : ∀ t, ∫⁻ y, ‖k (t - y)‖ₑ ∂P ≤ b t + r t) :
    ∫⁻ x, (∫⁻ t, ‖finiteMean ℝ (fun i ↦ k (t - x i)) - ∫ y, k (t - y) ∂P‖ₑ)
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      (∫⁻ t, min (4 * b t) ((2 * ((n : ℝ≥0∞)⁻¹ * B) * b t) ^ (1 / 2 : ℝ))) + 4 * ∫⁻ t, r t := by
  have hconv : Measurable fun t ↦ ∫ y, k (t - y) ∂P :=
    (StronglyMeasurable.integral_prod_right (f := fun t y ↦ k (t - y))
      (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        k (p.1 - p.2)).stronglyMeasurable).measurable
  have hmeas : Measurable (Function.uncurry
      fun (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) ↦
        ‖finiteMean ℝ (fun i ↦ k (t - x i)) - ∫ y, k (t - y) ∂P‖ₑ) := by
    simp only [finiteMean_eq_inv_smul_sum, Function.uncurry_def]
    exact (Measurable.sub (by fun_prop) (hconv.comp measurable_snd)).eNorm
  rw [lintegral_lintegral_swap hmeas.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left' (by fun_prop)]
  exact lintegral_mono fun t ↦ lintegral_eNorm_finiteMean_sub_le hk hkB t (ha t)

/-- The mean of `∫ |f̂ - g_h ⋆ f|` for a kernel `g` bounded by `C` is at most
`∫ min (4 b) ((2 δ b) ^ (1 / 2)) + 4 ∫ r`, with `b = (∫ |g|) f`, `r = ||g_h| ⋆ f - b|` and
`δ = C / (n |h|^d)`. -/
private lemma lintegral_lintegral_eNorm_kdeEuclidean_sub_conv_le (h : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ u, ‖g u‖ ≤ C)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf0 : 0 ≤ᵐ[volume] f)
    (hf1 : ∫ x, f x = 1) :
    ∫⁻ x, (∫⁻ t, ‖kdeEuclidean g h x t - ∫ y, ((h ^ d)⁻¹ • g (h⁻¹ • (t - y))) * f y‖ₑ)
        ∂(Measure.pi fun _ : Fin n ↦ densityLaw volume f) ≤
      (∫⁻ t, min (4 * ‖(∫ u, ‖g u‖) * f t‖ₑ)
        ((2 * ((n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖(h ^ d)⁻¹‖ * C)) *
          ‖(∫ u, ‖g u‖) * f t‖ₑ) ^ (1 / 2 : ℝ))) +
      4 * ∫⁻ t, ‖(∫ y, (‖(h ^ d)⁻¹‖ • ‖g (h⁻¹ • (t - y))‖) * f y) - (∫ u, ‖g u‖) * f t‖ₑ := by
  have hf := integrable_of_integral_eq_one hf1
  have hP := isProbabilityMeasure_densityLaw hf0 hf1
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (h ^ d)⁻¹ • g (h⁻¹ • u)
  have hk : Measurable k := by fun_prop
  have hkC (u) : ‖k u‖ ≤ ‖(h ^ d)⁻¹‖ * C := by
    rw [norm_smul]
    gcongr
    exact hC _
  -- integrals against the law of the observations are integrals weighted by `f`
  have hlaw (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
      ∫ y, φ y * f y = ∫ y, φ y ∂(densityLaw volume f) := by
    rw [MeasureTheory.integral_withDensity_ofReal hf.aemeasurable hf0]
    simp only [smul_eq_mul, mul_comm]
  simp only [hlaw (fun y ↦ (h ^ d)⁻¹ • g (h⁻¹ • (_ - y))), kdeEuclidean_eq_finiteMean]
  have hfm := hf.aemeasurable
  refine lintegral_lintegral_eNorm_finiteMean_sub_le (P := densityLaw volume f) hk
    (fun u ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hkC u)) (by fun_prop)
    fun t ↦ ?_
  -- `∫ |k (t - y)| dP(y)` is `(|g_h| ⋆ f)(t)`
  have hint : Integrable (fun y ↦ k (t - y)) (densityLaw volume f) :=
    .of_bound (by fun_prop : Measurable fun y ↦ k (t - y)).aestronglyMeasurable _
      (ae_of_all _ fun y ↦ hkC (t - y))
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ← Real.eNorm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← hlaw]
  simp only [k, smul_eq_mul, norm_mul]
  exact (eNorm_add_le _ _).trans' (by rw [add_sub_cancel])

/-- The error of the estimator with kernel `K`, `∫ K = 1`, compared with a second kernel `g`: at
most the deviation of the estimator with kernel `g` from `g_h ⋆ f`, plus `2 ∫ |K - g|`, plus
the distance of `g_h ⋆ f` from `(∫ g) f`. -/
private lemma lintegral_eNorm_kdeEuclidean_sub_le {K g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK1 : ∫ u, K u = 1) (hg : AEStronglyMeasurable g)
    (hf0 : 0 ≤ᵐ[volume] f) (hf1 : ∫ x, f x = 1) (h : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫⁻ t, ‖kdeEuclidean K h x t - f t‖ₑ ≤
      (∫⁻ t, ‖kdeEuclidean g h x t - ∫ y, ((h ^ d)⁻¹ • g (h⁻¹ • (t - y))) * f y‖ₑ) +
      ((∫⁻ u, ‖K u - g u‖ₑ) + (∫⁻ u, ‖K u - g u‖ₑ) +
        ∫⁻ t, ‖(∫ y, ((h ^ d)⁻¹ • g (h⁻¹ • (t - y))) * f y) - (∫ u, g u) * f t‖ₑ) := by
  have hK := integrable_of_integral_eq_one hK1
  have hf := integrable_of_integral_eq_one hf1
  by_cases hKg : Integrable (K - g)
  swap
  · -- if `K - g` is not integrable, the bound is infinite
    have : ∫⁻ u, ‖K u - g u‖ₑ = ∞ := not_lt_top_iff.1 fun h ↦
      hKg ⟨hK.aestronglyMeasurable.sub hg, h⟩
    simp [this]
  replace hg : Integrable g := by simpa using hK.sub hKg
  set m : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ ∫ y, ((h ^ d)⁻¹ • g (h⁻¹ • (t - y))) * f y
  have hm : Integrable m := integrable_conv hg hf h
  have h1 : ∫⁻ t, ‖kdeEuclidean (K - g) h x t‖ₑ ≤ ∫⁻ u, ‖K u - g u‖ₑ :=
    lintegral_eNorm_kdeEuclidean_le hKg.aestronglyMeasurable h x
  have h2 : ∫⁻ t, ‖((∫ u, g u) - 1) * f t‖ₑ ≤ ∫⁻ u, ‖K u - g u‖ₑ := by
    have hfn : ∫⁻ t, ‖f t‖ₑ = 1 := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hf,
        integral_congr_ae (hf0.mono fun t ht ↦ Real.norm_of_nonneg ht), hf1, ENNReal.ofReal_one]
    simp only [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top, hfn, mul_one, ← hK1, eNorm_sub_rev,
      ← integral_sub hK hg]
    exact eNorm_integral_le_lintegral_eNorm _
  have hKk := (integrable_kdeEuclidean hKg h x).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun t ↦ kdeEuclidean g h x t - m t) :=
    ((integrable_kdeEuclidean hg h x).sub hm).aestronglyMeasurable
  have hfm := (hf.const_mul ((∫ u, g u) - 1)).aestronglyMeasurable
  have hKf : AEMeasurable fun t ↦ ‖kdeEuclidean (K - g) h x t‖ₑ + ‖((∫ u, g u) - 1) * f t‖ₑ :=
    hKk.eNorm.add hfm.eNorm
  calc ∫⁻ t, ‖kdeEuclidean K h x t - f t‖ₑ
      ≤ ∫⁻ t, (‖kdeEuclidean g h x t - m t‖ₑ + ((‖kdeEuclidean (K - g) h x t‖ₑ +
          ‖((∫ u, g u) - 1) * f t‖ₑ) + ‖m t - (∫ u, g u) * f t‖ₑ)) := by
        refine lintegral_mono fun t ↦ ?_
        have e : kdeEuclidean K h x t - f t = (kdeEuclidean g h x t - m t) +
            ((kdeEuclidean (K - g) h x t + ((∫ u, g u) - 1) * f t) +
              (m t - (∫ u, g u) * f t)) := by
          rw [kdeEuclidean_sub]
          ring
        rw [e]
        exact (eNorm_add_le _ _).trans (by
          gcongr
          exact (eNorm_add_le _ _).trans (by gcongr; exact eNorm_add_le _ _))
    _ ≤ _ := by
        rw [lintegral_add_left' hgm.eNorm, lintegral_add_left' hKf,
          lintegral_add_left' hKk.eNorm]
        gcongr

/-- For a continuous kernel `g` of compact support and a density `f`, the mean of
`∫ |f̂ - g_h ⋆ f|` tends to zero as `h → 0⁺` and `n h^d → ∞`. -/
private lemma tendsto_lintegral_lintegral_eNorm_kdeEuclidean_sub_conv {α : Type*} {l : Filter α}
    {N : α → ℕ} {h : α → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hNh : Tendsto (fun j ↦ N j * h j ^ d) l atTop) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Continuous g) (hgs : HasCompactSupport g) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : 0 ≤ᵐ[volume] f) (hf1 : ∫ x, f x = 1) :
    Tendsto (fun j ↦ ∫⁻ x, (∫⁻ t, ‖kdeEuclidean g (h j) x t -
        ∫ y, ((h j ^ d)⁻¹ • g ((h j)⁻¹ • (t - y))) * f y‖ₑ)
      ∂(Measure.pi fun _ : Fin (N j) ↦ densityLaw volume f)) l (𝓝 0) := by
  have hf := integrable_of_integral_eq_one hf1
  have hgint : Integrable g := hg.integrable_of_hasCompactSupport hgs
  obtain ⟨C, hC⟩ := hgs.exists_bound_of_continuous hg
  set c := ∫ u, ‖g u‖
  set b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun t ↦ ‖c * f t‖ₑ
  have hb : Integrable fun t ↦ c * f t := hf.const_mul c
  -- the error `r` of the approximate identity for `|g|`
  have hr := (tendsto_lintegral_eNorm_conv_sub hgint.norm hf).comp hh
  -- the bound `δ` of `g_h` divided by `n`
  set B : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((s ^ d)⁻¹ * C)
  have hδ : Tendsto (fun j ↦ (N j : ℝ≥0∞)⁻¹ * B (h j)) l (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal ((tendsto_inv_atTop_zero.comp hNh).mul_const C)
    rw [zero_mul, ENNReal.ofReal_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hNh.eventually_gt_atTop 0] with j hj
    have hN : (0 : ℝ) < N j := (Nat.cast_nonneg _).lt_of_ne fun h0 ↦ by simp [← h0] at hj
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hN.le), Function.comp_apply, mul_inv, mul_assoc]
  have hlim := ((tendsto_lintegral_min_rpow hb).comp hδ).add
    (ENNReal.Tendsto.const_mul hr (.inr (ENNReal.ofNat_ne_top (n := 4))))
  rw [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hh.eventually self_mem_nhdsWithin] with j hhj
  have hhd : ‖(h j ^ d)⁻¹‖ = (h j ^ d)⁻¹ :=
    Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (le_of_lt hhj) d))
  have hle :=
    lintegral_lintegral_eNorm_kdeEuclidean_sub_conv_le (n := N j) (h j) hg.measurable hC hf0 hf1
  rw [hhd] at hle
  exact hle

/-- Universal consistency in mean for positive bandwidths. -/
private lemma tendsto_lintegral_lintegral_eNorm_kdeEuclidean_sub_of_pos {α : Type*} {l : Filter α}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK1 : ∫ u, K u = 1) {N : α → ℕ} {h : α → ℝ}
    (hh : Tendsto h l (𝓝[>] 0)) (hNh : Tendsto (fun j ↦ N j * h j ^ d) l atTop)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf1 : ∫ x, f x = 1) :
    Tendsto (fun j ↦ ∫⁻ x, (∫⁻ t, ‖kdeEuclidean K (h j) x t - f t‖ₑ)
      ∂(Measure.pi fun _ : Fin (N j) ↦ densityLaw volume f)) l (𝓝 0) := by
  have hK := integrable_of_integral_eq_one hK1
  have hf := integrable_of_integral_eq_one hf1
  have hP := isProbabilityMeasure_densityLaw hf0 hf1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  -- approximate `K` in `L¹` by a continuous `g` of compact support
  obtain ⟨g, hgs, hgK, hg, hgint⟩ := hK.exists_hasCompactSupport_lintegral_sub_le hε4.ne'
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_lintegral_lintegral_eNorm_kdeEuclidean_sub_conv hh hNh hg hgs hf0 hf1) _ hε4,
    ENNReal.tendsto_nhds_zero.1 ((tendsto_lintegral_eNorm_conv_sub hgint hf).comp hh) _ hε4]
    with j hj₁ hj₂
  calc _ ≤ ∫⁻ x, ((∫⁻ t, ‖kdeEuclidean g (h j) x t -
          ∫ y, ((h j ^ d)⁻¹ • g ((h j)⁻¹ • (t - y))) * f y‖ₑ) + (ε / 4 + ε / 4 + ε / 4))
          ∂(Measure.pi fun _ : Fin (N j) ↦ densityLaw volume f) :=
        lintegral_mono fun x ↦
          (lintegral_eNorm_kdeEuclidean_sub_le hK1 hg.aestronglyMeasurable hf0 hf1 (h j) x).trans
            (by gcongr; exact hj₂)
    _ ≤ ε / 4 + (ε / 4 + ε / 4 + ε / 4) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        gcongr
    _ = ε := by
        rw [← add_assoc, ← add_assoc, ← two_mul, add_assoc, ← two_mul, ← add_mul]
        norm_num
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- When `h^d > 0`, the estimator for a negative bandwidth is that for `|h|` and the reflected
kernel. -/
private lemma kdeEuclidean_eq_abs_of_neg (K : EuclideanSpace ℝ (Fin d) → ℝ) {h : ℝ}
    (hh : h < 0) (hd : 0 < h ^ d) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin d)) :
    kdeEuclidean K h x t = kdeEuclidean (fun u ↦ K (-u)) |h| x t := by
  rw [kdeEuclidean_def, kdeEuclidean_def, ← abs_pow, abs_of_pos hd, abs_of_neg hh]
  simp only [inv_neg, neg_smul, neg_neg]

/-- **Universal consistency in mean of the kernel density estimator**, with extended integrals. Let
`K` be a kernel with `∫ K = 1`, not necessarily nonnegative, bounded or of compact support. For
every probability density `f` on `ℝ^d` and independent samples with density `f`,
`E ∫ |f̂ - f| → 0` along any filter on which the sample size `N` and the bandwidth `h` satisfy
`h → 0` and `N h^d → ∞`. In odd dimension these conditions make `h` eventually positive; in even
dimension `h` may be negative. -/
theorem tendsto_lintegral_lintegral_eNorm_kdeEuclidean_sub {α : Type*} {l : Filter α}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK1 : ∫ u, K u = 1) {N : α → ℕ} {h : α → ℝ}
    (hh : Tendsto h l (𝓝 0)) (hNh : Tendsto (fun j ↦ N j * h j ^ d) l atTop)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf0 : 0 ≤ᵐ[volume] f) (hf1 : ∫ x, f x = 1) :
    Tendsto (fun j ↦ ∫⁻ x, (∫⁻ t, ‖kdeEuclidean K (h j) x t - f t‖ₑ)
      ∂(Measure.pi fun _ : Fin (N j) ↦ densityLaw volume f)) l (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- on a point the estimator does not depend on the bandwidth
    have hN : Tendsto (fun j ↦ (N j : ℝ)) l atTop := by simpa using hNh
    refine (tendsto_lintegral_lintegral_eNorm_kdeEuclidean_sub_of_pos hK1
      (tendsto_inv_atTop_nhdsGT_zero.comp hN) (by simpa using hN) hf0 hf1).congr fun j ↦ ?_
    simp only [kdeEuclidean_def, pow_zero, Subsingleton.elim (_ • _ : EuclideanSpace ℝ (Fin 0)) 0]
  have hpos : ∀ᶠ j in l, 0 < h j ^ d := (hNh.eventually_gt_atTop 0).mono fun j hj ↦
    pos_of_mul_pos_right hj (Nat.cast_nonneg _)
  have hh' : Tendsto (fun j ↦ |h j|) l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using hh.abs, hpos.mono fun j hj ↦ abs_pos.2 fun h0 ↦ by simp [h0, hd.ne'] at hj⟩
  have hNh' : Tendsto (fun j ↦ N j * |h j| ^ d) l atTop :=
    hNh.congr' (hpos.mono fun j hj ↦ by beta_reduce; rw [← abs_pow, abs_of_pos hj])
  -- the error is one of the errors with bandwidth `|h|` for `K` and for the reflected kernel
  have hlim := (tendsto_lintegral_lintegral_eNorm_kdeEuclidean_sub_of_pos hK1 hh' hNh' hf0 hf1).add
    (tendsto_lintegral_lintegral_eNorm_kdeEuclidean_sub_of_pos
      ((integral_neg_eq_self K volume).trans hK1) hh' hNh' hf0 hf1)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) (hpos.mono fun j hj ↦ ?_)
  rcases le_or_gt 0 (h j) with h0 | h0
  · rw [abs_of_nonneg h0]
    exact le_self_add
  · simp only [kdeEuclidean_eq_abs_of_neg K h0 hj]
    exact le_add_self

/-- **Universal consistency in mean of the kernel density estimator** (Devroye–Lugosi, Theorem 9.2).
Let `K` be a kernel with `∫ K = 1`, not necessarily nonnegative, bounded or of compact support. If
`h n → 0` and `n (h n)^d → ∞`, then `E ∫ |f̂ₙ - f| → 0` for every
probability density `f` on `ℝ^d`, where `f̂ₙ` is the estimator of `n` independent observations with
density `f`. -/
theorem tendsto_integral_integral_abs_kde_sub {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK1 : ∫ u, K u = 1) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n ↦ n * h n ^ d) atTop atTop) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf0 : 0 ≤ᵐ[volume] f) (hf1 : ∫ x, f x = 1) :
    Tendsto (fun n ↦ ∫ x, (∫ t, |kdeEuclidean K (h n) x t - f t|)
      ∂(Measure.pi fun _ : Fin n ↦ densityLaw volume f)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_eNorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_lintegral_lintegral_eNorm_kdeEuclidean_sub hK1 hh hnh hf0 hf1)
    (fun _ ↦ zero_le) fun n ↦ ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  simpa only [Real.eNorm_abs] using eNorm_integral_le_lintegral_eNorm
    fun t ↦ |kdeEuclidean K (h n) x t - f t|

end TauCeti
