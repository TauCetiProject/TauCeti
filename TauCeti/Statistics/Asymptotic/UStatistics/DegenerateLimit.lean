/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Statistics.Samples.UStatistic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.StrongLaw
import TauCeti.Statistics.Asymptotic.UStatistics.Projection

/-!
# The limit law of a degenerate U-statistic of order two

Let `h` be a kernel on `X × X`, square integrable under `P ⊗ P`, with an expansion
`h(x, y) = ∑ⱼ λⱼ φⱼ(x) φⱼ(y)` in `L²(P ⊗ P)`, where the `φⱼ` with `λⱼ ≠ 0` are orthonormal in
`L²(P)`. If `h` is *degenerate*, that is `∫ h(x, y) dP(y) = 0` for almost every `x`, then the
U-statistic `Uₙ` of a sample of size `n` from `P` satisfies

  `n Uₙ → ∑ⱼ λⱼ (Zⱼ² - 1)` in distribution,

with independent standard normal `Zⱼ`
(`MeasureTheory.Measure.tendstoInDistribution_degenerate_uStatistic`). The functions `φⱼ`
with `λⱼ = 0` are arbitrary, so that a finite expansion can be padded with zeros.

## Proof

For a finite sum `h = ∑ᵢ aᵢ fᵢ ⊗ fᵢ` of centred functions,
`n Uₙ = (n / (n - 1)) (∑ᵢ aᵢ Sᵢ² - n⁻¹ ∑ₖ ∑ᵢ aᵢ fᵢ(xₖ)²)` with `Sᵢ = n^(-1/2) ∑ₖ fᵢ(xₖ)`. The
central limit theorem for the vector of the `Sᵢ`, the strong law of large numbers and Slutsky's
lemma give the limit `∑ᵢ aᵢ (Gᵢ² - ∫ fᵢ² dP)` for a Gaussian vector `G` with the covariances of the
`fᵢ`; the `fᵢ` need not be orthogonal here.

In general the functions `φⱼ` with `λⱼ ≠ 0` are centred, since `h` is degenerate. The remainder
`h - ∑_{j < N} λⱼ φⱼ ⊗ φⱼ` is then degenerate too, and `n` times its U-statistic has `L²` norm at
most four times that of the remainder, for every `n`. This tends to `0` as `N → ∞`, and the
converging together lemma gives the theorem.

## Main results

* `MeasureTheory.Measure.tendstoInDistribution_uStatistic_two_sum_mul`: the limit law for a kernel
  of finite rank, `∑ᵢ aᵢ fᵢ(x) fᵢ(y)` with centred `fᵢ`.
* `MeasureTheory.Measure.integral_eq_zero_of_tendsto_eLpNorm_sub_sum`: the functions `φⱼ` with
  `λⱼ ≠ 0` in the expansion of a degenerate kernel are centred.
* `MeasureTheory.Measure.tendstoInDistribution_degenerate_uStatistic`: the limit law for a
  degenerate square-integrable kernel.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §12.3,
  Theorem 12.10, p. 169.

The finite-rank case is adapted from
`CKSD.tendstoInDistribution_uStatistic_finite_rank_of_scores` of B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Asymptotics/UStatistics/Limits.lean`.
-/

public section

noncomputable section

open TauCeti MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The kernel `c f(x) f(y)` is square integrable if `f` is, or if `c = 0`. -/
private theorem memLp_mul_mul {P : Measure X} {c : ℝ} {f : X → ℝ}
    (hf : c ≠ 0 → MemLp f 2 P) :
    MemLp (fun z : X × X ↦ c * f z.1 * f z.2) 2 (P.prod P) := by
  rcases eq_or_ne c 0 with hc | hc
  · simp [hc]
  · simpa only [mul_assoc] using MemLp.const_mul ((hf hc).mul_prod (hf hc)) c

section FiniteRank

variable {κ : Type*} [Fintype κ]

omit [MeasurableSpace X] in
/-- The U-statistic of order two of the kernel `∑ᵢ aᵢ fᵢ(x) fᵢ(y)`, in terms of the normalized sums
`n^(-1/2) ∑ₖ fᵢ(xₖ)` and the average of `∑ᵢ aᵢ fᵢ²`. -/
private theorem natCast_mul_uStatistic_two_sum_mul (a : κ → ℝ) (f : κ → X → ℝ) {n : ℕ}
    (x : Fin n → X) :
    (n : ℝ) * uStatistic 2 n (fun w ↦ ∑ i, a i * f i (w 0) * f i (w 1)) x =
      (n : ℝ) / (n + -1) *
        (∑ i, a i * ((Real.sqrt n)⁻¹ * ∑ k, f i (x k)) ^ 2 -
          (∑ k, ∑ i, a i * f i (x k) ^ 2) / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hk : (fun w : Fin 2 → X ↦ ∑ i, a i * f i (w 0) * f i (w 1)) =
      ∑ i, a i • fun w : Fin 2 → X ↦ f i (w 0) * f i (w 1) := by
    ext w
    simp [mul_assoc]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hn1 : ((n * (n - 1) : ℕ) : ℝ) = n * (n + -1) := by
    rw [Nat.cast_mul, Nat.cast_pred hn, sub_eq_add_neg]
  rw [hk, uStatistic_sum, Finset.sum_comm]
  simp only [sum_div, ← sum_sub_distrib, mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uStatistic_smul, uStatistic_two_mul, ← mul_sum, ← sum_div, ← mul_sum, mul_pow, inv_pow,
    Real.sq_sqrt n.cast_nonneg, hn1]
  field_simp

/-- **The limit law of a U-statistic with a kernel of finite rank.** Let `f i` be finitely many
square-integrable functions with mean `0`, and let `G` be a Gaussian vector with mean `0` and the
covariance matrix of the `f i` under `P`. For the kernel `h(x, y) = ∑ᵢ aᵢ fᵢ(x) fᵢ(y)`, the
U-statistic `Uₙ` of a sample of size `n` from `P` satisfies `n Uₙ → ∑ᵢ aᵢ (Gᵢ² - ∫ fᵢ² dP)` in
distribution. -/
theorem tendstoInDistribution_uStatistic_two_sum_mul (P : Measure X) [IsProbabilityMeasure P]
    [DecidableEq κ] (a : κ → ℝ) {f : κ → X → ℝ} (hf : ∀ i, MemLp (f i) 2 P)
    (hf0 : ∀ i, ∫ x, f i x ∂P = 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {G : Ω' → EuclideanSpace ℝ κ}
    (hG : HasLaw G (multivariateGaussian 0 (Matrix.of fun i j ↦ cov[f i, f j; P])) μ') :
    TendstoInDistribution
      (fun (n : ℕ) x ↦ (n : ℝ) * uStatistic 2 n (fun w ↦ ∑ i, a i * f i (w 0) * f i (w 1)) x)
      atTop (fun ω ↦ ∑ i, a i * (G ω i ^ 2 - ∫ x, f i x ^ 2 ∂P))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P) μ' := by
  set ν := Measure.infinitePi fun _ : ℕ ↦ P
  have hres (n : ℕ) : MeasurePreserving (fun (ω : ℕ → X) (i : Fin n) ↦ ω i) ν
      (Measure.pi fun _ ↦ P) :=
    measurePreserving_infinitePi_pi_comp_of_injective (fun _ ↦ P) Fin.val_injective
  have hev (i : ℕ) : MeasurePreserving (fun ω : ℕ → X ↦ ω i) ν P :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i
  -- The central limit theorem for the vector of the normalized sums, on `ℕ → X`.
  have hclt := (tendstoInDistribution_inv_sqrt_smul_sum_toLp_sub_pi f hf hG).comp_hasLaw
    fun n ↦ (hres n).hasLaw
  -- The strong law of large numbers for `∑ᵢ aᵢ fᵢ²`.
  set q : X → ℝ := fun x ↦ ∑ i, a i * f i x ^ 2
  have hq : Integrable q P := integrable_finsetSum _ fun i _ ↦ (hf i).integrable_sq.const_mul _
  have hqmean : ∫ x, q x ∂P = ∑ i, a i * ∫ x, f i x ^ 2 ∂P := by
    rw [integral_finsetSum _ fun i _ ↦ (hf i).integrable_sq.const_mul _]
    simp only [integral_const_mul]
  have hlln : ∀ᵐ ω ∂ν, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, q (ω k)) / n) atTop
      (𝓝 (∑ i, a i * ∫ x, f i x ^ 2 ∂P)) := by
    filter_upwards [Probability.strong_law_ae_infinitePi P hq] with ω hω
    simpa only [hqmean, smul_eq_mul, inv_mul_eq_div] using hω
  set c : ℕ → ℝ := fun n ↦ (n : ℝ) / (n + -1)
  have hc : Tendsto c atTop (𝓝 1) := tendsto_natCast_div_add_atTop (-1)
  set Y : ℕ → (ℕ → X) → ℝ × ℝ := fun n ω ↦ (c n, (∑ k ∈ range n, q (ω k)) / n)
  have hYm (n : ℕ) : AEMeasurable (Y n) ν :=
    aemeasurable_const.prodMk ((Finset.aemeasurable_fun_sum _ fun k _ ↦
      (hq.aemeasurable.comp_quasiMeasurePreserving (hev k).quasiMeasurePreserving)).div_const _)
  have hY : TendstoInMeasure ν Y atTop fun _ ↦ (1, ∑ i, a i * ∫ x, f i x ^ 2 ∂P) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hYm n).aestronglyMeasurable)
      (hlln.mono fun ω hω ↦ hc.prodMk_nhds hω)
  have hlim := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : EuclideanSpace ℝ κ × ℝ × ℝ ↦ p.2.1 * (∑ i, a i * p.1 i ^ 2 - p.2.2))
    (by fun_prop) hY hYm
  -- Transfer the limit from `ℕ → X` to the sample spaces `Fin n → X`.
  have hUm (n : ℕ) : AEMeasurable (fun x : Fin n → X ↦ (n : ℝ) *
      uStatistic 2 n (fun w ↦ ∑ i, a i * f i (w 0) * f i (w 1)) x) (Measure.pi fun _ ↦ P) := by
    have hk : MemLp (fun z : X × X ↦ ∑ i, a i * f i z.1 * f i z.2) 2 (P.prod P) :=
      memLp_finsetSum _ fun i _ ↦ memLp_mul_mul fun _ ↦ hf i
    exact (memLp_uStatistic (hk.comp_measurePreserving
      (measurePreserving_finTwoArrow P))).aestronglyMeasurable.aemeasurable.const_mul _
  refine hlim.congr_map hUm ?_ (.of_forall fun n ↦ ?_) (Measure.map_congr (.of_forall fun ω ↦ ?_))
  · have := hG.aemeasurable
    fun_prop
  · rw [← (hres n).map_eq, AEMeasurable.map_map_of_aemeasurable
      (by rw [(hres n).map_eq]; exact hUm n) (hres n).measurable.aemeasurable]
    refine Measure.map_congr (.of_forall fun ω ↦ ?_)
    simp [natCast_mul_uStatistic_two_sum_mul, Y, c, q, hf0,
      Fin.sum_univ_eq_sum_range fun k ↦ ∑ i, a i * f i (ω k) ^ 2]
  · simp [mul_sub, sum_sub_distrib]

end FiniteRank

section Expansion

variable {P : Measure X} {h : X → X → ℝ} {lam : ℕ → ℝ} {φ : ℕ → X → ℝ}

/-- The finite expansions are square integrable. -/
private theorem memLp_sum_mul_mul (hφ : ∀ j, lam j ≠ 0 → MemLp (φ j) 2 P) (N : ℕ) :
    MemLp (fun z : X × X ↦ ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) 2 (P.prod P) :=
  memLp_finsetSum _ fun j _ ↦ memLp_mul_mul (hφ j)

/-- A limit in `L²` of finite expansions is square integrable. -/
private theorem memLp_of_tendsto_eLpNorm_sub_sum (hφ : ∀ j, lam j ≠ 0 → MemLp (φ j) 2 P)
    (hexp : Tendsto (fun N ↦ eLpNorm (fun z : X × X ↦
      h z.1 z.2 - ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) 2 (P.prod P)) atTop (𝓝 0)) :
    MemLp (uncurry h) 2 (P.prod P) := by
  obtain ⟨N, hN⟩ := (hexp.eventually_lt_const ENNReal.zero_lt_top).exists
  have hN' : MemLp (fun z : X × X ↦ h z.1 z.2 - ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) 2
      (P.prod P) := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hN
  refine (hN'.add (memLp_sum_mul_mul (lam := lam) hφ N)).ae_eq (.of_forall fun z ↦ ?_)
  simp [uncurry_def]

/-- **The factors of a degenerate kernel are centred.** Let `h = ∑ⱼ λⱼ φⱼ ⊗ φⱼ` in `L²(P ⊗ P)`,
where the `φⱼ` with `λⱼ ≠ 0` are orthonormal. If `∫ h(x, y) dP(y) = 0` for almost every `x`, then
`∫ φⱼ dP = 0` whenever `λⱼ ≠ 0`. -/
theorem integral_eq_zero_of_tendsto_eLpNorm_sub_sum [IsFiniteMeasure P]
    (hdeg : ∀ᵐ x ∂P, ∫ y, h x y ∂P = 0) (hφ : ∀ j, lam j ≠ 0 → MemLp (φ j) 2 P)
    (horth : ∀ i j, lam i ≠ 0 → lam j ≠ 0 → ∫ x, φ i x * φ j x ∂P = if i = j then 1 else 0)
    (hexp : Tendsto (fun N ↦ eLpNorm (fun z : X × X ↦
      h z.1 z.2 - ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) 2 (P.prod P)) atTop (𝓝 0))
    {j : ℕ} (hj : lam j ≠ 0) : ∫ x, φ j x ∂P = 0 := by
  have hh := memLp_of_tendsto_eLpNorm_sub_sum hφ hexp
  -- Compare the integrals against `φⱼ(x)` of `h` and of its finite expansions.
  have hg : MemLp (fun z : X × X ↦ φ j z.1) 2 (P.prod P) := (hφ j hj).comp_fst P
  have hlim : Tendsto (fun N ↦ ∫ z : X × X, φ j z.1 *
      ∑ i ∈ range N, lam i * φ i z.1 * φ i z.2 ∂(P.prod P)) atTop
      (𝓝 (∫ z : X × X, φ j z.1 * h z.1 z.2 ∂(P.prod P))) := by
    refine Lp.tendsto_integral_mul_of_tendsto_eLpNorm_sub (p := 2) (q := 2) (c := fun _ z ↦ φ j z.1)
      (C := (eLpNorm (fun z : X × X ↦ φ j z.1) 2 (P.prod P)).toNNReal)
      (fun _ ↦ (ENNReal.coe_toNNReal hg.eLpNorm_ne_top).ge) (fun _ ↦ tendsto_const_nhds)
      (fun N ↦ memLp_sum_mul_mul hφ N) hh (hexp.congr fun N ↦ ?_)
    rw [eLpNorm_sub_comm]
    simp only [Pi.sub_def, uncurry_def]
  have hzero : ∫ z : X × X, φ j z.1 * h z.1 z.2 ∂(P.prod P) = 0 := by
    refine (integral_prod _ (hg.integrable_mul hh)).trans
      (integral_eq_zero_of_ae (hdeg.mono fun x hx ↦ ?_))
    simp only [Pi.mul_apply, uncurry_apply_pair, Pi.zero_apply]
    rw [integral_const_mul, hx, mul_zero]
  have hterm (i : ℕ) : ∫ z : X × X, φ j z.1 * (lam i * φ i z.1 * φ i z.2) ∂(P.prod P) =
      if i = j then lam j * ∫ x, φ j x ∂P else 0 := by
    have heq (z : X × X) : φ j z.1 * (lam i * φ i z.1 * φ i z.2) =
        lam i * (φ i z.1 * φ j z.1) * φ i z.2 := by ring
    simp only [heq]
    rw [integral_prod_mul (fun x ↦ lam i * (φ i x * φ j x)) (φ i), integral_const_mul]
    rcases eq_or_ne (lam i) 0 with hi | hi
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hi, hij]
    · rw [horth i j hi hj]
      split_ifs with hij
      · rw [hij, mul_one]
      · simp
  have hfin : ∀ᶠ N in atTop, lam j * ∫ x, φ j x ∂P =
      ∫ z : X × X, φ j z.1 * ∑ i ∈ range N, lam i * φ i z.1 * φ i z.2 ∂(P.prod P) := by
    filter_upwards [eventually_gt_atTop j] with N hN
    simp only [mul_sum]
    refine .trans ?_ (integral_finsetSum _ fun i _ ↦
      hg.integrable_mul (memLp_mul_mul (hφ i))).symm
    simp only [Pi.mul_apply, hterm, sum_ite_eq', mem_range, hN, ite_true]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' hfin) (hzero ▸ hlim)
  exact (mul_eq_zero.1 this).resolve_left hj

/-- An L² limit of symmetric finite expansions is symmetric almost everywhere. -/
private theorem ae_swap_eq_of_tendsto_eLpNorm_sub_sum
    (hexp : Tendsto (fun N ↦ eLpNorm (fun z : X × X ↦
      h z.1 z.2 - ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) 2 (P.prod P)) atTop (𝓝 0)) :
    ∀ᵐ z ∂(P.prod P), h z.2 z.1 = h z.1 z.2 := by
  by_cases hP : SFinite P
  case neg => simp [Measure.prod_eq_zero_of_not_sfinite hP]
  have hlim : TendstoInMeasure (P.prod P)
      (fun N z ↦ ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) atTop (uncurry h) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hexp.congr fun N ↦ ?_)
    rw [eLpNorm_sub_comm]
    simp only [Pi.sub_def, uncurry_def]
  have hswap := hlim.comp_of_measure_preimage_le
    (measurePreserving_swap (μ := P) (ν := P)).measure_preimage_le
  refine tendstoInMeasure_ae_unique (hswap.congr_left fun N ↦ .of_forall fun z ↦ ?_) hlim
  simp only [comp_apply, Prod.fst_swap, Prod.snd_swap, mul_right_comm]

/-- The remainders of the expansion of a degenerate kernel are degenerate in both variables. -/
private theorem ae_integral_sub_sum_eq_zero [IsFiniteMeasure P]
    (hdeg : ∀ᵐ x ∂P, ∫ y, h x y ∂P = 0) (hφ : ∀ j, lam j ≠ 0 → MemLp (φ j) 2 P)
    (horth : ∀ i j, lam i ≠ 0 → lam j ≠ 0 → ∫ x, φ i x * φ j x ∂P = if i = j then 1 else 0)
    (hexp : Tendsto (fun N ↦ eLpNorm (fun z : X × X ↦
      h z.1 z.2 - ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) 2 (P.prod P)) atTop (𝓝 0)) (N : ℕ) :
    (∀ᵐ x ∂P, ∫ y, (h x y - ∑ j ∈ range N, lam j * φ j x * φ j y) ∂P = 0) ∧
      ∀ᵐ y ∂P, ∫ x, (h x y - ∑ j ∈ range N, lam j * φ j x * φ j y) ∂P = 0 := by
  have hh := memLp_of_tendsto_eLpNorm_sub_sum hφ hexp
  have hint (c : ℕ → ℝ) (j : ℕ) : Integrable (fun y ↦ lam j * c j * φ j y) P := by
    rcases eq_or_ne (lam j) 0 with hj | hj
    · simp [hj]
    · exact ((hφ j hj).integrable one_le_two).const_mul _
  have hsum (c : ℕ → ℝ) : ∫ y, ∑ j ∈ range N, lam j * c j * φ j y ∂P = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ hint c j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_ne (lam j) 0 with hj | hj
    · simp [hj]
    · rw [integral_const_mul, integral_eq_zero_of_tendsto_eLpNorm_sub_sum hdeg hφ horth hexp hj,
        mul_zero]
  have hfst : ∀ᵐ x ∂P, ∫ y, (h x y - ∑ j ∈ range N, lam j * φ j x * φ j y) ∂P = 0 := by
    filter_upwards [hdeg, (hh.integrable one_le_two).prod_right_ae] with x hx hxi
    exact (integral_sub hxi (integrable_finsetSum _ fun j _ ↦ hint (φ · x) j)).trans
      (by simp only [uncurry_apply_pair, hx, hsum (φ · x), sub_zero])
  refine ⟨hfst, ?_⟩
  have hsymm := ae_swap_eq_of_tendsto_eLpNorm_sub_sum hexp
  filter_upwards [hfst, Measure.ae_ae_of_ae_prod hsymm] with y hy hys
  rw [← hy]
  refine integral_congr_ae (hys.mono fun x hx ↦ ?_)
  simp only [hx, mul_right_comm]

variable [IsProbabilityMeasure P]

/-- The limit law of the truncated expansion: its functions with `λⱼ ≠ 0` are orthonormal and
centred, so the Gaussian vector of the finite-rank limit has independent standard coordinates. -/
private theorem tendstoInDistribution_uStatistic_sum_range
    (hdeg : ∀ᵐ x ∂P, ∫ y, h x y ∂P = 0) (hφ : ∀ j, lam j ≠ 0 → MemLp (φ j) 2 P)
    (horth : ∀ i j, lam i ≠ 0 → lam j ≠ 0 → ∫ x, φ i x * φ j x ∂P = if i = j then 1 else 0)
    (hexp : Tendsto (fun N ↦ eLpNorm (fun z : X × X ↦
      h z.1 z.2 - ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) 2 (P.prod P)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Zs : ℕ → Ω' → ℝ} (hZs : iIndepFun Zs μ') (hZlaw : ∀ j, HasLaw (Zs j) (gaussianReal 0 1) μ')
    (N : ℕ) :
    TendstoInDistribution (fun (n : ℕ) x ↦ (n : ℝ) *
        uStatistic 2 n (fun w ↦ ∑ j ∈ range N, lam j * φ j (w 0) * φ j (w 1)) x)
      atTop (fun ω ↦ ∑ j ∈ range N, lam j * (Zs j ω ^ 2 - 1))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P) μ' := by
  set s : Finset ℕ := (range N).filter (lam · ≠ 0)
  have hs (i : s) : lam i ≠ 0 := (mem_filter.1 i.property).2
  have hsum (F : ℕ → ℝ) : ∑ i : s, lam i * F i = ∑ j ∈ range N, lam j * F j := by
    rw [sum_coe_sort s fun j ↦ lam j * F j]
    exact sum_filter_of_ne fun j _ hj ↦ left_ne_zero_of_mul hj
  have hmean (i : s) : ∫ x, φ i x ∂P = 0 :=
    integral_eq_zero_of_tendsto_eLpNorm_sub_sum hdeg hφ horth hexp (hs i)
  have hcov : (Matrix.of fun i j : s ↦ cov[φ i, φ j; P]) = 1 := by
    ext i j
    rw [Matrix.of_apply, covariance_eq_sub (hφ i (hs i)) (hφ j (hs j)), hmean, zero_mul, sub_zero,
      Matrix.one_apply]
    simpa only [Pi.mul_apply, Subtype.coe_inj] using horth i j (hs i) (hs j)
  have hG : HasLaw (fun ω ↦ WithLp.toLp 2 fun i : s ↦ Zs i ω)
      (multivariateGaussian 0 (Matrix.of fun i j : s ↦ cov[φ i, φ j; P])) μ' := by
    rw [hcov, multivariateGaussian_zero_one]
    exact TauCeti.Probability.measurePreserving_toLp_pi_gaussianReal.hasLaw.fun_comp
      ((hZs.precomp Subtype.val_injective).hasLaw_pi fun i : s ↦ hZlaw i)
  have hsq (i : s) : ∫ x, φ i x ^ 2 ∂P = 1 := by
    simpa only [sq, ite_true] using horth i i (hs i) (hs i)
  have hker (x y : X) : ∑ i : s, lam i * (φ i x * φ i y) =
      ∑ j ∈ range N, lam j * (φ j x * φ j y) := hsum fun j ↦ φ j x * φ j y
  have hlim (ω : Ω') : ∑ i : s, lam i * (Zs i ω ^ 2 - 1) =
      ∑ j ∈ range N, lam j * (Zs j ω ^ 2 - 1) := hsum fun j ↦ Zs j ω ^ 2 - 1
  have := tendstoInDistribution_uStatistic_two_sum_mul P (fun i : s ↦ lam i)
    (fun i ↦ hφ i (hs i)) hmean hG
  simpa only [hsq, mul_assoc, hker, hlim] using this

variable (P) in
/-- **The limit law of a degenerate U-statistic of order two.** Let `h = ∑ⱼ λⱼ φⱼ ⊗ φⱼ` in
`L²(P ⊗ P)`, where the `φⱼ` with `λⱼ ≠ 0` are square integrable and orthonormal, and let
`∫ h(x, y) dP(y) = 0` for almost every `x`. If the `Zⱼ` are independent standard normal and
`W = ∑ⱼ λⱼ (Zⱼ² - 1)` in `L²`, then the U-statistic `Uₙ` of a sample of size `n` from `P` satisfies
`n Uₙ → W` in distribution.

The first limit makes `h` square integrable and almost everywhere symmetric, and the second one
makes `W` almost everywhere measurable, so none of this is assumed. -/
theorem tendstoInDistribution_degenerate_uStatistic
    (hdeg : ∀ᵐ x ∂P, ∫ y, h x y ∂P = 0) (hφ : ∀ j, lam j ≠ 0 → MemLp (φ j) 2 P)
    (horth : ∀ i j, lam i ≠ 0 → lam j ≠ 0 → ∫ x, φ i x * φ j x ∂P = if i = j then 1 else 0)
    (hexp : Tendsto (fun N ↦ eLpNorm (fun z : X × X ↦
      h z.1 z.2 - ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) 2 (P.prod P)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Zs : ℕ → Ω' → ℝ} (hZs : iIndepFun Zs μ') (hZlaw : ∀ j, HasLaw (Zs j) (gaussianReal 0 1) μ')
    {W : Ω' → ℝ} (hW : Tendsto (fun N ↦ eLpNorm (fun ω ↦
      W ω - ∑ j ∈ range N, lam j * (Zs j ω ^ 2 - 1)) 2 μ') atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) x ↦ (n : ℝ) * uStatistic 2 n (fun y ↦ h (y 0) (y 1)) x)
      atTop W (fun n ↦ Measure.pi fun _ : Fin n ↦ P) μ' := by
  have hh := memLp_of_tendsto_eLpNorm_sub_sum hφ hexp
  have hWZ : TendstoInDistribution (fun N ω ↦ ∑ j ∈ range N, lam j * (Zs j ω ^ 2 - 1)) atTop W
      (fun _ ↦ μ') μ' := by
    refine (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (hW.congr fun N ↦ ?_)).tendstoInDistribution fun N ↦ ?_
    · rw [← eLpNorm_neg]
      simp only [Pi.neg_def, Pi.sub_def, neg_sub]
    · have := fun j ↦ (hZlaw j).aemeasurable
      fun_prop
  have hH : MemLp (fun w : Fin 2 → X ↦ h (w 0) (w 1)) 2 (Measure.pi fun _ ↦ P) :=
    hh.comp_measurePreserving (measurePreserving_finTwoArrow P)
  refine .of_tendsto_limsup_measure_dist hWZ
    (fun n ↦ (memLp_uStatistic hH).aestronglyMeasurable.aemeasurable.const_mul _)
    (Frequently.of_forall fun N ↦
      tendstoInDistribution_uStatistic_sum_range hdeg hφ horth hexp hZs hZlaw N) fun ε hε ↦ ?_
  -- Chebyshev's inequality for the U-statistic of the remainder of the expansion.
  set e : ℕ → ℝ≥0∞ := fun N ↦ eLpNorm (fun z : X × X ↦
    h z.1 z.2 - ∑ j ∈ range N, lam j * φ j z.1 * φ j z.2) 2 (P.prod P)
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hbound : Tendsto (fun N ↦ (ENNReal.ofReal ε)⁻¹ ^ 2 * (4 * e N) ^ 2) atTop (𝓝 0) := by
    have h4 : Tendsto (fun N ↦ 4 * e N) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hexp (.inr ENNReal.ofNat_ne_top)
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) h4)
      (.inr (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hε')))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ zero_le) fun N ↦ limsup_le_of_le (by isBoundedDefault) (.of_forall fun n ↦ ?_)
  have hdegN := ae_integral_sub_sum_eq_zero hdeg hφ horth hexp N
  have hnorm := eLpNorm_natCast_mul_uStatistic_two_le_of_degenerate P
    (r := fun x y ↦ h x y - ∑ j ∈ range N, lam j * φ j x * φ j y)
    hdegN.1 hdegN.2 n
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm (Measure.pi fun _ : Fin n ↦ P) two_ne_zero
    ENNReal.ofNat_ne_top (f := fun x ↦ (n : ℝ) * uStatistic 2 n
      (fun w ↦ h (w 0) (w 1) - ∑ j ∈ range N, lam j * φ j (w 0) * φ j (w 1)) x) hε'
    fun h' ↦ absurd h' ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at hcheb
  refine le_trans (measure_mono fun x hx ↦ ?_) (hcheb.trans (by gcongr; exact hnorm))
  have hsub : uStatistic 2 n
      (fun w ↦ h (w 0) (w 1) - ∑ j ∈ range N, lam j * φ j (w 0) * φ j (w 1)) x =
      uStatistic 2 n (fun w ↦ h (w 0) (w 1)) x -
        uStatistic 2 n (fun w ↦ ∑ j ∈ range N, lam j * φ j (w 0) * φ j (w 1)) x :=
    uStatistic_sub _ _ x
  rw [Set.mem_ofPred_eq, hsub, mul_sub, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [Set.mem_ofPred_eq, Real.dist_eq, Real.norm_eq_abs] using hx

end Expansion

end MeasureTheory.Measure
