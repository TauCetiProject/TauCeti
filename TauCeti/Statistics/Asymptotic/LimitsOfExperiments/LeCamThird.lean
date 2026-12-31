/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Measure.Contiguity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Tilted
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Statistics.Asymptotic.LimitsOfExperiments.LeCamFirst

/-!
# Le Cam's third lemma

Let `P n`, `Q n` be probability measures on measurable spaces `Ω n`, and let `X n` be random
elements of a metric space, defined on `Ω n`. Le Cam's third lemma computes the limit law of `X n`
under `Q n` from the limit law of the pair `(X n, dQ n / dP n)` under `P n`. If this pair converges
in law to `(Z, V)`, defined on a probability space with measure `μ`, and `Q` is contiguous with
respect to `P`, then `V` is a probability density with respect to `μ`, up to its values on a null
set, and `X n` converges in law under `Q n` to the law of `Z` under `V μ`. In terms of the joint law
`J` of `(Z, V)`, this limit law is `B ↦ ∫ 1_B(z) v dJ(z, v)`. The measures `Q n` need not be
absolutely continuous with respect to `P n`.

If `V = exp Λ` with `(Z, Λ)` jointly Gaussian, the density `V` translates `Z` by its covariance `τ`
with `Λ`, so that `X n` converges in law to `Z + τ` under `Q n`. In particular, in a locally
asymptotically normal family with information matrix `I`, the central sequence has the limit law
`N(I h, I)` under the local alternative `h`.

The proof is a Fatou argument: for bounded continuous `f ≥ 0`, the lower limit of
`∫ f(X n) dQ n ≥ ∫ f(X n) (dQ n / dP n) dP n` is at least `∫ f(Z) V dμ`. Since `V μ` is a
probability measure, this gives convergence in law.

## Main results

* `TauCeti.tendstoInDistribution_withDensity_of_rnDeriv`: the lemma along an arbitrary filter, when
  the limit `V` of the likelihood ratios is a probability density.
* `TauCeti.IsContiguous.isProbabilityMeasure_withDensity`: for contiguous sequences it is one.
* `TauCeti.tendstoInDistribution_leCam_third`: Le Cam's third lemma.
* `TauCeti.tendstoInDistribution_add_const_of_hasGaussianLaw`: the Gaussian form in a separable
  normed space.
* `TauCeti.tendstoInDistribution_leCam_third_gaussian`: the Gaussian form in `ℝᵏ`, with the
  covariance given by its coordinates.
* `TauCeti.tendstoInDistribution_centralSequence`: the central sequence under local alternatives.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 6.6 and
  Example 6.7, p. 90.
* A. W. van der Vaart, J. A. Wellner, *Weak Convergence and Empirical Processes*, second edition,
  Springer, 2023, Theorem 3.11.7, p. 552.

B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), has a version for sequences in
`CKSD/Asymptotics/LAN/LikelihoodLimit.lean` (`tendstoInDistribution_of_joint_rnDeriv`), with a proof
by truncation of the likelihood ratios.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {l : Filter ι}
  {P Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]

/-! ### The general form -/

section General

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Le Cam's third lemma along a filter.** Let `(X i, dQ i / dP i)` converge in law under `P i` to
`(Z, V)`, a pair defined on a space with probability measure `μ`. If `V μ` is a probability measure,
then `X i` converges in law under `Q i` to `Z` under `V μ`. -/
theorem tendstoInDistribution_withDensity_of_rnDeriv {X : ∀ i, Ω i → E}
    (hX : ∀ i, AEMeasurable (X i) (Q i)) {Z : Ω' → E} {V : Ω' → ℝ}
    (h : TendstoInDistribution (fun i ω ↦ (X i ω, ((Q i).rnDeriv (P i) ω).toReal)) l
      (fun ω ↦ (Z ω, V ω)) P μ)
    [IsProbabilityMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (V ω))] :
    TendstoInDistribution X l Z Q (μ.withDensity fun ω ↦ ENNReal.ofReal (V ω)) := by
  have hZV := h.aemeasurable_limit
  have hVm : AEMeasurable (fun ω ↦ ENNReal.ofReal (V ω)) μ := hZV.snd.ennreal_ofReal
  have hZ : AEMeasurable Z (μ.withDensity fun ω ↦ ENNReal.ofReal (V ω)) :=
    hZV.fst.mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨hX, hZ, tendsto_probabilityMeasure_of_forall_le_liminf_lintegral fun f ↦ ?_⟩
  simp only [Measure.coe_toProbabilityMeasure]
  have hf : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  -- Fatou's lemma for the weakly convergent laws of the pairs and the integrand `v⁺ f(x)`.
  have hcont : Continuous fun p : E × ℝ ↦ ((p.2.toNNReal * f p.1 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp (by fun_prop)
  have hfatou := le_liminf_lintegral_of_tendsto_probabilityMeasure hcont.lowerSemicontinuous
    h.tendsto
  simp only [Measure.coe_toProbabilityMeasure, ENNReal.coe_mul] at hfatou
  have hlim : ∫⁻ p, (p.2.toNNReal : ℝ≥0∞) * f p.1 ∂μ.map (fun ω ↦ (Z ω, V ω)) =
      ∫⁻ x, f x ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (V ω)).map Z := by
    rw [lintegral_map' (by fun_prop) hZV, lintegral_map' hf.aemeasurable hZ]
    exact (lintegral_withDensity_eq_lintegral_mul₀ hVm (hf.comp_aemeasurable hZV.fst)).symm
  have hle (i : ι) : ∫⁻ p, (p.2.toNNReal : ℝ≥0∞) * f p.1
      ∂(P i).map (fun ω ↦ (X i ω, ((Q i).rnDeriv (P i) ω).toReal)) ≤
        ∫⁻ x, f x ∂(Q i).map (X i) := by
    have hXi := h.forall_aemeasurable i
    rw [lintegral_map' (by fun_prop) hXi, lintegral_map' hf.aemeasurable (hX i)]
    calc ∫⁻ ω, (((Q i).rnDeriv (P i) ω).toReal.toNNReal : ℝ≥0∞) * f (X i ω) ∂P i
        = ∫⁻ ω, (Q i).rnDeriv (P i) ω * f (X i ω) ∂P i := by
          refine lintegral_congr_ae ?_
          filter_upwards [(Q i).rnDeriv_ne_top (P i)] with ω hω
          exact congrArg (· * _) (ENNReal.ofReal_toReal hω)
      _ = ∫⁻ ω, f (X i ω) ∂(P i).withDensity ((Q i).rnDeriv (P i)) :=
          (lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv _ _).aemeasurable
            (hf.comp_aemeasurable hXi.fst)).symm
      _ ≤ ∫⁻ ω, f (X i ω) ∂Q i :=
          lintegral_mono' (Measure.withDensity_rnDeriv_le _ _) le_rfl
  exact hlim.symm.trans_le (hfatou.trans (liminf_le_liminf (.of_forall hle)))

/-- **The limit of the likelihood ratios of a contiguous sequence is a probability density.** If `Q`
is contiguous with respect to `P` and `dQ n / dP n` converges in law under `P n` to a real random
variable `V` with probability measure `μ`, then `V μ` is a probability measure. -/
theorem IsContiguous.isProbabilityMeasure_withDensity {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hPQ : IsContiguous atTop P Q) {V : Ω' → ℝ}
    (h : TendstoInDistribution (fun n ω ↦ ((Q n).rnDeriv (P n) ω).toReal) atTop V P μ) :
    IsProbabilityMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (V ω)) := by
  have hV := h.aemeasurable_limit
  have hlim : Tendsto (fun n ↦ (P n).likelihoodRatioLaw (Q n)) atTop
      (𝓝 (μ.map V).toProbabilityMeasure) := by
    refine h.tendsto.congr fun n ↦ Subtype.ext ?_
    exact (Measure.coe_likelihoodRatioLaw (P n) (Q n)).symm
  have hmean := (isContiguous_iff_forall_mapClusterPt_integral_eq_one P Q).1 hPQ _
    hlim.mapClusterPt
  rw [Measure.coe_toProbabilityMeasure, integral_map hV (by fun_prop)] at hmean
  have hnn : 0 ≤ᵐ[μ] V := by
    have h0 := Measure.ae_nonneg_of_tendsto_likelihoodRatioLaw hlim
    rw [Measure.coe_toProbabilityMeasure] at h0
    exact ae_of_ae_map hV h0
  refine ⟨?_⟩
  rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal
    (.of_integral_ne_zero (by rw [hmean]; exact one_ne_zero)) hnn, hmean, ENNReal.ofReal_one]

/-- **Le Cam's third lemma.** Let `Q` be contiguous with respect to `P`, and let
`(X n, dQ n / dP n)` converge in law under `P n` to `(Z, V)`, a pair defined on a space with
probability measure `μ`. Then `V μ` is a probability measure, and `X n` converges in law under `Q n`
to `Z` under `V μ`. -/
theorem tendstoInDistribution_leCam_third {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hPQ : IsContiguous atTop P Q) {X : ∀ n, Ω n → E} (hX : ∀ n, AEMeasurable (X n) (Q n))
    {Z : Ω' → E} {V : Ω' → ℝ}
    (h : TendstoInDistribution (fun n ω ↦ (X n ω, ((Q n).rnDeriv (P n) ω).toReal)) atTop
      (fun ω ↦ (Z ω, V ω)) P μ) :
    ∃ _ : IsProbabilityMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (V ω)),
      TendstoInDistribution X atTop Z Q (μ.withDensity fun ω ↦ ENNReal.ofReal (V ω)) :=
  have hV : TendstoInDistribution (fun n ω ↦ ((Q n).rnDeriv (P n) ω).toReal) atTop V P μ :=
    h.continuous_comp (g := Prod.snd (α := E) (β := ℝ)) continuous_snd
  have := hPQ.isProbabilityMeasure_withDensity hV
  ⟨this, tendstoInDistribution_withDensity_of_rnDeriv hX h⟩

end General

/-! ### The Gaussian form -/

section Gaussian

/-- **Le Cam's third lemma, Gaussian form.** Let `(X i, dQ i / dP i)` converge in law under `P i` to
`(Z, exp Λ)` with `(Z, Λ)` jointly Gaussian, `Z` in a separable normed space, and
`E Λ = -Var Λ / 2`. If `τ` is the covariance of `Z` and `Λ`, that is `cov(L Z, Λ) = L τ` for every
continuous linear form `L`, then `X i` converges in law under `Q i` to `Z + τ`. -/
theorem tendstoInDistribution_add_const_of_hasGaussianLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : ∀ i, Ω i → E} (hX : ∀ i, AEMeasurable (X i) (Q i)) {Z : Ω' → E} {Λ : Ω' → ℝ}
    (hG : HasGaussianLaw (fun ω ↦ (Z ω, Λ ω)) μ) (hΛ : μ[Λ] = -(Var[Λ; μ] / 2))
    (h : TendstoInDistribution (fun i ω ↦ (X i ω, ((Q i).rnDeriv (P i) ω).toReal)) l
      (fun ω ↦ (Z ω, Real.exp (Λ ω))) P μ)
    {τ : E} (hτ : ∀ L : StrongDual ℝ E, cov[fun ω ↦ L (Z ω), Λ; μ] = L τ) :
    TendstoInDistribution X l (fun ω ↦ Z ω + τ) Q μ := by
  have htilt : μ.tilted Λ = μ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (Λ ω)) := by
    simp only [hG.snd.tilted_eq_withDensity, hΛ, neg_add_cancel, Real.exp_zero, div_one]
  have hprob : IsProbabilityMeasure (μ.tilted Λ) := hG.tilted.isProbabilityMeasure
  rw [htilt] at hprob
  refine (tendstoInDistribution_withDensity_of_rnDeriv hX h).congr_map hX
    (hG.fst.aemeasurable.add_const τ) (.of_forall fun _ ↦ rfl) ?_
  rw [← htilt, hG.map_tilted_eq_map_add_const hτ]

variable {k : Type*}

/-- **Le Cam's third lemma, Gaussian form in `ℝᵏ`.** Let `(S i, dQ i / dP i)` converge in law under
`P i` to `(S₀, exp Λ)` with `(S₀, Λ)` jointly Gaussian and `E Λ = -Var Λ / 2`, and let `τ` have the
coordinates `τ j = cov(S₀ j, Λ)`. Then `S i` converges in law under `Q i` to `S₀ + τ`. -/
theorem tendstoInDistribution_leCam_third_gaussian [Finite k] {S : ∀ i, Ω i → EuclideanSpace ℝ k}
    (hS : ∀ i, AEMeasurable (S i) (Q i)) {S₀ : Ω' → EuclideanSpace ℝ k} {Λ : Ω' → ℝ}
    (hG : HasGaussianLaw (fun ω ↦ (S₀ ω, Λ ω)) μ) (hΛ : μ[Λ] = -(Var[Λ; μ] / 2))
    (h : TendstoInDistribution (fun i ω ↦ (S i ω, ((Q i).rnDeriv (P i) ω).toReal)) l
      (fun ω ↦ (S₀ ω, Real.exp (Λ ω))) P μ)
    {τ : EuclideanSpace ℝ k} (hτ : ∀ j, cov[fun ω ↦ S₀ ω j, Λ; μ] = τ j) :
    TendstoInDistribution S l (fun ω ↦ S₀ ω + τ) Q μ := by
  have := Fintype.ofFinite k
  refine tendstoInDistribution_add_const_of_hasGaussianLaw hS hG hΛ h fun L ↦ ?_
  have ⟨a, ha⟩ : ∃ a : k → ℝ, ∀ x, L x = ∑ j, a j * x j := by
    refine ⟨fun j ↦ L (EuclideanSpace.basisFun k ℝ j), fun x ↦ ?_⟩
    conv_lhs => rw [← (EuclideanSpace.basisFun k ℝ).sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr, mul_comm]
  have hj (j : k) : MemLp (fun ω ↦ S₀ ω j) 2 μ :=
    (hG.fst.map_fun (EuclideanSpace.proj j)).memLp_two
  simp only [ha]
  rw [covariance_fun_sum_left (fun j ↦ (hj j).const_mul _) hG.snd.memLp_two]
  simp only [covariance_const_mul_left, hτ]

/-- **The central sequence under local alternatives.** Let `Δ i` converge in law under `P i` to
`N(0, I)`, and let `dQ i / dP i - exp (⟪h, Δ i⟫ - ⟪h, I h⟫ / 2)` tend to `0` in `P i`-probability,
the asymptotic expansion of the likelihood ratios in a locally asymptotically normal family. Then
`Δ i` converges in law under `Q i` to `N(I h, I)`. -/
theorem tendstoInDistribution_centralSequence [Fintype k] [DecidableEq k] {I : Matrix k k ℝ}
    (hI : I.PosSemidef) (h : EuclideanSpace ℝ k) {Δ : ∀ i, Ω i → EuclideanSpace ℝ k}
    (hΔQ : ∀ i, AEMeasurable (Δ i) (Q i))
    (hΔ : TendstoInDistribution Δ l id P (multivariateGaussian 0 I))
    (hLR : TendstoInProbability P (fun i ω ↦ ((Q i).rnDeriv (P i) ω).toReal -
      Real.exp (⟪h, Δ i ω⟫ - ⟪h, I.toEuclideanLin h⟫ / 2)) l 0) :
    TendstoInDistribution Δ l id Q (multivariateGaussian (I.toEuclideanLin h) I) := by
  have hcov (x y : EuclideanSpace ℝ k) :
      cov[fun z ↦ ⟪x, z⟫, fun z ↦ ⟪y, z⟫; multivariateGaussian 0 I] = ⟪x, I.toEuclideanLin y⟫ := by
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hI]
    exact (Matrix.inner_toEuclideanCLM I x y).symm
  set c := ⟪h, I.toEuclideanLin h⟫ / 2 with hc
  -- The joint limit of the central sequence and the likelihood ratios.
  have hjoint : TendstoInDistribution (fun i ω ↦ (Δ i ω, ((Q i).rnDeriv (P i) ω).toReal)) l
      (fun x ↦ (x, Real.exp (⟪h, x⟫ - c))) P (multivariateGaussian 0 I) := by
    refine (hΔ.continuous_comp (g := fun x ↦ (x, Real.exp (⟪h, x⟫ - c)))
      (by fun_prop)).of_tendstoInProbability_dist (fun i ↦ (hΔ.forall_aemeasurable i).prodMk
        (Measure.measurable_rnDeriv _ _).ennreal_toReal.aemeasurable) ?_
    simpa [tendstoInProbability_iff_dist, Prod.dist_eq, Real.dist_eq] using hLR
  have hint : Integrable (fun x ↦ ⟪h, x⟫) (multivariateGaussian 0 I) :=
    (innerSL ℝ h).integrable_comp IsGaussian.integrable_id
  have hmean : ∫ x, ⟪h, x⟫ ∂multivariateGaussian 0 I = 0 := by
    simpa using (innerSL ℝ h).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 I))
  have hG : HasGaussianLaw (fun x ↦ (x, ⟪h, x⟫ - c)) (multivariateGaussian 0 I) := by
    have hlin : HasGaussianLaw (fun x ↦ (x, ⟪h, x⟫)) (multivariateGaussian 0 I) :=
      IsGaussian.hasGaussianLaw_id.map_fun ((ContinuousLinearMap.id ℝ _).prod (innerSL ℝ h))
    simpa [sub_eq_add_neg] using hlin.add_const ((0 : EuclideanSpace ℝ k), -c)
  have hmain := tendstoInDistribution_add_const_of_hasGaussianLaw hΔQ hG
    (by
      rw [integral_sub hint (integrable_const c), hmean,
        variance_sub_const hint.aestronglyMeasurable, ← covariance_self (by fun_prop), hcov]
      simp [hc])
    hjoint (τ := I.toEuclideanLin h) fun L ↦ by
      obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ k)).surjective L
      simpa [covariance_sub_const_right hint] using hcov v h
  refine hmain.congr_map hΔQ aemeasurable_id (.of_forall fun _ ↦ rfl) ?_
  rw [Measure.map_id, ← add_zero (I.toEuclideanLin h),
    ← Probability.map_const_add_multivariateGaussian]
  simp [add_comm]

end Gaussian

end TauCeti
