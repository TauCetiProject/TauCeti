/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Statistics.Spatial.Kriging.Simple
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Conditional.Residual
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Conditional
import TauCeti.Probability.Moments.CondVar
import TauCeti.Statistics.Spatial.Kriging.Projection

/-!
# Simple kriging as Gaussian conditioning

Let `ψ` be a real random variable and `Y = (Yᵢ)` finitely many real observations. The best affine
predictor `c + ∑ wᵢ Yᵢ` of `ψ` (`TauCeti.IsBestAffinePredictor`) depends only on means and
covariances, while the best predictor among all square-integrable functions of the observations is
the conditional mean `E[ψ | Y]`. When `(ψ, Y)` is jointly Gaussian the two agree: the error of a
best affine predictor is uncorrelated with the observations, hence independent of them, so the
predictor is the conditional mean and the conditional variance is the constant mean squared error.
No nonsingularity of the covariance matrix of the observations is needed for this. The statements
about conditional expectations assume that each `Yᵢ` is measurable, since `σ(Y)` must be a
sub-σ-algebra of the ambient one.

For a Gaussian field `Z` with nonsingular observation covariance matrix `𝐊 = obsCov P Z x`,
`𝐤 = crossCov P Z x x₀`, `𝐦` the vector of means at the sites and `k₀ = Var Z(x₀)`, this gives the
simple kriging formulas `E[Z(x₀) | 𝐙] = m(x₀) + 𝐤ᵀ𝐊⁻¹(𝐙 − 𝐦)` and
`Var[Z(x₀) | 𝐙] = k₀ − 𝐤ᵀ𝐊⁻¹𝐤`.

## Main results

* `TauCeti.IsBestAffinePredictor.indepFun_sub`: for jointly Gaussian `(ψ, Y)`, the error of a best
  affine predictor is independent of the observations.
* `TauCeti.IsBestAffinePredictor.condExp_ae_eq`, `TauCeti.IsBestAffinePredictor.condVar_ae_eq`: for
  jointly Gaussian `(ψ, Y)`, a best affine predictor is the conditional mean of `ψ` given `Y`, and
  its mean squared error is the conditional variance.
* `TauCeti.IsBestAffinePredictor.condDistrib_ae_eq`: the conditional law of `ψ` given `Y` is
  Gaussian with this mean and variance.
* `TauCeti.IsBestAffinePredictor.affineMSE_le_integral_sq_sub`: for jointly Gaussian `(ψ, Y)`, a
  best affine predictor is best among all square-integrable functions of the observations.
* `TauCeti.condExp_eq_simpleKriging`: the simple kriging formulas for the conditional mean and
  variance of a Gaussian field; `TauCeti.condDistrib_eq_simpleKriging` is the conditional law.

The Gaussian hypothesis cannot be dropped: for `Y` standard normal and `ψ = Y² − 1` the best affine
predictor is `0`, while `E[ψ | Y] = Y² − 1`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §1.2, p. 3.
* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer Series in Statistics,
  Springer, 2010, p. 44.
* P. J. Diggle, P. J. Ribeiro, *Model-based Geostatistics*, Springer Series in Statistics,
  Springer, 2007, (6.6)–(6.8), pp. 136–137.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

namespace IsBestAffinePredictor

variable {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} {c : ℝ} {w : ι → ℝ}

/-- For jointly Gaussian `(ψ, Y)`, the error `ψ − c − ∑ wᵢ Yᵢ` of a best affine predictor is
independent of the observations `Y`. -/
theorem indepFun_sub (h : IsBestAffinePredictor P Y ψ c w)
    (hG : HasGaussianLaw (fun ω ↦ (ψ ω, fun i ↦ Y i ω)) P) :
    IndepFun (fun ω ↦ ψ ω - c - ∑ i, w i * Y i ω) (fun ω i ↦ Y i ω) P := by
  have := hG.isProbabilityMeasure
  -- The error and the observations are jointly Gaussian.
  let g : (ι → ℝ) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ c + (∑ i, w i • LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  have hg (y : ι → ℝ) : g y = c + ∑ i, w i * y i := by simp [g]
  have hE : HasGaussianLaw (fun ω ↦ (ψ ω - c - ∑ i, w i * Y i ω, fun i ↦ Y i ω)) P := by
    simpa only [hg, sub_add_eq_sub_sub] using hG.hasGaussianLaw_sub_affineMap g
  -- View the error as a family indexed by `Unit`, to use independence of uncorrelated families.
  have hE' := hE.map_fun
    ((ContinuousLinearMap.pi fun _ : Unit ↦ .fst ℝ ℝ (ι → ℝ)).prod (.snd ℝ ℝ (ι → ℝ)))
  have hcov := ((isBestAffinePredictor_iff_cov_eq_zero_of_memLp (fun i ↦ (hG.snd.eval i).memLp_two)
    hG.fst.memLp_two c w).1 h).1
  exact (HasGaussianLaw.indepFun_of_covariance_eval hE' fun _ i ↦
    (covariance_comm _ _).trans (hcov i)).comp (measurable_pi_apply ()) measurable_id

/-- **The best affine predictor is the conditional mean** in the Gaussian case: for jointly
Gaussian `(ψ, Y)` with measurable observations, `E[ψ | Y] = c + ∑ wᵢ Yᵢ` almost everywhere for
every best affine predictor `(c, w)`. -/
theorem condExp_ae_eq (h : IsBestAffinePredictor P Y ψ c w) (hY : ∀ i, Measurable (Y i))
    (hG : HasGaussianLaw (fun ω ↦ (ψ ω, fun i ↦ Y i ω)) P) :
    P[ψ | MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance] =ᵐ[P]
      fun ω ↦ c + ∑ i, w i * Y i ω := by
  have := hG.isProbabilityMeasure
  have hYL (i : ι) : MemLp (Y i) 2 P := (hG.snd.eval i).memLp_two
  have hψ : MemLp ψ 2 P := hG.fst.memLp_two
  have hm := (Measurable.of_eval hY).comap_le
  have hpm : StronglyMeasurable[MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance]
      fun ω ↦ c + ∑ i, w i * Y i ω :=
    ((by fun_prop : Measurable fun y : ι → ℝ ↦ c + ∑ i, w i * y i).comp
      (comap_measurable _)).stronglyMeasurable
  have hp := (memLp_const_add_sum_mul hYL c w).integrable one_le_two
  have he := (memLp_sub_sub_sum_mul hYL hψ c w).integrable one_le_two
  -- The error has mean zero and is independent of the observations.
  have he0 : ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) ∂P = 0 := by
    simpa using h.integral_mul_eq_zero hYL hψ 1 0
  have hce := ((IndepFun_iff_Indep _ _ _).1 (h.indepFun_sub hG)).condExp_ae_eq_integral hm
    (comap_measurable _).stronglyMeasurable.aestronglyMeasurable
  have hsplit : ψ = (fun ω ↦ c + ∑ i, w i * Y i ω) +
      fun ω ↦ ψ ω - c - ∑ i, w i * Y i ω := by
    ext ω
    simp only [Pi.add_apply]
    ring
  have hadd := condExp_add hp he (MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance)
  rw [← hsplit, condExp_of_stronglyMeasurable hm hpm hp] at hadd
  filter_upwards [hadd, hce] with ω h₁ h₂
  rw [h₁, Pi.add_apply, h₂, he0, add_zero]

/-- **The conditional variance is the constant mean squared error** of a best affine predictor in
the Gaussian case: for jointly Gaussian `(ψ, Y)` with measurable observations,
`Var[ψ | Y] = affineMSE P Y ψ c w` almost everywhere for every best affine predictor `(c, w)`. -/
theorem condVar_ae_eq (h : IsBestAffinePredictor P Y ψ c w) (hY : ∀ i, Measurable (Y i))
    (hG : HasGaussianLaw (fun ω ↦ (ψ ω, fun i ↦ Y i ω)) P) :
    Var[ψ; P | MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance] =ᵐ[P]
      fun _ ↦ affineMSE P Y ψ c w := by
  refine (condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq (h.condExp_ae_eq hY hG)).trans ?_
  have hsq : (ψ - fun ω ↦ c + ∑ i, w i * Y i ω) ^ 2 =
      fun ω ↦ (ψ ω - c - ∑ i, w i * Y i ω) ^ 2 := by
    ext ω
    simp only [Pi.pow_apply, Pi.sub_apply, sub_add_eq_sub_sub]
  rw [hsq, affineMSE_def]
  exact ((IndepFun_iff_Indep _ _ _).1 (h.indepFun_sub hG)).condExp_ae_eq_integral
    (Measurable.of_eval hY).comap_le
    ((comap_measurable _).pow_const 2).stronglyMeasurable.aestronglyMeasurable

/-- **Optimality among all predictors** in the Gaussian case: for jointly Gaussian `(ψ, Y)`, the
mean squared error of a best affine predictor is at most that of every square-integrable predictor
`s` that is a.e. measurable for the σ-algebra generated by `Y`, in particular of every
square-integrable `s = t(Y)` with `t` measurable. -/
theorem affineMSE_le_integral_sq_sub (h : IsBestAffinePredictor P Y ψ c w)
    (hG : HasGaussianLaw (fun ω ↦ (ψ ω, fun i ↦ Y i ω)) P) {s : Ω → ℝ}
    (hs : AEStronglyMeasurable[MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance] s P)
    (hs₂ : MemLp s 2 P) :
    affineMSE P Y ψ c w ≤ ∫ ω, (ψ ω - s ω) ^ 2 ∂P := by
  have := hG.isProbabilityMeasure
  have hYL (i : ι) : MemLp (Y i) 2 P := (hG.snd.eval i).memLp_two
  have hψ : MemLp ψ 2 P := hG.fst.memLp_two
  -- `ψ - s` is the sum of the centred error `e` and a function `u` of the observations, which is
  -- independent of `e`; hence `E(ψ - s)² ≥ Var(ψ - s) = Var e + Var u ≥ Var e = E e²`.
  obtain ⟨t, ht, hst⟩ := hs.stronglyMeasurable_mk.exists_eq_measurable_comp
  have hsY : s =ᵐ[P] fun ω ↦ t (fun i ↦ Y i ω) := hs.ae_eq_mk.trans (.of_eq hst)
  set e : Ω → ℝ := fun ω ↦ ψ ω - c - ∑ i, w i * Y i ω with he
  set u : Ω → ℝ := fun ω ↦ c + ∑ i, w i * Y i ω - t (fun i ↦ Y i ω) with hu
  have heL : MemLp e 2 P := memLp_sub_sub_sum_mul hYL hψ c w
  have huL : MemLp u 2 P := (memLp_const_add_sum_mul hYL c w).sub (hs₂.ae_eq hsY)
  have hind : IndepFun e u P := (h.indepFun_sub hG).comp (φ := id)
    (ψ := fun y : ι → ℝ ↦ c + ∑ i, w i * y i - t y) measurable_id (by fun_prop)
  have he0 : P[e] = 0 := by simpa using h.integral_mul_eq_zero hYL hψ 1 0
  have hsum : (fun ω ↦ ψ ω - s ω) =ᵐ[P] e + u := by
    filter_upwards [hsY] with ω hω
    simp only [he, hu, Pi.add_apply, hω]
    ring
  calc affineMSE P Y ψ c w = Var[e; P] := by
        rw [variance_of_integral_eq_zero heL.aemeasurable he0, affineMSE_def]
    _ ≤ Var[e + u; P] := by
        rw [hind.variance_add heL huL]
        exact le_add_of_nonneg_right (variance_nonneg _ _)
    _ = Var[fun ω ↦ ψ ω - s ω; P] := (variance_congr hsum).symm
    _ ≤ ∫ ω, (ψ ω - s ω) ^ 2 ∂P := variance_le_expectation_sq (hψ.sub hs₂).aestronglyMeasurable

/-- For jointly Gaussian `(ψ, Y)`, the conditional law of `ψ` given the observations is Gaussian,
with mean the best affine predictor and variance its mean squared error. -/
theorem condDistrib_ae_eq [IsFiniteMeasure P] (h : IsBestAffinePredictor P Y ψ c w)
    (hG : HasGaussianLaw (fun ω ↦ (ψ ω, fun i ↦ Y i ω)) P) :
    condDistrib ψ (fun ω i ↦ Y i ω) P =ᵐ[P.map fun ω i ↦ Y i ω]
      fun y ↦ gaussianReal (c + ∑ i, w i * y i) (affineMSE P Y ψ c w).toNNReal := by
  have := hG.isProbabilityMeasure
  have hYL (i : ι) : MemLp (Y i) 2 P := (hG.snd.eval i).memLp_two
  have hψ : MemLp ψ 2 P := hG.fst.memLp_two
  -- The error is Gaussian with mean zero and variance the mean squared error.
  set e : Ω → ℝ := fun ω ↦ ψ ω - c - ∑ i, w i * Y i ω with he
  have he0 : P[e] = 0 := by simpa using h.integral_mul_eq_zero hYL hψ 1 0
  have heG : HasGaussianLaw e P := by
    let g : (ι → ℝ) →ᵃ[ℝ] ℝ :=
      AffineMap.const ℝ _ c + (∑ i, w i • LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap
    have hg (y : ι → ℝ) : g y = c + ∑ i, w i * y i := by simp [g]
    have := (hG.hasGaussianLaw_sub_affineMap g).fst
    simpa only [hg, sub_add_eq_sub_sub] using this
  have heL : HasLaw e (gaussianReal 0 (affineMSE P Y ψ c w).toNNReal) P := by
    refine ⟨heG.aemeasurable, ?_⟩
    rw [heG.map_eq_gaussianReal, he0, variance_of_integral_eq_zero heG.aemeasurable he0,
      affineMSE_def]
  have hsplit : ψ = fun ω ↦ (c + ∑ i, w i * Y i ω) + e ω := by ext ω; simp only [he]; ring
  have key := condDistrib_comp_prodMk_ae_eq_of_indepFun hG.snd.aemeasurable heL
    (h.indepFun_sub hG) (f := fun p : (ι → ℝ) × ℝ ↦ (c + ∑ i, w i * p.1 i) + p.2) (by fun_prop)
  rw [← hsplit] at key
  filter_upwards [key] with y hy
  rw [hy, gaussianReal_map_const_add, zero_add]

end IsBestAffinePredictor

/-- The value of a Gaussian field at `x₀` and its values at the sites are jointly Gaussian. -/
private theorem hasGaussianLaw_eval_prodMk {ι : Type*} [Finite ι] {Z : T → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (x : ι → T) (x₀ : T) :
    HasGaussianLaw (fun ω ↦ (Z x₀ ω, fun i ↦ Z (x i) ω)) P := by
  have := Fintype.ofFinite ι
  let L : (Unit ⊕ ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
    (ContinuousLinearMap.proj (Sum.inl ())).prod
      (ContinuousLinearMap.pi fun i ↦ .proj (Sum.inr i))
  exact (hZ.comp_right (Sum.elim (fun _ : Unit ↦ x₀) x)).hasGaussianLaw_pi.map_fun L

/-- **Simple kriging is Gaussian conditioning**: for a Gaussian field `Z`, measurable at the sites,
with nonsingular observation covariance matrix `𝐊`, the conditional mean of `Z(x₀)` given the
observations is the simple kriging predictor `m(x₀) + 𝐤ᵀ𝐊⁻¹(𝐙 − 𝐦)`, and the conditional variance
is the constant `k₀ − 𝐤ᵀ𝐊⁻¹𝐤`. -/
theorem condExp_eq_simpleKriging [DecidableEq ι] {Z : T → Ω → ℝ} (x : ι → T) (x₀ : T)
    (hZm : ∀ i, Measurable (Z (x i))) (hZ : IsGaussianProcess Z P)
    (hK : IsUnit (obsCov P Z x).det) :
    let K := obsCov P Z x
    let k := crossCov P Z x x₀
    P[Z x₀ | MeasurableSpace.comap (fun ω i ↦ Z (x i) ω) inferInstance] =ᵐ[P]
        (fun ω ↦ P[Z x₀] + (K⁻¹ *ᵥ k) ⬝ᵥ fun i ↦ Z (x i) ω - P[Z (x i)]) ∧
      Var[Z x₀; P | MeasurableSpace.comap (fun ω i ↦ Z (x i) ω) inferInstance] =ᵐ[P]
        fun _ ↦ Var[Z x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k) := by
  intro K k
  have := hZ.isProbabilityMeasure
  have hG := hasGaussianLaw_eval_prodMk hZ x x₀
  obtain ⟨hbest, hmse, -⟩ := isBestAffinePredictor_simpleKriging x x₀
    (isSecondOrderField_iff.2 fun t ↦ (hZ.hasGaussianLaw_eval t).memLp_two) hK
  refine ⟨(hbest.condExp_ae_eq hZm hG).trans (.of_forall fun ω ↦ ?_),
    (hbest.condVar_ae_eq hZm hG).trans (.of_forall fun _ ↦ hmse)⟩
  simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Simple kriging as a conditional law**: for a Gaussian field `Z` with nonsingular observation
covariance matrix `𝐊`, the conditional law of `Z(x₀)` given the observations `𝐳` is Gaussian with
mean the simple kriging predictor `m(x₀) + 𝐤ᵀ𝐊⁻¹(𝐳 − 𝐦)` and variance `k₀ − 𝐤ᵀ𝐊⁻¹𝐤`. -/
theorem condDistrib_eq_simpleKriging [IsFiniteMeasure P] [DecidableEq ι] {Z : T → Ω → ℝ}
    (x : ι → T) (x₀ : T) (hZ : IsGaussianProcess Z P)
    (hK : IsUnit (obsCov P Z x).det) :
    let K := obsCov P Z x
    let k := crossCov P Z x x₀
    condDistrib (Z x₀) (fun ω i ↦ Z (x i) ω) P =ᵐ[P.map fun ω i ↦ Z (x i) ω]
      fun z ↦ gaussianReal (P[Z x₀] + k ⬝ᵥ (K⁻¹ *ᵥ (z - fun i ↦ P[Z (x i)])))
        (Var[Z x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k)).toNNReal := by
  intro K k
  have hG := hasGaussianLaw_eval_prodMk hZ x x₀
  have := hZ.isProbabilityMeasure
  have hs := isSecondOrderField_iff.2 fun t ↦ (hZ.hasGaussianLaw_eval t).memLp_two
  obtain ⟨hbest, hmse, -⟩ := isBestAffinePredictor_simpleKriging x x₀ hs hK
  refine (hbest.condDistrib_ae_eq hG).trans (.of_forall fun z ↦ ?_)
  have hKs : K⁻¹.IsSymm := (posDef_obsCov_of_isUnit_det hs x hK).inv.isHermitian.isSymm
  simp only [hmse]
  congr 1
  rw [hKs.dotProduct_mulVec_comm (x := k), dotProduct_comm _ (K⁻¹ *ᵥ k), dotProduct_sub]
  simp only [dotProduct]
  ring

end TauCeti
