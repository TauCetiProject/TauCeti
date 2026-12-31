/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Convex.Intrinsic.Closure
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.BayesUpdate
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Kernel.Randomization
import TauCeti.Statistics.Asymptotic.LimitsOfExperiments.Anderson
import TauCeti.Statistics.Completeness.Bounded
import TauCeti.Statistics.ExponentialFamily.Gaussian

/-!
# Estimation in the Gaussian shift experiment

In the Gaussian shift experiment one observes `X` with law `N(h, S)` on `ℝᵏ`, where the covariance
`S` is known and the mean `h` is not. A randomized estimator of `A h`, for a matrix `A`, is a Markov
kernel `K`: given `X = x`, the estimate `T` is drawn from `K x`. The law of `T` under `h` is
`K ∘ₘ N(h, S)`. This file compares every such estimator with `A X`, whose error `A X - A h` has the
law `N(0, A S Aᵀ)`.

* If the law `L` of `T - A h` under `h` does not depend on `h`, then `L` is the convolution of
  `N(0, A S Aᵀ)` with a probability measure. The latter is the unit mass at `0` only if `T = A X`
  almost surely.
* For a bowl-shaped loss, the maximal risk of `T` over `h` is at least the risk of `A X`. Thus `A X`
  is minimax.

The covariance `S` may be singular. The Gaussian shift is the limit of a locally asymptotically
normal sequence of experiments, with `S` the inverse of the information matrix. These results are
the parts of the convolution theorem and of the local asymptotic minimax theorem that concern the
limit.

Both proofs average over a prior law `N(0, u S)` of `h`. The posterior law of `h` is Gaussian with
covariance `u / (u + 1) S`, and given `X` the estimate is independent of `h`. So the averaged law
of `T - A h` is the convolution of `N(0, u / (u + 1) A S Aᵀ)` with the law of
`T - u / (u + 1) A X`. Now let `u → ∞`.

## Main results

* `TauCeti.exists_lintegral_lintegral_sub_eq_conv`: the averaged law of the error.
* `TauCeti.exists_conv_of_equivariantInLaw`: the convolution theorem in the Gaussian shift.
* `TauCeti.ae_eq_dirac_of_equivariantInLaw`: an estimator whose error has the law `N(0, A S Aᵀ)`
  under every `h` is `A X`.
* `TauCeti.lintegral_multivariateGaussian_le_iSup_risk`: the minimax bound.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Propositions 8.4
  and 8.6, p. 113.

B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), proves the convolution theorem for
`A = 1` and positive definite `S` in `CKSD/Asymptotics/LAN/ConvolutionKernel.lean`, from the
completeness of the Gaussian shift. The proof here by Gaussian priors is different; completeness is
used for the characterization of `A X`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder Topology

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The case `S = 1` of `exists_lintegral_lintegral_sub_eq_conv`. -/
private theorem exists_lintegral_lintegral_sub_eq_conv_one (A : Matrix κ ι ℝ)
    (K : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsMarkovKernel K] {u : ℝ}
    (hu : 0 ≤ u) :
    ∃ M : Measure (EuclideanSpace ℝ κ), IsProbabilityMeasure M ∧
      ∀ g : EuclideanSpace ℝ κ → ℝ≥0∞, Measurable g →
        ∫⁻ h, ∫⁻ t, g (t - A.toEuclideanLin h) ∂(K ∘ₘ multivariateGaussian h 1)
            ∂multivariateGaussian 0 (u • 1) =
          ∫⁻ z, g z ∂((multivariateGaussian 0 ((u / (u + 1)) • (A * Aᵀ))).conv M) := by
  set w := u + 1
  set c := u / w
  have hw : 0 < w := by positivity
  have hc : 0 ≤ c := by positivity
  let a : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := A.toEuclideanLin.toContinuousLinearMap
  -- The law of `T - c A X` when `X` has its marginal law `N(0, w)`.
  let φ := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ p.2 - c • a p.1
  have hφ : Measurable φ := by fun_prop
  refine ⟨(multivariateGaussian 0 (w • 1) ⊗ₘ K).map φ, inferInstance, fun g hg ↦ ?_⟩
  let G : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun p ↦ ∫⁻ t, g (t - a p.1) ∂K p.2
  have hG : Measurable G := by
    have h : Measurable fun q : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ κ ↦
        g (q.2 - a q.1.1) := by fun_prop
    exact h.lintegral_kernel_prod_right' (κ := K.comap Prod.snd measurable_snd)
  have hnoise : (multivariateGaussian 0 (c • 1)).map (fun e ↦ -a e) =
      multivariateGaussian 0 (c • (A * Aᵀ)) := by
    simpa [a] using map_affine_multivariateGaussian 0 (Matrix.PosSemidef.one.smul hc) (-A) 0
  calc ∫⁻ h, ∫⁻ t, g (t - a h) ∂(K ∘ₘ multivariateGaussian h 1) ∂multivariateGaussian 0 (u • 1)
      = ∫⁻ h, ∫⁻ x, G (h, x) ∂gaussianKernel 1 1 h ∂multivariateGaussian 0 (u • 1) := by
        refine lintegral_congr fun h ↦ ?_
        rw [Measure.lintegral_bind K.aemeasurable (by fun_prop), gaussianKernel_apply, one_smul,
          one_smul]
    _ = ∫⁻ y, ∫⁻ e, G (c • y + e, y) ∂multivariateGaussian 0 (c • 1)
          ∂multivariateGaussian 0 (w • 1) := by
        rw [← Measure.lintegral_compProd hG, compProd_gaussianKernel_eq_swap 0 hu zero_le_one
          (by simp [w]) hw, lintegral_map hG measurable_swap,
          Measure.lintegral_compProd (f := fun p ↦ G p.swap) (hG.comp measurable_swap)]
        simp only [smul_zero, sub_zero, zero_add, one_mul, mul_one]
        refine lintegral_congr fun y ↦ ?_
        rw [Kernel.map_id_prod_const_apply _ _ (by fun_prop),
          lintegral_map (by fun_prop) (by fun_prop)]
        rfl
    _ = ∫⁻ e, ∫⁻ y, G (c • y + e, y) ∂multivariateGaussian 0 (w • 1)
          ∂multivariateGaussian 0 (c • 1) := lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
        rw [Measure.lintegral_conv hg, ← hnoise, lintegral_map (by fun_prop) (by fun_prop)]
        refine lintegral_congr fun e ↦ ?_
        rw [lintegral_map (by fun_prop) hφ, Measure.lintegral_compProd (by fun_prop)]
        refine lintegral_congr fun y ↦ lintegral_congr fun t ↦ congrArg g ?_
        simp only [φ, map_add, map_smul]
        abel

/-- **The law of the error under a Gaussian prior.** Let `K` be a randomized estimator of `A h` in
the Gaussian shift `N(h, S)`, and let `h` have the prior law `N(0, u S)`. Then the law of the error
`T - A h` is the convolution of `N(0, u / (u + 1) A S Aᵀ)` with a probability measure. -/
theorem exists_lintegral_lintegral_sub_eq_conv {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (A : Matrix κ ι ℝ) (K : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsMarkovKernel K]
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ M : Measure (EuclideanSpace ℝ κ), IsProbabilityMeasure M ∧
      ∀ g : EuclideanSpace ℝ κ → ℝ≥0∞, Measurable g →
        ∫⁻ h, ∫⁻ t, g (t - A.toEuclideanLin h) ∂(K ∘ₘ multivariateGaussian h S)
            ∂multivariateGaussian 0 (u • S) =
          ∫⁻ z, g z ∂((multivariateGaussian 0 ((u / (u + 1)) • (A * S * Aᵀ))).conv M) := by
  let R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (CFC.sqrt S).toEuclideanLin.toContinuousLinearMap
  let a : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := A.toEuclideanLin.toContinuousLinearMap
  -- `R` carries `N(h, v)` to `N(R h, v S)`.
  have hR (h : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 ≤ v) :
      (multivariateGaussian h (v • 1)).map R = multivariateGaussian (R h) (v • S) := by
    have h := map_affine_multivariateGaussian h (Matrix.PosSemidef.one.smul hv) (CFC.sqrt S) 0
    simp only [add_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hS.sqrt_mul_transpose_sqrt] at h
    exact h
  obtain ⟨M, hM, h⟩ := exists_lintegral_lintegral_sub_eq_conv_one (A * CFC.sqrt S)
    (K.comap R R.continuous.measurable) hu
  refine ⟨M, hM, fun g hg ↦ ?_⟩
  have hcov : A * CFC.sqrt S * (A * CFC.sqrt S)ᵀ = A * S * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt S),
      hS.sqrt_mul_transpose_sqrt, Matrix.mul_assoc]
  -- The inner integral is a measurable function of `h`.
  have hmeas : Measurable fun h ↦ ∫⁻ t, g (t - a h) ∂(K ∘ₘ multivariateGaussian h S) := by
    have hinner (h : EuclideanSpace ℝ ι) : ∫⁻ t, g (t - a h) ∂(K ∘ₘ multivariateGaussian h S) =
        ∫⁻ x, ∫⁻ t, g (t - a h) ∂K (h + x) ∂multivariateGaussian 0 S := by
      rw [Measure.lintegral_bind K.aemeasurable (by fun_prop), ← add_zero h,
        ← map_const_add_multivariateGaussian 0 S h, add_zero,
        lintegral_map (Measurable.lintegral_kernel (by fun_prop)) (by fun_prop)]
    simp only [hinner]
    have hg' : Measurable fun q : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ κ ↦
        g (q.2 - a q.1.1) := by fun_prop
    have hG := hg'.lintegral_kernel_prod_right' (κ := K.comap (fun p ↦ p.1 + p.2) (by fun_prop))
    exact hG.lintegral_prod_right' (ν := multivariateGaussian 0 S)
  have hK (h : EuclideanSpace ℝ ι) : K.comap R R.continuous.measurable ∘ₘ multivariateGaussian h 1 =
      K ∘ₘ multivariateGaussian (R h) S := by
    have h1 := hR h zero_le_one
    rw [one_smul, one_smul] at h1
    rw [← h1, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map]
  have h0 := hR 0 hu
  rw [map_zero] at h0
  rw [← hcov, ← h g hg, ← h0]
  refine (lintegral_map hmeas R.continuous.measurable).trans (lintegral_congr fun h ↦ ?_)
  rw [hK]
  simp [a, R]

/-- **The convolution theorem in the Gaussian shift.** Let `K` be a randomized estimator of `A h` in
the Gaussian shift `N(h, S)` that is equivariant in law: the law `L` of the error `T - A h` is the
same under every `h`. Then `L` is the convolution of `N(0, A S Aᵀ)`, the law of the error of `A X`,
with a probability measure. -/
theorem exists_conv_of_equivariantInLaw {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix κ ι ℝ)
    (K : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsMarkovKernel K]
    {L : Measure (EuclideanSpace ℝ κ)}
    (hK : ∀ h, (K ∘ₘ multivariateGaussian h S).map (fun z ↦ z - A.toEuclideanLin h) = L) :
    ∃ M : Measure (EuclideanSpace ℝ κ), IsProbabilityMeasure M ∧
      L = (multivariateGaussian 0 (A * S * Aᵀ)).conv M := by
  have hL : IsProbabilityMeasure L := hK 0 ▸ inferInstance
  have hV : (A * S * Aᵀ).PosSemidef := by simpa using hS.mul_mul_conjTranspose_same A
  -- `L` has a Gaussian factor `N(0, c n A S Aᵀ)` with `c n = n / (n + 1) → 1`.
  let c : ℕ → ℝ := fun n ↦ n / (n + 1)
  choose M hM h using fun n : ℕ ↦ exists_lintegral_lintegral_sub_eq_conv hS A K n.cast_nonneg
  have hLM (n : ℕ) : L = (multivariateGaussian 0 (c n • (A * S * Aᵀ))).conv (M n) := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    rw [← h n g hg]
    have hconst (h : EuclideanSpace ℝ ι) :
        ∫⁻ t, g (t - A.toEuclideanLin h) ∂(K ∘ₘ multivariateGaussian h S) = ∫⁻ z, g z ∂L := by
      rw [← hK h, lintegral_map hg (by fun_prop)]
    simp only [hconst, lintegral_const, measure_univ, mul_one]
  let q : EuclideanSpace ℝ κ → ℝ := fun t ↦ t.ofLp ⬝ᵥ (A * S * Aᵀ) *ᵥ t.ofLp
  have hq : Continuous q := by fun_prop
  have hchar (n : ℕ) (t : EuclideanSpace ℝ κ) :
      charFun (M n) t = Complex.exp ((c n * q t / 2 : ℝ)) * charFun L t := by
    have hc : 0 ≤ c n := by positivity
    rw [hLM n, charFun_conv, charFun_multivariateGaussian (hV.smul hc), ← mul_assoc,
      ← Complex.exp_add]
    simp [q, Matrix.smul_mulVec, dotProduct_smul]
  have hlim (t : EuclideanSpace ℝ κ) : Tendsto (fun n ↦ charFun (M n) t) atTop
      (𝓝 (Complex.exp ((q t / 2 : ℝ)) * charFun L t)) := by
    simp only [hchar]
    have hc : Tendsto c atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
    refine Tendsto.mul_const _ ((Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp ?_))
    simpa using (hc.mul_const (q t)).div_const 2
  obtain ⟨N, ⟨hN, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun
    (μ := fun n ↦ ⟨M n, hM n⟩) (Continuous.continuousAt (by fun_prop)) hlim
  refine ⟨N, inferInstance, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_conv, hN, charFun_multivariateGaussian hV, ← mul_assoc, ← Complex.exp_add]
  simp [q]

omit [Fintype κ] [DecidableEq κ] in
/-- If the averages `K ∘ₘ N(h, S)` of a kernel are probability measures, then `K x` has mass `1`
almost surely under every `h`. -/
private theorem ae_measure_univ_eq_one (S : Matrix ι ι ℝ)
    (K : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
    (hK : ∀ h, IsProbabilityMeasure (K ∘ₘ multivariateGaussian h S))
    (h : EuclideanSpace ℝ ι) : ∀ᵐ x ∂multivariateGaussian h S, K x Set.univ = 1 := by
  have hm : Measurable fun x ↦ K x Set.univ := K.measurable_coe .univ
  have hmass (h) : ∫⁻ x, K x Set.univ ∂multivariateGaussian h S = 1 := by
    have := (hK h).measure_univ
    rwa [Measure.bind_apply .univ K.aemeasurable] at this
  have hfin (h) : ∫⁻ x, K x Set.univ ∂multivariateGaussian h S ≠ ∞ := by simp [hmass]
  have hzero := isCompleteStatistic_iff.1 (isCompleteStatistic_id_multivariateGaussian S)
    (fun x ↦ (K x Set.univ).toReal - 1) (by fun_prop) (fun h ↦ by
      have hint := integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hfin h)
      refine ⟨hint.sub (integrable_const 1), ?_⟩
      simp only [id]
      rw [integral_sub hint (integrable_const 1),
        integral_toReal hm.aemeasurable (ae_lt_top hm (hfin h)), hmass]
      simp) h
  filter_upwards [hzero, ae_lt_top hm (hfin h)] with x hx hx'
  have h1 : (K x Set.univ).toReal = 1 := sub_eq_zero.1 hx
  rw [← ENNReal.ofReal_toReal hx'.ne, h1, ENNReal.ofReal_one]

/-- **Only `A X` attains the Gaussian bound.** Let `K` be a kernel such that, under every `h`, the
law of the error `T - A h` in the Gaussian shift `N(h, S)` is `N(0, A S Aᵀ)`. Then `T = A X` almost
surely under every `h`. That `K` is Markov is not assumed; it follows almost surely. -/
theorem ae_eq_dirac_of_equivariantInLaw {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix κ ι ℝ)
    (K : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))
    (hK : ∀ h, (K ∘ₘ multivariateGaussian h S).map (fun z ↦ z - A.toEuclideanLin h) =
      multivariateGaussian 0 (A * S * Aᵀ)) (h : EuclideanSpace ℝ ι) :
    ∀ᵐ x ∂multivariateGaussian h S, K x = Measure.dirac (A.toEuclideanLin x) := by
  classical
  have hA : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  -- By completeness `K x` has mass `1` almost surely; elsewhere `K` is replaced by `A X`.
  have hprob := ae_measure_univ_eq_one S K fun h ↦
    (Measure.isProbabilityMeasure_map_iff (f := fun z ↦ z - A.toEuclideanLin h)
      (by fun_prop)).1 (by rw [hK h]; infer_instance)
  have hs : MeasurableSet {x | K x Set.univ = 1} :=
    K.measurable_coe .univ (measurableSet_singleton 1)
  let K' := Kernel.piecewise hs K (Kernel.deterministic _ hA)
  have hK' : IsMarkovKernel K' := ⟨fun x ↦ by
    by_cases hx : K x Set.univ = 1
    · simpa [K', Kernel.piecewise_apply, hx] using ⟨hx⟩
    · simp only [K', Kernel.piecewise_apply, Set.mem_ofPred_eq, hx, ite_false]
      infer_instance⟩
  have hKK' (h) : ∀ᵐ x ∂multivariateGaussian h S, K' x = K x := (hprob h).mono fun x hx ↦ by
    simp [K', Kernel.piecewise_apply, hx]
  suffices ∀ᵐ x ∂multivariateGaussian h S, K' x = Measure.dirac (A.toEuclideanLin x) by
    filter_upwards [this, hKK' h] with x h₁ h₂ using h₂ ▸ h₁
  replace hK (h) := (congrArg (Measure.map _) (Measure.bind_congr_right (hKK' h))).trans (hK h)
  refine ((isCompleteStatistic_id_multivariateGaussian S).isBoundedlyCompleteStatistic
    measurable_id).ae_kernel_eq measurable_id (J := Kernel.deterministic _ hA) (fun h ↦ ?_) h
  have hmap := map_affine_multivariateGaussian h hS A 0
  simp only [add_zero] at hmap
  rw [Measure.map_id, Measure.deterministic_comp_eq_map, hmap, ← add_zero (A.toEuclideanLin h),
    ← map_const_add_multivariateGaussian, ← hK h, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

/-- The minimax bound for a measurable loss. The general case
`TauCeti.lintegral_multivariateGaussian_le_iSup_risk` is reduced to this one. -/
private theorem lintegral_multivariateGaussian_le_iSup_risk_of_measurable {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (A : Matrix κ ι ℝ)
    (K : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsMarkovKernel K]
    {ℓ : EuclideanSpace ℝ κ → ℝ≥0∞} (hℓ : Measurable ℓ) (hsymm : ∀ x, ℓ (-x) = ℓ x)
    (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c}) :
    ∫⁻ x, ℓ x ∂multivariateGaussian 0 (A * S * Aᵀ) ≤
      ⨆ h, ∫⁻ z, ℓ (z - A.toEuclideanLin h) ∂(K ∘ₘ multivariateGaussian h S) := by
  -- The risk averaged over the prior `N(0, n S)` is at least the risk under
  -- `N(0, n / (n + 1) A S Aᵀ)`, by Anderson's lemma.
  have hle (n : ℕ) : ∫⁻ x, ℓ x ∂multivariateGaussian 0 ((n / (n + 1) : ℝ) • (A * S * Aᵀ)) ≤
      ⨆ h, ∫⁻ z, ℓ (z - A.toEuclideanLin h) ∂(K ∘ₘ multivariateGaussian h S) := by
    obtain ⟨M, hM, h⟩ := exists_lintegral_lintegral_sub_eq_conv hS A K n.cast_nonneg
    refine (lintegral_multivariateGaussian_le_conv _ ℓ hℓ hsymm hconv M).trans ?_
    rw [← h ℓ hℓ]
    refine (lintegral_mono fun h ↦ le_iSup (fun h ↦ ∫⁻ z, ℓ (z - A.toEuclideanLin h)
      ∂(K ∘ₘ multivariateGaussian h S)) h).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hlim := lintegral_multivariateGaussian_smul_le_liminf (A * S * Aᵀ) ℓ one_pos
    (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [one_smul] at hlim
  exact hlim.trans (liminf_le_of_frequently_le' (.of_forall hle))

/-- For a function `ℓ ≥ 0` with convex sublevel sets symmetric about `0`, the function
`x ↦ ⨆ r ∈ (0, 1), ℓ (r x)` is lower semicontinuous. -/
private theorem lowerSemicontinuous_iSup_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ℓ : E → ℝ≥0∞}
    (hsymm : ∀ x, ℓ (-x) = ℓ x) (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c}) :
    LowerSemicontinuous fun x ↦ ⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ isClosed_of_closure_subset ?_
  intro x hx
  refine Set.mem_preimage.2 (Set.mem_Iic.2 (iSup_le fun r ↦ ?_))
  -- Choose `s` with `r < s < 1`; then `s • x` is in the closure of the sublevel set.
  obtain ⟨s, hrs, hs⟩ := exists_between r.property.2
  have hs₀ : 0 < s := r.property.1.trans hrs
  have hsx : s • x ∈ closure {x | ℓ x ≤ c} := by
    refine map_mem_closure (continuous_const_smul s) hx fun y hy ↦ ?_
    exact (le_iSup (fun r : Set.Ioo (0 : ℝ) 1 ↦ ℓ (r.val • y)) ⟨s, hs₀, hs⟩).trans hy
  have := (hconv c).smul_mem_of_mem_closure (fun y hy ↦ (hsymm y).trans_le hy) hsx
    (abs_lt.2 ⟨neg_one_lt_zero.trans (div_pos r.property.1 hs₀), (div_lt_one hs₀).2 hrs⟩)
  rwa [smul_smul, div_mul_cancel₀ _ hs₀.ne'] at this

/-- **The minimax bound in the Gaussian shift.** For a bowl-shaped loss `ℓ`, that is, with convex
sublevel sets symmetric about `0`, the maximal risk over `h` of any randomized estimator of `A h` in
the Gaussian shift `N(h, S)` is at least the risk `∫ ℓ dN(0, A S Aᵀ)` of `A X`. The loss need not be
measurable. -/
theorem lintegral_multivariateGaussian_le_iSup_risk {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (A : Matrix κ ι ℝ) (K : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsMarkovKernel K]
    {ℓ : EuclideanSpace ℝ κ → ℝ≥0∞} (hsymm : ∀ x, ℓ (-x) = ℓ x)
    (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c}) :
    ∫⁻ x, ℓ x ∂multivariateGaussian 0 (A * S * Aᵀ) ≤
      ⨆ h, ∫⁻ z, ℓ (z - A.toEuclideanLin h) ∂(K ∘ₘ multivariateGaussian h S) := by
  -- `ℓ (r x) ≤ ℓ' x ≤ ℓ x` for `0 < r < 1`, and `ℓ'` is a measurable bowl-shaped loss.
  let ℓ' : EuclideanSpace ℝ κ → ℝ≥0∞ := fun x ↦ ⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x)
  have hle (x) : ℓ' x ≤ ℓ x := iSup_le fun r ↦ by
    have hneg : -x ∈ {y | ℓ y ≤ ℓ x} := (hsymm x).le
    have h := hconv (ℓ x) (le_refl (ℓ x) : x ∈ {y | ℓ y ≤ ℓ x}) hneg
      (by linarith [r.property.1] : 0 ≤ (1 + r.val) / 2)
      (by linarith [r.property.2] : 0 ≤ (1 - r.val) / 2) (by ring)
    rwa [smul_neg, ← sub_eq_add_neg, ← sub_smul,
      show (1 + r.val) / 2 - (1 - r.val) / 2 = r.val by ring] at h
  have hrisk := lintegral_multivariateGaussian_le_iSup_risk_of_measurable hS A K (ℓ := ℓ')
    (lowerSemicontinuous_iSup_smul hsymm hconv).measurable
    (fun x ↦ by simp only [ℓ', smul_neg, hsymm]) fun c ↦ by
      simp only [ℓ', iSup_le_iff, Set.ofPred_forall]
      exact convex_iInter fun r ↦ (hconv c).smul_preimage r.val
  have hV : (A * S * Aᵀ).PosSemidef := by simpa using hS.mul_mul_conjTranspose_same A
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim := lintegral_multivariateGaussian_smul_le_liminf (A * S * Aᵀ) ℓ one_pos hsq
  rw [one_smul] at hlim
  refine hlim.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  have hmap : (multivariateGaussian 0 (A * S * Aᵀ)).map (r • ·) =
      multivariateGaussian 0 (r ^ 2 • (A * S * Aᵀ)) := by
    have h := map_affine_multivariateGaussian 0 hV (r • (1 : Matrix κ κ ℝ)) 0
    simpa [Matrix.toLpLin_one, smul_smul, sq] using h
  calc ∫⁻ x, ℓ x ∂multivariateGaussian 0 (r ^ 2 • (A * S * Aᵀ))
      ≤ ∫⁻ x, ℓ (r • x) ∂multivariateGaussian 0 (A * S * Aᵀ) :=
        hmap ▸ lintegral_map_le ℓ (by fun_prop)
    _ ≤ ∫⁻ x, ℓ' x ∂multivariateGaussian 0 (A * S * Aᵀ) :=
        lintegral_mono fun x ↦ le_iSup (fun r : Set.Ioo (0 : ℝ) 1 ↦ ℓ (r.val • x)) ⟨r, hr⟩
    _ ≤ _ := hrisk.trans (iSup_mono fun h ↦ lintegral_mono fun z ↦ hle _)

end TauCeti
