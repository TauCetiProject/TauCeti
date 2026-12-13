/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic

import TauCeti.Geometry.Convex.ConvexSpace.NNReal
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Probability.Distributions.Multinomial.Gaussian
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Pearson's chi-squared theorem

For multinomial counts `N ~ Mult(n; p)` on `k` cells with all cell probabilities `pᵢ > 0`,
Pearson's statistic `∑ᵢ (Nᵢ - n pᵢ)² / (n pᵢ)` converges in distribution to the chi-squared law
with `k - 1` degrees of freedom.

The multinomial count is the sum of `n` independent one-trial counts, so the multivariate central
limit theorem gives a Gaussian limit `N(0, diag(p) - p pᵀ)` for `n^{-1/2} (N - n p)`. Scaling by
`diag(p)^{-1/2}` turns the covariance into `I - √p √pᵀ`, the orthogonal projection onto `√p^⊥`,
and the squared norm of a Gaussian vector with projection covariance is chi-squared with the rank
of the projection as degrees of freedom.

## Main results

* `TauCeti.tendstoInDistribution_pearson`: Pearson's theorem.

The Gaussian limit law of the standardized counts has `χ²_{k-1}` squared norm by
`TauCeti.Probability.map_norm_sq_diagonal_multivariateGaussian_covMatrix_multinomialMeasure`
(`TauCeti.Probability.Distributions.Multinomial.Gaussian`).

The route follows `tendstoInDistribution_pearson_statistic` in
`CKSD/Asymptotics/AsymptoticTheory.lean` of lean-CKSD, stated there for i.i.d. categorical
observations and here directly under the multinomial law.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), Theorem 17.2,
  p. 243.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Convexity TauCeti.Probability
open scoped NNReal Matrix

attribute [local instance] isProbabilityMeasure_multinomialMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TauCeti

omit [DecidableEq ι] in
/-- **Pearson's theorem.** For multinomial counts `N ~ Mult(n; p)` with all cell probabilities
`pᵢ > 0`, Pearson's statistic `∑ᵢ (Nᵢ - n pᵢ)² / (n pᵢ)` converges in distribution to any random
variable `Z` with the chi-squared law with `k - 1` degrees of freedom, where `k` is the number of
cells. For `k = 1` the statistic vanishes and the limit is the point mass at `0`. -/
theorem tendstoInDistribution_pearson (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (chiSquaredMeasure (Fintype.card ι - 1 : ℕ)) μ') :
    TendstoInDistribution (fun (n : ℕ) (N : ι → ℕ) ↦
        ∑ i, ((N i : ℝ) - n * p.weights i) ^ 2 / (n * p.weights i)) atTop Z
      (fun n ↦ multinomialMeasure n p) μ' := by
  classical
  set P := multinomialMeasure 1 p
  set C := covMatrix (P.map multinomialToEuclidean)
  let r : ι → ℝ := fun i ↦ √(p.weights i : ℝ)
  have hrr (i : ι) : r i ^ 2 = p.weights i := Real.sq_sqrt (NNReal.coe_nonneg _)
  let L : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (r i)⁻¹
  let g : EuclideanSpace ℝ ι → ℝ := fun v ↦ ‖L.toEuclideanLin v‖ ^ 2
  have hmem : MemLp multinomialToEuclidean 2 P :=
    (measurableEmbedding_multinomialToEuclidean (ι := ι)).memLp_map_measure_iff.mp
      (memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p)
  have hclt := (tendstoInDistribution_inv_sqrt_smul_sum_sub_pi multinomialToEuclidean hmem
    HasLaw.id).continuous_comp (g := g) (by fun_prop)
  have hlim : (multivariateGaussian 0 C).map (g ∘ id) =
      chiSquaredMeasure (Fintype.card ι - 1 : ℕ) :=
    map_norm_sq_diagonal_multivariateGaussian_covMatrix_multinomialMeasure p hp
  refine hclt.congr_map (fun n ↦ (measurable_of_countable _).aemeasurable) hZ.aemeasurable
    (Eventually.of_forall fun n ↦ ?_) (by rw [hlim, hZ.map_eq])
  have hmean : ∫ a, multinomialToEuclidean a ∂P =
      (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ) := by
    have h : ∫ z, z ∂P.map multinomialToEuclidean = ∫ a, multinomialToEuclidean a ∂P :=
      integral_map measurable_multinomialToEuclidean.aemeasurable aestronglyMeasurable_id
    rw [← h, integral_id_map_multinomialToEuclidean_multinomialMeasure]
    simp
  have hsum : multinomialMeasure n p = (Measure.pi fun _ : Fin n ↦ P).map
      (fun x ↦ ∑ j, x j) := by
    rw [Measure.map_sum_pi_eq_convolutionPower, Fintype.card_fin,
      convolutionPower_multinomialMeasure_one]
  rw [hsum, Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hmean]
  congr 1
  funext x
  simp only [Function.comp_apply, g, L, EuclideanSpace.real_norm_sq_eq, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.continuousLinearEquiv_symm_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, map_smul, Matrix.toLpLin_apply, WithLp.ofLp_sub,
    WithLp.ofLp_sum, WithLp.ofLp_smul, nsmul_eq_mul, PiLp.smul_apply, Matrix.mulVec_diagonal,
    Pi.sub_apply, Finset.sum_apply, multinomialToEuclidean_apply, Pi.mul_apply, Pi.natCast_apply,
    smul_eq_mul, Nat.cast_sum]
  rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), hrr i]
  ring

end TauCeti
