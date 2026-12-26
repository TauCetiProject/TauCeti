/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Statistics.Asymptotic.Euclidean.DeltaMethod

/-!
# The delta method for sample means

`MeasureTheory.MemLp.tendstoInDistribution_comp_sampleMean` combines the multivariate central
limit theorem with the delta method for a map differentiable at the population mean.

The theorem generalizes `tendstoInDistribution_projected_sampleAverage` of B. Braams, `lean-CKSD`,
`CKSD/Geometry/GeometricStatistics.lean`, <https://github.com/bjbraams/lean-CKSD>, where the map is
a nearest-point projection (Bhattacharya and Bhattacharya, *Nonparametric Inference on Manifolds*,
Proposition 4.3). Extrinsic means and the central limit theorem for nearest points are in
`TauCeti/Statistics/Shape/ExtrinsicMean.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti

namespace MeasureTheory.MemLp

variable {κ Ω Ω' : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : ℕ → Ω → EuclideanSpace ℝ κ} {Z : Ω' → EuclideanSpace ℝ κ}

/-- **Central limit theorem for the transformed sample mean.** Let `X 0, X 1, …` be i.i.d.
square-integrable random vectors with mean `m` and sample means `Mₙ`, and let `g` have derivative
`D` at `m`, with every `g(Mₙ)` almost everywhere measurable. Then `√n (g(Mₙ) - g(m))` converges in
distribution to `D Z` with `Z ~ N(0, Cov (X 0))`. If `g` is a nearest-point map of a set `S`, then
`g(Mₙ)` is an extrinsic sample mean on `S` and `g(m)` is an extrinsic mean. -/
theorem tendstoInDistribution_comp_sampleMean {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {g : EuclideanSpace ℝ κ → G}
    (hgX : ∀ n : ℕ, AEMeasurable (fun ω ↦ g ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω)) P)
    {D : EuclideanSpace ℝ κ →L[ℝ] G} (hg : HasFDerivAt g D P[X 0])
    (hZ : HasLaw Z (multivariateGaussian 0 (covMatrix (P.map (X 0)))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (g ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) - g P[X 0]))
      atTop (D ∘ Z) (fun _ ↦ P) P' :=
  (tendstoInDistribution_delta_method hgX hg
    (hX.tendstoInDistribution_sqrt_smul_inv_smul_sum_sub hindep hident hZ)).1

end MeasureTheory.MemLp
