/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.Multivariate
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.Statistics.Asymptotic.Euclidean.DeltaMethod

/-!
# Extrinsic means

Let `X` be a square-integrable random vector and `S` a set of vectors, for instance a manifold
embedded in a Euclidean space. The points `p ∈ S` that minimize `q ↦ E ‖X - q‖²` over `S` are the
extrinsic means of `X` on `S`. Since `E ‖X - q‖² = E ‖X - m‖² + ‖m - q‖²` for `m = E X`, they are
the points of `S` nearest to the Euclidean mean `m`. No condition on `S` is needed; if `S` is not
closed there may be no such point.

For an i.i.d. sample the extrinsic sample means are in the same way the points of `S` nearest to
the sample mean `Mₙ`. If the nearest point of `S` is given near `m` by a map `g` which is
differentiable at `m`, the central limit theorem for `Mₙ` and the delta method give the central
limit theorem for the extrinsic sample mean.

## Main results

* `TauCeti.extrinsicMean_iff_average`: for a nonzero finite measure, a point of `S` minimizes the
  integrated squared distance over `S` exactly when it is a nearest point of `S` to the average.
* `TauCeti.extrinsicMean_iff`: for a probability measure, the extrinsic means are the nearest points
  of `S` to the Euclidean mean.
* `TauCeti.tendstoInDistribution_extrinsicMean`: `√n (g(Mₙ) - g(m)) → D Z` in distribution, where
  `D` is the derivative of `g` at `m` and `Z ~ N(0, Cov X)`.
* `TauCeti.tendstoInDistribution_extrinsicSampleMean`: `√n (Tₙ - g(m)) → D Z` in distribution for
  any measurable choice `Tₙ` of extrinsic sample means, if near `m` the only nearest point of `S` is
  the value of `g`.

## References

* A. Bhattacharya and R. Bhattacharya, *Nonparametric Inference on Manifolds: With Applications to
  Shape Spaces*, Cambridge University Press, 2012, Definition 4.1, p. 36, and Propositions 4.2 and
  4.3, pp. 37–38.
* The characterization of extrinsic means and the central limit theorem for `g(Mₙ)` are adapted
  from B. Braams, `lean-CKSD`, `CKSD/Geometry/GeometricStatistics.lean`,
  <https://github.com/bjbraams/lean-CKSD>.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric
open scoped Topology

namespace TauCeti

section NearestPoint

variable {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {X : Ω → F} {S : Set F} {p : F}

/-- For a nonzero finite measure and a square-integrable `X`, a point `p` of a set `S` minimizes
`q ↦ ∫ ‖X - q‖²` over `S` exactly when it is a nearest point of `S` to the average `⨍ X`. -/
theorem extrinsicMean_iff_average [IsFiniteMeasure P] [NeZero P] (hX : MemLp X 2 P) (hp : p ∈ S) :
    (∀ q ∈ S, ∫ ω, ‖X ω - p‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - q‖ ^ 2 ∂P) ↔
      dist (⨍ ω, X ω ∂P) p = infDist (⨍ ω, X ω ∂P) S := by
  have hsplit (c : F) : ∫ ω, ‖X ω - c‖ ^ 2 ∂P =
      ∫ ω, ‖X ω - ⨍ ω', X ω' ∂P‖ ^ 2 ∂P + P.real Set.univ * dist (⨍ ω, X ω ∂P) c ^ 2 := by
    have hc : Integrable (fun ω ↦ ‖X ω - c‖ ^ 2) P :=
      (hX.sub (memLp_const c)).integrable_norm_pow two_ne_zero
    simpa only [Measure.restrict_univ, dist_eq_norm] using
      setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add (measure_ne_top P Set.univ)
        (hX.integrable one_le_two).integrableOn hc.integrableOn
  have hP : 0 < P.real Set.univ := measureReal_univ_pos
  have hle (q : F) : ∫ ω, ‖X ω - p‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - q‖ ^ 2 ∂P ↔
      dist (⨍ ω, X ω ∂P) p ≤ dist (⨍ ω, X ω ∂P) q := by
    rw [hsplit p, hsplit q, add_le_add_iff_left, mul_le_mul_iff_right₀ hP,
      pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [hle]
  rw [← le_infDist ⟨p, hp⟩]
  exact ⟨fun h ↦ h.antisymm (infDist_le_dist_of_mem hp), le_of_eq⟩

/-- **Extrinsic means are nearest points to the Euclidean mean.** For a square-integrable random
vector `X`, a point `p` of a set `S` minimizes `q ↦ E ‖X - q‖²` over `S` exactly when it is a
nearest point of `S` to the mean `E X`. -/
theorem extrinsicMean_iff [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hp : p ∈ S) :
    (∀ q ∈ S, ∫ ω, ‖X ω - p‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - q‖ ^ 2 ∂P) ↔
      dist (∫ ω, X ω ∂P) p = infDist (∫ ω, X ω ∂P) S := by
  simpa only [average_eq_integral] using extrinsicMean_iff_average hX hp

/-- A point `p` of `S` minimizes the sum of the squared distances to the first `n ≠ 0` terms of a
sequence over `S` exactly when it is a nearest point of `S` to their mean. -/
private theorem sum_range_norm_sub_sq_le_iff {κ : Type*} [Fintype κ] {n : ℕ} (hn : n ≠ 0)
    (x : ℕ → EuclideanSpace ℝ κ) {S : Set (EuclideanSpace ℝ κ)} {p : EuclideanSpace ℝ κ}
    (hp : p ∈ S) :
    (∀ q ∈ S, ∑ i ∈ Finset.range n, ‖x i - p‖ ^ 2 ≤ ∑ i ∈ Finset.range n, ‖x i - q‖ ^ 2) ↔
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i) p =
        infDist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i) S := by
  have : NeZero n := ⟨hn⟩
  simpa [average_eq, integral_count, Finset.sum_range] using
    extrinsicMean_iff_average (P := Measure.count) (X := fun i : Fin n ↦ x i) .of_discrete hp

end NearestPoint

section CentralLimitTheorem

variable {κ Ω Ω' : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : ℕ → Ω → EuclideanSpace ℝ κ} {Z : Ω' → EuclideanSpace ℝ κ}

/-- **Central limit theorem for the projected sample mean.** Let `X 0, X 1, …` be i.i.d.
square-integrable random vectors with mean `m` and sample means `Mₙ`, and let `g` have derivative
`D` at `m`, with every `g(Mₙ)` almost everywhere measurable. Then `√n (g(Mₙ) - g(m))` converges in
distribution to `D Z` with `Z ~ N(0, Cov (X 0))`. If `g` is a nearest-point map of a set `S`, then
`g(Mₙ)` is an extrinsic sample mean on `S` and `g(m)` is an extrinsic mean. -/
theorem tendstoInDistribution_extrinsicMean {G : Type*} [SeminormedAddCommGroup G]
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
    (tendstoInDistribution_sqrt_smul_inv_smul_sum_sub hX hindep hident hZ)).1

/-- **Central limit theorem for extrinsic sample means.** Let `X 0, X 1, …` be i.i.d.
square-integrable random vectors with mean `m`, and let `T n` be random points of a set `S` that,
for all large `n`, almost surely minimize `q ↦ ∑ i < n, ‖X i - q‖²` over `S`. Suppose that for
every `x` near `m` the set `S` has no nearest point to `x` other than `g x`, and that `g` has
derivative `D` at `m`. Then `√n (T n - g(m))` converges in distribution to `D Z` with
`Z ~ N(0, Cov (X 0))`. -/
theorem tendstoInDistribution_extrinsicSampleMean
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {S : Set (EuclideanSpace ℝ κ)}
    {T : ℕ → Ω → EuclideanSpace ℝ κ} (hTm : ∀ n, AEMeasurable (T n) P)
    (hT : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, T n ω ∈ S ∧ ∀ q ∈ S,
      ∑ i ∈ Finset.range n, ‖X i ω - T n ω‖ ^ 2 ≤ ∑ i ∈ Finset.range n, ‖X i ω - q‖ ^ 2)
    {g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    (hS : ∀ᶠ x in 𝓝 P[X 0], ∀ q ∈ S, dist x q = infDist x S → q = g x)
    {D : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ} (hg : HasFDerivAt g D P[X 0])
    (hZ : HasLaw Z (multivariateGaussian 0 (covMatrix (P.map (X 0)))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - g P[X 0]))
      atTop (D ∘ Z) (fun _ ↦ P) P' := by
  set M : ℕ → Ω → EuclideanSpace ℝ κ := fun n ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω
  have hclt := tendstoInDistribution_sqrt_smul_inv_smul_sum_sub hX hindep hident hZ
  have hMm (n : ℕ) : AEMeasurable (M n) P :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).fun_const_smul _
  have hlln : TendstoInMeasure P M atTop fun _ ↦ P[X 0] :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hMm n).aestronglyMeasurable)
      (strong_law_ae X (hX.integrable one_le_two) (fun _ _ h ↦ hindep.indepFun h) hident)
  -- With probability tending to one, `T n` is the value of `g` at the sample mean.
  have hne : Tendsto (fun n ↦ P {ω | g (M n ω) ≠ T n ω}) atTop (𝓝 0) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hS
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendstoInMeasure_iff_dist.1 hlln ε hε) (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hT, eventually_ne_atTop 0] with n hn hn0
    exact measure_mono_ae (hn.mono fun ω hω hgT ↦ not_lt.1 fun hlt ↦ hgT (hball hlt _ hω.1
      ((sum_range_norm_sub_sq_le_iff hn0 _ hω.1).1 hω.2)).symm)
  have hrate : Tendsto (fun n : ℕ ↦ ‖√(n : ℝ)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  -- Hence the linearization error of the delta method also vanishes for `T n`.
  have herr : TendstoInMeasure P (fun (n : ℕ) ω ↦
      √(n : ℝ) • (T n ω - g P[X 0]) - D (√(n : ℝ) • (M n ω - P[X 0]))) atTop fun _ ↦ 0 := by
    refine (tendstoInProbability_iff_tendstoInMeasure.1 (hg.tendstoInProbability_smul_sub_sub hrate
      fun _ ↦ hclt.exists_measure_nnnorm_ge_le)).congr_of_tendsto_measure_ne
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hne (fun _ ↦ zero_le)
        fun n ↦ measure_mono fun ω hω hgT ↦ hω ?_)
    rw [hgT]
  refine (hclt.continuous_comp D.continuous).of_tendstoInProbability_dist
    (fun n ↦ ((hTm n).sub_const _).fun_const_smul _) (tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_)
  simpa only [dist_eq_norm, sub_zero, norm_norm, Function.comp_apply] using
    tendstoInMeasure_iff_dist.1 herr ε hε

end CentralLimitTheorem

end TauCeti
