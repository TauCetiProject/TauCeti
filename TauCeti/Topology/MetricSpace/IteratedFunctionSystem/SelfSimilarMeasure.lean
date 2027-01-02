/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CodingMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.MeasureTheory.Integral.Bochner.SMulMeasure
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.ProductMeasure

/-!
# Self-similar measures of an iterated function system

Let `F : TauCeti.IFS ι X` be an iterated function system with a finite index type on a metric space
`X` with its Borel σ-algebra, and let `p : ι → ℝ≥0∞` be a family of weights. A measure `μ` on `X`
is *self-similar* for `F` with weights `p` (`TauCeti.IFS.IsSelfSimilarMeasure`) when
`∑ i, p i • μ.map (F i) = μ`, that is, `μ A = ∑ i, p i * μ ((F i)⁻¹' A)` for every measurable
set `A` (`TauCeti.IFS.isSelfSimilarMeasure_iff`).

The main results are the measure half of Hutchinson's theorem.

* *Existence.* If `π` is a coding map of `F` and `ρ` a probability measure on `ι`, the image under
  `π` of the product measure `ρ^ℕ` on `ℕ → ι` is self-similar with weights `fun i ↦ ρ {i}`
  (`TauCeti.IFS.IsCodingMap.isSelfSimilarMeasure_map_infinitePi`): the product measure splits as
  the product of its first coordinate and the shifted sequence, and the coding equation turns
  this splitting into the invariance equation.
* *Uniqueness.* Two self-similar probability measures with the same weights are equal
  (`TauCeti.IFS.IsSelfSimilarMeasure.unique`), in every metric space: no completeness and no
  attractor is needed. The operator `g ↦ ∑ i, p i * g ∘ F i` preserves the integral of a bounded
  continuous function against a self-similar probability measure, and multiplies Lipschitz
  constants by at most the largest ratio. Its iterates therefore make every bounded Lipschitz
  function asymptotically constant, with the same integral against both measures. This is
  Hutchinson's contraction argument for the distance between measures dual to Lipschitz
  functions (Hutchinson 1981, 4.4(1)), run on bounded Lipschitz functions, which determine a
  finite Borel measure (`MeasureTheory.ext_of_forall_integral_eq_of_lipschitzWith`), so that no
  assumption on the supports is needed.
* *Mass on the attractor.* A self-similar probability measure gives an attractor mass one
  (`TauCeti.IFS.IsAttractor.measure_eq_one`): the thickening of the attractor by `δ` has at most
  the mass of its thickening by `max rᵢ · δ`, and the thickenings by large `δ` exhaust `X`.
  The weights are arbitrary here; evaluating the invariance equation on `X` shows that they sum
  to `1` (`TauCeti.IFS.IsSelfSimilarMeasure.sum_eq_one`), and integrating a function against it
  splits the integral over the maps of `F` (`TauCeti.IFS.IsSelfSimilarMeasure.integral_eq`).
  Hence almost every point lies in the attractor (`TauCeti.IFS.IsAttractor.ae_mem`), and a function
  continuous on the attractor is integrable (`TauCeti.IFS.IsAttractor.integrable_of_continuousOn`).
  When the image `F i '' K` is disjoint from the other images, a set `A` that meets the attractor
  `K` only inside `F i '' K` has mass `p i * μ.map (F i) A`
  (`TauCeti.IFS.IsAttractor.measure_eq_mul_map_apply`).

Consequently a system with an attractor has, for every family of weights summing to `1`, exactly
one self-similar probability measure (`TauCeti.IFS.IsAttractor.existsUnique_isSelfSimilarMeasure`),
and so does every system on a nonempty complete metric space
(`TauCeti.IFS.existsUnique_isSelfSimilarMeasure`).

A map that semiconjugates the maps of one system to those of another sends self-similar measures to
self-similar measures, with the weights added up over the maps of the first system that have the
same image (`TauCeti.IFS.IsSelfSimilarMeasure.map`).

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747,
  section 4.4.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 2.1.1(ii).
-/

public section

open Filter Function Metric MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace TauCeti.IFS

variable {ι X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A self-similar measure of an iterated function system `F` with weights `p`: a measure `μ`
with `∑ i, p i • μ.map (F i) = μ`. -/
structure IsSelfSimilarMeasure [Fintype ι] (F : IFS ι X) (p : ι → ℝ≥0∞) (μ : Measure X) :
    Prop where
  /-- The invariance equation of a self-similar measure. -/
  sum_smul_map_eq : ∑ i, p i • μ.map (F i) = μ

variable [BorelSpace X] {F : IFS ι X} {p : ι → ℝ≥0∞} {μ ν : Measure X}

section Fintype

variable [Fintype ι]

/-- A measure is self-similar with weights `p` exactly when `μ A = ∑ i, p i * μ ((F i)⁻¹' A)` for
every measurable set `A`. -/
theorem isSelfSimilarMeasure_iff :
    F.IsSelfSimilarMeasure p μ ↔ ∀ A, MeasurableSet A → μ A = ∑ i, p i * μ (F i ⁻¹' A) := by
  have h (A : Set X) (hA : MeasurableSet A) :
      (∑ i, p i • μ.map (F i)) A = ∑ i, p i * μ (F i ⁻¹' A) := by
    simp [Measure.map_apply (F.continuous _).measurable hA]
  refine ⟨fun hμ A hA ↦ ?_, fun hμ ↦ ⟨Measure.ext fun A hA ↦ (h A hA).trans (hμ A hA).symm⟩⟩
  rw [← h A hA, hμ.sum_smul_map_eq]

namespace IsSelfSimilarMeasure

/-- The invariance equation of a self-similar measure, evaluated on a measurable set. -/
theorem measure_eq (hμ : F.IsSelfSimilarMeasure p μ) {A : Set X} (hA : MeasurableSet A) :
    μ A = ∑ i, p i * μ (F i ⁻¹' A) :=
  isSelfSimilarMeasure_iff.1 hμ A hA

/-- **Invariance of integrals.** Against a self-similar measure, the integral of an integrable
function is the sum of the integrals of its compositions with the maps of the system, weighted by
the weights. -/
theorem integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ : F.IsSelfSimilarMeasure p μ) {g : X → E} (hg : Integrable g μ) :
    ∫ x, g x ∂μ = ∑ i, (p i).toReal • ∫ x, g (F i x) ∂μ := by
  conv_lhs => rw [← hμ.sum_smul_map_eq]
  exact integral_sum_smul_map (fun i ↦ (F.continuous i).aemeasurable)
    (by rwa [hμ.sum_smul_map_eq])

/-- The weights of a self-similar probability measure sum to `1`. -/
theorem sum_eq_one [IsProbabilityMeasure μ] (hμ : F.IsSelfSimilarMeasure p μ) : ∑ i, p i = 1 := by
  simpa using (hμ.measure_eq MeasurableSet.univ).symm

/-- A constant multiple `c • μ` of a self-similar measure `μ` is self-similar with the same
weights. -/
protected theorem smul (hμ : F.IsSelfSimilarMeasure p μ) (c : ℝ≥0∞) :
    F.IsSelfSimilarMeasure p (c • μ) := by
  have h (i : ι) : p i • (c • μ).map (F i) = c • (p i • μ.map (F i)) := by
    rw [Measure.map_smul c (F.continuous i).aemeasurable, smul_comm]
  exact ⟨by rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.smul_sum, hμ.sum_smul_map_eq]⟩

/-- **Images of self-similar measures.** Let `σ` semiconjugate each map `F i` to `G (π i)`. If `μ`
is self-similar for `F` with weights `p`, then `μ.map σ` is self-similar for `G`, where the weight
of `k` is the sum of the weights `p i` with `π i = k`. This is the measure counterpart of
`TauCeti.IFS.IsAttractor.image`; here `π` need not be surjective. -/
protected theorem map {κ Y : Type*} [Fintype κ] [DecidableEq κ] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {G : IFS κ Y} {q : κ → ℝ≥0∞} {σ : X → Y} {π : ι → κ}
    (hμ : F.IsSelfSimilarMeasure p μ) (hσ : AEMeasurable σ μ)
    (h : ∀ i, Semiconj σ (F i) (G (π i))) (hq : ∀ k, ∑ i with π i = k, p i = q k) :
    G.IsSelfSimilarMeasure q (μ.map σ) := by
  have hsum : AEMeasurable σ (∑ i, p i • μ.map (F i)) := by rwa [hμ.sum_smul_map_eq]
  -- The two systems push `μ` forward to the same measure along `F i` and `G (π i)`.
  have hmap (i : ι) : (p i • μ.map (F i)).map σ = p i • (μ.map σ).map (G (π i)) := by
    rcases eq_or_ne (p i) 0 with hi | hi
    · simp [hi]
    have hσi : AEMeasurable σ (μ.map (F i)) := (aemeasurable_smul_measure_iff hi).1
      (hsum.mono_measure (Finset.single_le_sum (f := fun i ↦ p i • μ.map (F i))
        (fun _ _ ↦ Measure.zero_le _) (Finset.mem_univ i)))
    rw [Measure.map_smul _ hσi, hσi.map_map_of_aemeasurable (F.continuous i).aemeasurable,
      (G.continuous _).aemeasurable.map_map_of_aemeasurable hσ, (h i).comp_eq]
  constructor
  calc ∑ k, q k • (μ.map σ).map (G k)
      = ∑ k, ∑ i with π i = k, p i • (μ.map σ).map (G (π i)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hq, Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
    _ = μ.map σ := by
        rw [Finset.sum_fiberwise, ← Finset.sum_congr rfl fun i _ ↦ hmap i,
          ← Measure.map_finset_sum' hsum, hμ.sum_smul_map_eq]

end IsSelfSimilarMeasure

end Fintype

/-! ### Mass on the attractor -/

namespace IsAttractor

variable [Fintype ι] {K : Set X}

/-- Under the invariance equation with weights summing to `1`, the thickening of an attractor by
`δ` has at most the mass of its thickening by `F.maxRatio * δ`. -/
private theorem measure_thickening_le_mul [IsProbabilityMeasure μ] (hK : F.IsAttractor K)
    (hμ : F.IsSelfSimilarMeasure p μ) (δ : ℝ) :
    μ (thickening δ K) ≤ μ (thickening (F.maxRatio * δ) K) := by
  have := hK.nonempty_index
  have hsub (i : ι) : thickening δ K ⊆ F i ⁻¹' thickening (F.maxRatio * δ) K := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.1 hx
    refine mem_thickening_iff.2 ⟨F i k, hK.image_subset i (mem_image_of_mem _ hk), ?_⟩
    calc dist (F i x) (F i k) ≤ F.ratio i * dist x k := (F.lipschitz i).dist_le_mul x k
      _ ≤ F.maxRatio * dist x k := by gcongr; exact_mod_cast F.ratio_le_maxRatio i
      _ < F.maxRatio * δ := by gcongr; exact_mod_cast F.maxRatio_pos
  calc μ (thickening δ K) = ∑ i, p i * μ (thickening δ K) := by
        rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
    _ ≤ ∑ i, p i * μ (F i ⁻¹' thickening (F.maxRatio * δ) K) := by
        gcongr with i
        exact hsub i
    _ = μ (thickening (F.maxRatio * δ) K) :=
        (hμ.measure_eq isOpen_thickening.measurableSet).symm

/-- Every thickening of an attractor by a positive radius has full mass under a self-similar
probability measure. -/
private theorem measure_thickening_eq_one [IsProbabilityMeasure μ] (hK : F.IsAttractor K)
    (hμ : F.IsSelfSimilarMeasure p μ) {ε : ℝ} (hε : 0 < ε) : μ (thickening ε K) = 1 := by
  have := hK.nonempty_index
  set r : ℝ := (F.maxRatio : ℝ)
  have hr₀ : 0 < r := by exact_mod_cast F.maxRatio_pos
  have hr₁ : r < 1 := by exact_mod_cast F.maxRatio_lt_one
  -- Iterating, the thickening by `ε / rⁿ` has at most the mass of the thickening by `ε`.
  have hle (n : ℕ) (δ : ℝ) : μ (thickening δ K) ≤ μ (thickening (r ^ n * δ) K) := by
    induction n generalizing δ with
    | zero => simp
    | succ n ih =>
      calc μ (thickening δ K) ≤ μ (thickening (r * δ) K) := hK.measure_thickening_le_mul hμ δ
        _ ≤ μ (thickening (r ^ n * (r * δ)) K) := ih _
        _ = μ (thickening (r ^ (n + 1) * δ) K) := by rw [pow_succ, mul_assoc]
  have hmono : Monotone fun n : ℕ ↦ thickening (ε / r ^ n) K := fun m n hmn ↦
    thickening_mono (div_le_div_of_nonneg_left hε.le (pow_pos hr₀ n)
      (pow_le_pow_of_le_one hr₀.le hr₁.le hmn)) K
  -- These thickenings exhaust `X`, since `K` is nonempty and `ε / rⁿ → ∞`.
  have hcover : (⋃ n : ℕ, thickening (ε / r ^ n) K) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hk⟩ := hK.nonempty
    have hd : 0 < dist x k + 1 := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hd) hr₁
    refine mem_iUnion.2 ⟨n, mem_thickening_iff.2 ⟨k, hk, ?_⟩⟩
    rw [lt_div_iff₀ (pow_pos hr₀ n)]
    rw [lt_div_iff₀ hd] at hn
    nlinarith [pow_pos hr₀ n, dist_nonneg (x := x) (y := k)]
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ (⋃ n : ℕ, thickening (ε / r ^ n) K) := by rw [hcover, measure_univ]
    _ = ⨆ n : ℕ, μ (thickening (ε / r ^ n) K) := hmono.measure_iUnion
    _ ≤ μ (thickening ε K) := iSup_le fun n ↦ by
        simpa [mul_div_cancel₀ _ (pow_pos hr₀ n).ne'] using hle n (ε / r ^ n)

/-- **A self-similar measure is carried by the attractor.** If `K` is an attractor of `F` and `μ` a
probability measure with `∑ i, p i • μ.map (F i) = μ`, then `μ K = 1`, for arbitrary weights `p`
(Hutchinson 1981, 4.4(4)). -/
theorem measure_eq_one [IsProbabilityMeasure μ] (hK : F.IsAttractor K)
    (hμ : F.IsSelfSimilarMeasure p μ) : μ K = 1 :=
  -- The thickening masses tend to `μ K`, and they are all `1`.
  tendsto_nhds_unique (tendsto_measure_thickening_of_isClosed ⟨1, one_pos, measure_ne_top μ _⟩
    hK.isCompact.isClosed) (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
      fun _ hε ↦ (hK.measure_thickening_eq_one hμ hε).symm))

/-- Almost every point, for a self-similar probability measure, lies in the attractor. -/
theorem ae_mem [IsProbabilityMeasure μ] (hK : F.IsAttractor K)
    (hμ : F.IsSelfSimilarMeasure p μ) : ∀ᵐ x ∂μ, x ∈ K :=
  (mem_ae_iff_prob_eq_one hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ)

/-- A function continuous on the attractor is integrable against a self-similar probability
measure. -/
theorem integrable_of_continuousOn {E : Type*} [NormedAddCommGroup E] [IsProbabilityMeasure μ]
    (hK : F.IsAttractor K) (hμ : F.IsSelfSimilarMeasure p μ) {g : X → E}
    (hg : ContinuousOn g K) : Integrable g μ :=
  integrable_of_continuousOn_of_measure_compl_eq_zero hK.isCompact (hK.ae_mem hμ) hg

/-- **Mass of a set inside one image.** Let `K` be an attractor of `F` and `μ` a self-similar
probability measure with weights `p`. If the image `F i '' K` is disjoint from the other images
and a set `A` meets `K` only inside `F i '' K`, then `μ A = p i * μ.map (F i) A`: the other terms
of the invariance equation vanish. -/
theorem measure_eq_mul_map_apply [IsProbabilityMeasure μ] (hK : F.IsAttractor K)
    (hμ : F.IsSelfSimilarMeasure p μ) {i : ι} (hd : ∀ j, j ≠ i → Disjoint (F i '' K) (F j '' K))
    {A : Set X} (hAi : A ∩ K ⊆ F i '' K) : μ A = p i * μ.map (F i) A := by
  have hKc : μ Kᶜ = 0 :=
    (prob_compl_eq_zero_iff hK.isCompact.isClosed.measurableSet).2 (hK.measure_eq_one hμ)
  calc μ A = (∑ j, p j • μ.map (F j)) A := by rw [hμ.sum_smul_map_eq]
    _ = ∑ j, p j * μ.map (F j) A := by simp
    _ = p i * μ.map (F i) A := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ mul_eq_zero_of_right _ ?_) (by simp)
      -- `A` misses the image `F j '' K`, whose preimage under `F j` contains `K`.
      have hAj : A ⊆ (F j '' K)ᶜ := fun a ha ↦ mem_compl fun haj ↦
        disjoint_left.1 (hd j hji) (hAi ⟨ha, hK.image_subset j haj⟩) haj
      refine measure_mono_null hAj ?_
      rw [Measure.map_apply (F.continuous j).measurable
        (hK.isCompact.image (F.continuous j)).isClosed.measurableSet.compl, preimage_compl]
      exact measure_mono_null (compl_subset_compl.2 (subset_preimage_image _ _)) hKc

end IsAttractor

/-! ### Uniqueness -/

section Uniqueness

variable [Fintype ι]

/-- The transfer operator `g ↦ ∑ i, p i * g ∘ F i`, dual to the invariance equation. -/
private noncomputable def transfer (F : IFS ι X) (p : ι → ℝ≥0∞) (g : X → ℝ) (x : X) : ℝ :=
  ∑ i, (p i).toReal * g (F i x)

omit [MeasurableSpace X] [BorelSpace X] in
/-- The transfer operator preserves the bound `|g| ≤ 1`. -/
private theorem abs_transfer_le (hp : ∑ i, p i = 1) {g : X → ℝ} (hg : ∀ x, |g x| ≤ 1) (x : X) :
    |transfer F p g x| ≤ 1 := by
  simpa only [transfer, PMF.ofFintype_apply] using
    (PMF.ofFintype p hp).abs_sum_toReal_mul_le (ψ := fun i ↦ g (F i x)) fun i ↦ hg (F i x)

omit [MeasurableSpace X] [BorelSpace X] in
/-- The transfer operator multiplies Lipschitz constants by at most the largest ratio. -/
private theorem lipschitzWith_transfer (hp : ∑ i, p i = 1) {K : ℝ≥0} {g : X → ℝ}
    (hg : LipschitzWith K g) : LipschitzWith (F.maxRatio * K) (transfer F p g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hdist : dist (transfer F p g x) (transfer F p g y)
      = |∑ i, (p i).toReal * (g (F i x) - g (F i y))| := by
    simp [transfer, Real.dist_eq, mul_sub, Finset.sum_sub_distrib]
  rw [hdist]
  simpa only [PMF.ofFintype_apply, NNReal.coe_mul] using
    (PMF.ofFintype p hp).abs_sum_toReal_mul_le (ψ := fun i ↦ g (F i x) - g (F i y)) fun i ↦
      calc |g (F i x) - g (F i y)| = dist (g (F i x)) (g (F i y)) := (Real.dist_eq _ _).symm
        _ ≤ K * dist (F i x) (F i y) := hg.dist_le_mul _ _
        _ ≤ K * (F.ratio i * dist x y) := by gcongr; exact (F.lipschitz i).dist_le_mul x y
        _ ≤ F.maxRatio * K * dist x y := by
            rw [mul_left_comm, ← mul_assoc]
            gcongr
            exact_mod_cast F.ratio_le_maxRatio i

/-- Against a self-similar probability measure, the transfer operator preserves the integral of
a bounded continuous function. -/
private theorem integral_transfer [IsProbabilityMeasure μ] (hμ : F.IsSelfSimilarMeasure p μ)
    {g : X → ℝ} (hgc : Continuous g) (hg : ∀ x, |g x| ≤ 1) :
    ∫ x, transfer F p g x ∂μ = ∫ x, g x ∂μ := by
  have hint (ν : Measure X) [IsFiniteMeasure ν] {f : X → X} (hf : Continuous f) :
      Integrable (fun x ↦ g (f x)) ν :=
    Integrable.of_bound (hgc.comp hf).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg (f x))
  unfold transfer
  rw [hμ.integral_eq (g := g) (hint μ continuous_id),
    integral_finsetSum _ fun i _ ↦ (hint μ (F.continuous i)).const_mul _]
  simp_rw [integral_const_mul, smul_eq_mul]

/-- Against a self-similar probability measure, the integral of a bounded `1`-Lipschitz function
differs from its `n`-th transfer at a point `x₀` by an amount tending to `0` with `n`. -/
private theorem tendsto_integral_sub_transfer_iterate [IsProbabilityMeasure μ]
    (hμ : F.IsSelfSimilarMeasure p μ) {g : X → ℝ} (hgl : LipschitzWith 1 g)
    (hg : ∀ x, |g x| ≤ 1) (x₀ : X) :
    Tendsto (fun n ↦ ∫ x, g x ∂μ - (transfer F p)^[n] g x₀) atTop (𝓝 0) := by
  have hp := hμ.sum_eq_one
  have hlip (n : ℕ) : LipschitzWith (F.maxRatio ^ n) ((transfer F p)^[n] g) := by
    induction n with
    | zero => simpa using hgl
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ']
      exact lipschitzWith_transfer hp ih
  have hbd (n : ℕ) (x : X) : |(transfer F p)^[n] g x| ≤ 1 := by
    induction n generalizing x with
    | zero => exact hg x
    | succ n ih =>
      rw [iterate_succ_apply']
      exact abs_transfer_le hp ih x
  have hinv (n : ℕ) : ∫ x, (transfer F p)^[n] g x ∂μ = ∫ x, g x ∂μ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', integral_transfer hμ (hlip n).continuous (hbd n), ih]
  -- The integrand `Tⁿ g x - Tⁿ g x₀` is bounded by `2` and tends to `0` at every `x`.
  have hlim : Tendsto (fun n ↦ ∫ x, ((transfer F p)^[n] g x - (transfer F p)^[n] g x₀) ∂μ)
      atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2)
      (fun n ↦ ((hlip n).continuous.sub continuous_const).aestronglyMeasurable)
      (integrable_const 2) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      linarith [abs_sub ((transfer F p)^[n] g x) ((transfer F p)^[n] g x₀), hbd n x, hbd n x₀]
    · refine squeeze_zero_norm (fun n ↦ (hlip n).dist_le_mul x x₀) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one F.maxRatio.coe_nonneg
        (by exact_mod_cast F.maxRatio_lt_one)).mul_const (dist x x₀)
  refine (integral_zero X ℝ ▸ hlim).congr fun n ↦ ?_
  rw [integral_sub (Integrable.of_bound (hlip n).continuous.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbd n x)) (integrable_const _),
    integral_const, hinv n]
  simp

/-- **Uniqueness of self-similar measures.** Two self-similar probability measures of an iterated
function system with finitely many maps and the same weights are equal. No completeness and no
attractor is needed (compare Hutchinson 1981, 4.4(1), and Bishop and Peres, Theorem 2.1.1(ii),
where uniqueness is among measures of bounded support or on the attractor). -/
theorem IsSelfSimilarMeasure.unique [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : F.IsSelfSimilarMeasure p μ) (hν : F.IsSelfSimilarMeasure p ν) : μ = ν := by
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  refine ext_of_forall_integral_eq_of_lipschitzWith fun g hgl hg ↦ ?_
  have hg' (x : X) : |g x| ≤ 1 := by simpa using hg x
  refine sub_eq_zero.1 (tendsto_nhds_unique (l := (atTop : Filter ℕ)) tendsto_const_nhds ?_)
  simpa using (tendsto_integral_sub_transfer_iterate hμ hgl hg' x₀).sub
    (tendsto_integral_sub_transfer_iterate hν hgl hg' x₀)

end Uniqueness

/-! ### Existence -/

section Existence

variable [Fintype ι]

/-- **The self-similar measure as the image of a product measure.** If `π` is a coding map of `F`
and `ρ` a probability measure on the finite index type `ι`, the image under `π` of the product
measure `ρ^ℕ` on `ℕ → ι` is self-similar with weights `fun i ↦ ρ {i}`
(Hutchinson 1981, 4.4(4)(i)). -/
theorem IsCodingMap.isSelfSimilarMeasure_map_infinitePi [TopologicalSpace ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {π : (ℕ → ι) → X} (hπ : F.IsCodingMap π)
    (ρ : Measure ι) [IsProbabilityMeasure ρ] :
    F.IsSelfSimilarMeasure (fun i ↦ ρ {i}) ((Measure.infinitePi fun _ : ℕ ↦ ρ).map π) := by
  -- Every subset of the finite type `ι` is measurable, so continuous maps on `ℕ → ι` are
  -- measurable.
  have : OpensMeasurableSpace ι :=
    ⟨MeasurableSpace.generateFrom_le fun s _ ↦ s.to_countable.measurableSet⟩
  have hπm : Measurable π := hπ.continuous.measurable
  -- `π x = F (x 0) (π (σ x))`, read through the splitting of `x` into `(x 0, σ x)`.
  have hm : Measurable fun q : ι × (ℕ → ι) ↦ F q.1 (π q.2) :=
    measurable_from_prod_countable_right fun i ↦ (F.continuous i).measurable.comp hπm
  refine isSelfSimilarMeasure_iff.2 fun A hA ↦ ?_
  have hS : MeasurableSet ((fun q : ι × (ℕ → ι) ↦ F q.1 (π q.2)) ⁻¹' A) := hm hA
  have hsplit : π ⁻¹' A = (fun x : ℕ → ι ↦ (x 0, fun n ↦ x (n + 1))) ⁻¹'
      ((fun q : ι × (ℕ → ι) ↦ F q.1 (π q.2)) ⁻¹' A) := by
    ext x
    simp [← hπ.apply_eq]
  rw [Measure.map_apply hπm hA, hsplit, ← Measure.map_apply (by fun_prop) hS,
    TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ, Measure.prod_apply hS,
    lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Both sides are `ρ {i}` times the mass of `{η | F i (π η) ∈ A}`.
  rw [mul_comm, Measure.map_apply hπm ((F.continuous i).measurable hA)]
  simp only [preimage_preimage]

/-- **Existence and uniqueness of the self-similar measure, given an attractor.** If `F` has an
attractor and `p` is a family of weights summing to `1`, there is exactly one probability measure
`μ` with `∑ i, p i • μ.map (F i) = μ`. No completeness is needed. -/
theorem IsAttractor.existsUnique_isSelfSimilarMeasure {K : Set X} (hK : F.IsAttractor K)
    (hp : ∑ i, p i = 1) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ F.IsSelfSimilarMeasure p μ := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨π, hπ⟩ := hK.exists_isCodingMap
  let ρ := (PMF.ofFintype p hp).toMeasure
  have hρ (i : ι) : ρ {i} = p i := by
    simp [ρ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  have hρ' : (fun i ↦ ρ {i}) = p := funext hρ
  have h := hπ.isSelfSimilarMeasure_map_infinitePi ρ
  rw [hρ'] at h
  exact ⟨_, ⟨inferInstance, h⟩, fun μ ⟨_, hμ⟩ ↦ hμ.unique h⟩

variable (F) in
/-- **Existence and uniqueness of the self-similar measure** (Hutchinson 1981, 4.4(1); Bishop and
Peres, Theorem 2.1.1(ii)). For an iterated function system with finitely many maps on a nonempty
complete metric space and a family of weights `p` summing to `1`, there is exactly one probability
measure `μ` with `∑ i, p i • μ.map (F i) = μ`. -/
theorem existsUnique_isSelfSimilarMeasure [CompleteSpace X] [Nonempty X] (hp : ∑ i, p i = 1) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ F.IsSelfSimilarMeasure p μ := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp
  exact F.isAttractor_attractor.existsUnique_isSelfSimilarMeasure hp

end Existence

end TauCeti.IFS
