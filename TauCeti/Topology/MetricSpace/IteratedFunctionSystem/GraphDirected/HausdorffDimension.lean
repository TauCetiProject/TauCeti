/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Union
import TauCeti.MeasureTheory.Measure.Hausdorff.BallCover
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Disjoint
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Weights
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.VolumeCount

/-!
# The Hausdorff dimension of graph-directed sets

Let `G : TauCeti.GraphIFS V ι E` be a graph-directed system of similarities with finitely many edges
on a finite-dimensional real normed space `E`, satisfying the open set condition
(`TauCeti.GraphIFS.OpenSetCondition`), and let `K` be an attractor of `G`. Let `s` be a real number
and `h` a family of weights on the vertices.

* If `h v ≤ ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e)` for every vertex `v`, then the
  `s`-dimensional Hausdorff measure of `K v` is positive at every vertex `v` with `h v ≠ 0`
  (`TauCeti.GraphIFS.IsAttractor.hausdorffMeasure_pos_of_openSetCondition`).
* If all weights are positive and equality holds, then every set `K v` has Hausdorff dimension `s`
  (`TauCeti.GraphIFS.IsAttractor.dimH_eq_of_openSetCondition`), and its `s`-dimensional Hausdorff
  measure is finite by `TauCeti.GraphIFS.IsAttractor.hausdorffMeasure_lt_top`.

The equality says that `h` is an eigenvector, for the eigenvalue `1`, of the matrix whose `(v, w)`
entry is the sum of `G.ratio e ^ s` over the edges `e` from `v` to `w`. For a strongly connected
graph there is exactly one `s` for which this matrix has spectral radius `1`, and the
Perron–Frobenius theorem then provides a positive eigenvector; this is the theorem of Mauldin and
Williams, `TauCeti.GraphIFS.IsAttractor.dimH_eq_of_perronRoot_eq_one` in the file
`GraphDirected/MauldinWilliams.lean`. Here the graph need not be strongly connected, and in the
first statement some of the weights may vanish.

The proof is a counting form of the argument of Mauldin and Williams. Let finitely many open
balls `W j` of radii `ρ j`, where `0 < ρ j < 1`, cover `K v`. Every long walk from `v` begins with a
stopping word at one of the scales `ρ j` whose image of the attractor meets `W j`. Splitting the
weight `h v` along walks bounds it by a constant times the sum of the `s`-th powers of the ratios of
these stopping words (`TauCeti.GraphIFS.le_mul_sum_wordRatio_rpow`). By the open set condition and a
comparison of volumes, their number is bounded for each `j`, independently of the cover, so `h v` is
at most a constant times `∑ j, ρ j ^ s`.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829, Theorem 3 and Lemma V.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Theorem 2.2.2 and Lemma 2.2.5,
  for the counting argument in the case of one vertex.
-/

public section

open Filter Metric MeasureTheory Module Set Topology
open scoped NNReal ENNReal

namespace TauCeti.GraphIFS

variable {V ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : GraphIFS V ι E} {K : V → Set E}

section Borel

variable [MeasurableSpace E] [BorelSpace E]

/-- For a similarity system satisfying the open set condition with an attractor `K`, there is a
constant `N` such that, for every `ρ > 0` and every point `x`, at most `N` walks from `v` that are
stopping words at scale `ρ` send a point of the set of their last vertex within distance `ρ` of
`x`. -/
private theorem IsAttractor.exists_card_le_of_openSetCondition [Finite ι] (hK : G.IsAttractor K)
    (hG : G.IsSimilarity) (hO : G.OpenSetCondition) (v : V) :
    ∃ N : ℕ, ∀ ρ : ℝ≥0, 0 < ρ → ∀ (x : E) (T : Finset (List ι)),
      (∀ σ ∈ T, σ ∈ G.stoppingWords ρ ∧
        ∃ w, G.IsWalk v w σ ∧ ∃ k ∈ K w, dist (G.wordMap σ k) x ≤ ρ) → T.card ≤ N := by
  obtain ⟨U, hUo, hU₀, hU, hdisj⟩ := openSetCondition_iff.1 hO
  have : Nonempty V := ⟨v⟩
  have : Finite V := Finite.of_surjective G.src hK.surjective_src
  have : Nonempty ι := hK.surjective_src.nonempty
  -- Take a ball in each set `U w`. All the balls and all the sets `K w` lie in one bounded set.
  choose u hu using hU₀
  choose r hr hrU using fun w ↦ Metric.isOpen_iff.1 (hUo w) (u w) (hu w)
  let B : Set E := ⋃ w, ball (u w) (r w) ∪ K w
  have hB : Bornology.IsBounded B :=
    Bornology.isBounded_iUnion.2 fun w ↦ isBounded_ball.union (hK.isCompact w).isBounded
  obtain ⟨w₀, hw₀⟩ := Finite.exists_min fun w ↦ μH[finrank ℝ E] (ball (u w) (r w))
  obtain ⟨N, hN⟩ := hG.exists_card_le_of_sum_hausdorffMeasure_le hB
    (measure_ball_pos μH[finrank ℝ E] (u w₀) (hr w₀)).ne'
  -- To a walk from `v` to `w` assign the ball in `U w`.
  let A (σ : List ι) : Set E := ⋃ (w) (_ : G.IsWalk v w σ), ball (u w) (r w)
  have hA {w : V} {σ : List ι} (h : G.IsWalk v w σ) : A σ = ball (u w) (r w) :=
    (iUnion₂_subset fun w' h' ↦ by rw [h'.unique h]).antisymm
      (subset_iUnion₂ (s := fun w (_ : G.IsWalk v w σ) ↦ ball (u w) (r w)) w h)
  refine ⟨N, fun ρ hρ x T hT ↦ hN ρ hρ x T A (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_) ?_⟩
  · obtain ⟨hσρ, w, -, k, hk, hkx⟩ := hT σ hσ
    exact ⟨hσρ, k, subset_closure (mem_iUnion.2 ⟨w, .inr hk⟩), hkx⟩
  · obtain ⟨-, w, hw, -⟩ := hT σ hσ
    rw [hA hw]
    exact ⟨subset_union_left.trans (subset_iUnion (fun w ↦ ball (u w) (r w) ∪ K w) w), hw₀ w⟩
  -- Distinct stopping words at one scale are incomparable, so the images are pairwise disjoint.
  refine (measure_biUnion_finset (fun σ hσ τ hτ hne ↦ ?_) fun σ hσ ↦ ?_).ge
  · obtain ⟨hσρ, w, hw, -⟩ := hT σ hσ
    obtain ⟨hτρ, w', hw', -⟩ := hT τ hτ
    simp only [Function.onFun, hA hw, hA hw']
    exact (disjoint_wordMap_image (fun e ↦ (hG.injective e).injOn) hU hdisj hw hw'
      (fun h ↦ hne (IFS.eq_of_prefix_of_mem_stoppingWords hσρ hτρ h))
      fun h ↦ hne (IFS.eq_of_prefix_of_mem_stoppingWords hτρ hσρ h).symm).mono
        (image_mono (hrU w)) (image_mono (hrU w'))
  · obtain ⟨-, w, hw, -⟩ := hT σ hσ
    rw [hA hw]
    exact isOpen_ball.measurableSet.image_of_continuousOn_injOn
      (G.lipschitzWith_wordMap σ).continuous.continuousOn
      (G.wordMap_injective hG.injective σ).injOn

variable [DecidableEq V] [Fintype ι] {s : ℝ} {h : V → ℝ≥0}

/-- The estimate behind the theorem of Mauldin and Williams: under its hypotheses the weight of `v`
is at most a constant times `∑ ρ ^ s` over the pairs `(x, ρ)` of a finite set `J` whenever the balls
`ball x ρ` have radii `0 < ρ < 1` and cover `K v`. -/
private theorem IsAttractor.exists_forall_le_mul_sum_rpow (hK : G.IsAttractor K)
    (hG : G.IsSimilarity) (hO : G.OpenSetCondition) (hs₀ : 0 ≤ s)
    (hs : ∀ v, h v ≤ ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e)) (v : V) :
    ∃ C : ℝ≥0, ∀ J : Finset (E × ℝ), (∀ p ∈ J, 0 < p.2 ∧ p.2 < 1) →
      K v ⊆ ⋃ p ∈ J, ball p.1 p.2 → h v ≤ C * ∑ p ∈ J, p.2.toNNReal ^ s := by
  classical
  have : Nonempty V := ⟨v⟩
  have := Finite.of_surjective G.src hK.surjective_src
  obtain ⟨w₀, hw₀⟩ := Finite.exists_max h
  obtain ⟨N, hN⟩ := hK.exists_card_le_of_openSetCondition hG hO v
  refine ⟨h w₀ * N, fun J hJ hKJ ↦ ?_⟩
  -- For a pair `p = (x, ρ)`, `S p` consists of the walks from `v` that are stopping words at scale
  -- `ρ` and whose image of the attractor meets `ball x ρ`.
  let S (p : E × ℝ) : Finset (List ι) :=
    (G.finite_stoppingWords p.2.toNNReal).toFinset.filter fun σ ↦
      ∃ w, G.IsWalk v w σ ∧ ∃ k ∈ K w, G.wordMap σ k ∈ ball p.1 p.2
  have hS {p : E × ℝ} {σ : List ι} : σ ∈ S p ↔ σ ∈ G.stoppingWords p.2.toNNReal ∧
      ∃ w, G.IsWalk v w σ ∧ ∃ k ∈ K w, G.wordMap σ k ∈ ball p.1 p.2 := by
    simp only [S, Finset.mem_filter, Finite.mem_toFinset]
  have hcard (p : E × ℝ) (hp : p ∈ J) : (S p).card ≤ N := by
    refine hN _ (Real.toNNReal_pos.2 (hJ p hp).1) p.1 (S p) fun σ hσ ↦ ?_
    obtain ⟨hσρ, w, hw, k, hk, hkp⟩ := hS.1 hσ
    exact ⟨hσρ, w, hw, k, hk, (mem_ball.1 hkp).le.trans (Real.le_coe_toNNReal _)⟩
  -- Every sufficiently long walk from `v` begins with a list in one of the sets `S p`.
  obtain ⟨n, hn⟩ : ∃ n, ∀ p ∈ J, G.maxRatio ^ n ≤ p.2.toNNReal :=
    ((Finset.eventually_all J).2 fun p hp ↦
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one G.maxRatio_lt_one).eventually_le_const
        (Real.toNNReal_pos.2 (hJ p hp).1)).exists
  have hprefix (w : V) (σ : List ι) (hσ : G.IsWalk v w σ) (hσn : σ.length = n) :
      ∃ τ ∈ J.biUnion S, τ <+: σ := by
    obtain ⟨y, hy⟩ := hK.nonempty w
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hKJ (hK.mapsTo_wordMap hσ hy))
    obtain ⟨τ, hτ, σ', rfl⟩ := IFS.exists_mem_stoppingWords_prefix
      (Real.toNNReal_lt_one.2 (hJ p hp).2)
      ((G.wordRatio_le_maxRatio_pow σ).trans (hσn ▸ hn p hp))
    obtain ⟨w', hw', hσ'⟩ := MultiDigraph.isWalk_append.1 hσ
    rw [IFS.wordMap_append] at hyp
    exact ⟨τ, Finset.mem_biUnion.2 ⟨p, hp, hS.2 ⟨hτ, w', hw', _, hK.mapsTo_wordMap hσ' hy, hyp⟩⟩,
      List.prefix_append _ _⟩
  calc h v ≤ h w₀ * ∑ τ ∈ J.biUnion S, G.wordRatio τ ^ s :=
        le_mul_sum_wordRatio_rpow hw₀ hs hprefix
    _ ≤ h w₀ * ∑ p ∈ J, ∑ τ ∈ S p, G.wordRatio τ ^ s := by
        gcongr
        exact Finset.sum_biUnion_le fun _ _ ↦ zero_le
    _ ≤ h w₀ * ∑ p ∈ J, N * p.2.toNNReal ^ s := by
        gcongr with p hp
        refine (Finset.sum_le_card_nsmul _ _ (p.2.toNNReal ^ s) fun τ hτ ↦
          NNReal.rpow_le_rpow (IFS.mem_stoppingWords.1 (hS.1 hτ).1).1 hs₀).trans ?_
        rw [nsmul_eq_mul]
        gcongr
        exact hcard p hp
    _ = h w₀ * N * ∑ p ∈ J, p.2.toNNReal ^ s := by rw [← Finset.mul_sum, mul_assoc]

/-- **The theorem of Mauldin and Williams: positive measure.** Let `G` be a graph-directed system of
similarities with finitely many edges on a finite-dimensional real normed space, satisfying the open
set condition, and `K` an attractor of `G`. Let the weights `h` on the vertices satisfy
`h v ≤ ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e)` for every vertex `v`. Then the
`s`-dimensional Hausdorff measure of `K v` is positive for every vertex `v` with `h v ≠ 0` (Mauldin
and Williams 1988, Theorem 3 and Lemma V, for a strongly connected graph). -/
theorem IsAttractor.hausdorffMeasure_pos_of_openSetCondition (hK : G.IsAttractor K)
    (hG : G.IsSimilarity) (hO : G.OpenSetCondition)
    (hs : ∀ v, h v ≤ ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e)) {v : V} (hv : h v ≠ 0) :
    0 < μH[s] (K v) := by
  rcases le_total s 0 with hs₀ | hs₀
  · -- In nonpositive dimensions the measure is at least counting measure.
    exact one_pos.trans_le ((Measure.one_le_hausdorffMeasure_zero_of_nonempty (hK.nonempty v)).trans
      (Measure.hausdorffMeasure_mono hs₀ _))
  obtain ⟨C, hC⟩ := hK.exists_forall_le_mul_sum_rpow hG hO hs₀ hs v
  -- Otherwise finitely many balls of radii at most `1/2` cover `K v` with too small a sum.
  by_contra! hzero
  obtain ⟨J, hJ, hKJ, hsum⟩ := exists_finset_ball_cover_sum_rpow_lt_of_isCompact (hK.isCompact v)
    (hzero.trans_lt (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hv) (ENNReal.coe_ne_top (r := C))))
    one_half_pos
  refine hsum.not_ge (ENNReal.div_le_of_le_mul' ?_)
  simp_rw [ENNReal.ofReal, ← ENNReal.coe_rpow_of_nonneg _ hs₀]
  exact_mod_cast hC J (fun p hp ↦ ⟨(hJ p hp).1, (hJ p hp).2.trans_lt one_half_lt_one⟩) hKJ

end Borel

/-- **The theorem of Mauldin and Williams: Hausdorff dimension.** Let `G` be a graph-directed system
of similarities with finitely many edges on a finite-dimensional real normed space, satisfying the
open set condition, and `K` an attractor of `G`. If positive weights `h` on the vertices satisfy
`∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) = h v` for every vertex `v`, then every set `K v`
has Hausdorff dimension `s` (Mauldin and Williams 1988, Theorem 3, for the union of the sets `K v`
and a strongly connected graph). -/
theorem IsAttractor.dimH_eq_of_openSetCondition [DecidableEq V] [Fintype ι] {s : ℝ} {h : V → ℝ≥0}
    (hK : G.IsAttractor K) (hG : G.IsSimilarity) (hO : G.OpenSetCondition) (hpos : ∀ v, 0 < h v)
    (hs : ∀ v, ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) = h v) (v : V) :
    dimH (K v) = ENNReal.ofReal s := by
  borelize E
  have : Nonempty V := ⟨v⟩
  refine (hK.dimH_le hpos (fun v ↦ (hs v).le) v).antisymm (le_dimH_of_hausdorffMeasure_ne_zero ?_)
  rw [Real.coe_toNNReal _
    (nonneg_of_sum_ratio_rpow_mul_le hK.surjective_src hpos fun v ↦ (hs v).le)]
  exact (hK.hausdorffMeasure_pos_of_openSetCondition hG hO (fun v ↦ (hs v).ge) (hpos v).ne').ne'

end TauCeti.GraphIFS
