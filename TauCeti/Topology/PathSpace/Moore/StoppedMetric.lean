/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import TauCeti.Topology.PathSpace.Moore

/-!
# The stopped-path metric and Polish structure on Moore paths

Every Moore path `p : TauCeti.MoorePath X` into a pseudometric space `X` has compact range (its
values are determined on `[0, p.length]`), and therefore yields a bounded continuous function
`p.toBCF : ℝ≥0 →ᵇ X`. The **stopped-path distance** is
`stoppedDist p q = dist p.length q.length + ⨆ a : ℝ≥0, dist (p a) (q a)`, which equals
`dist p.length q.length + dist p.toBCF q.toBCF`.

For any pseudometric space `X`, `stoppedDist` defines a pseudometric inducing the existing
compact-open and duration topology on `MoorePath X` (`exists_pseudoMetric_stoppedDist`), giving
the pointwise and compact-family convergence criteria `tendsto_nhds_iff_stoppedDist` and
`tendsto_iff_uniform_stoppedDist`. When `X` is a metric space, `stoppedDist` is a metric
(`exists_metric_stoppedDist`); when `X` is also complete, this metric is complete
(`exists_complete_metric_stoppedDist`). Consequently `MoorePath X` is completely metrizable
whenever `X` is, and Polish whenever `X` is Polish.

## Main definitions

* `TauCeti.MoorePath.toBCF`: a Moore path viewed as a bounded continuous function `ℝ≥0 →ᵇ X`.
* `TauCeti.MoorePath.stoppedDist`: the length difference plus the uniform distance between
  constant extensions of two Moore paths.

## Main results

* `TauCeti.MoorePath.stoppedDist_le`: upper bound on `stoppedDist` from length and pointwise
  bounds.
* `TauCeti.MoorePath.exists_pseudoMetric_stoppedDist`: `stoppedDist` is a pseudometric inducing
  the existing topology on `MoorePath X`.
* `TauCeti.MoorePath.exists_metric_stoppedDist`: for a metric space `X`, `stoppedDist` is a
  metric inducing the existing topology on `MoorePath X`.
* `TauCeti.MoorePath.exists_complete_metric_stoppedDist`: when `X` is complete, `stoppedDist`
  is a complete metric inducing the existing topology on `MoorePath X`.
* `TauCeti.MoorePath.tendsto_nhds_iff_stoppedDist`: pointwise convergence in `MoorePath X` is
  convergence of `stoppedDist` to `0`.
* `TauCeti.MoorePath.tendsto_iff_uniform_stoppedDist`: on a compact space `K`, convergence in
  `C(K, MoorePath X)` is uniform convergence in `stoppedDist`.
* `TauCeti.MoorePath.instIsCompletelyMetrizableSpace`: `MoorePath X` is completely metrizable
  when `X` is completely metrizable.
* `TauCeti.MoorePath.instPolishSpace`: `MoorePath X` is Polish when `X` is Polish.

## References

* J.-F. Le Gall, *Spatial branching processes, random snakes and partial differential equations*,
  Lectures in Mathematics ETH Zürich, Birkhäuser, 1999, Chapter IV, §4, pp. 55–57 (author's
  version).
-/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction NNReal

namespace TauCeti.MoorePath

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Both paths are stopped above `max p.length q.length`, so the pointwise distance is
unchanged by clamping the time parameter to that bound. -/
theorem dist_apply_min_max_length (p q : MoorePath X) (a : ℝ≥0) :
    dist (p (min a (max p.length q.length))) (q (min a (max p.length q.length))) =
      dist (p a) (q a) := by
  rcases le_total a (max p.length q.length) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, p.apply_of_length_le (le_trans (le_max_left _ _) h),
      q.apply_of_length_le (le_trans (le_max_right _ _) h),
      p.apply_of_length_le (le_max_left _ _), q.apply_of_length_le (le_max_right _ _)]

/-- A Moore path into a pseudometric space viewed as a bounded continuous function `ℝ≥0 →ᵇ X`,
since its range equals the compact image of `[0, length]`. -/
def toBCF (p : MoorePath X) : ℝ≥0 →ᵇ X :=
  ⟨p.toContinuousMap, by
    have hsub : Set.range p ⊆ p '' Set.Icc 0 p.length := by
      rintro _ ⟨a, rfl⟩
      exact ⟨min a p.length, ⟨zero_le, min_le_right _ _⟩, p.apply_min_length a⟩
    obtain ⟨C, hC⟩ :=
      Metric.isBounded_iff.1 ((isCompact_Icc.image p.continuous).isBounded.subset hsub)
    exact ⟨C, fun x y ↦ hC ⟨x, rfl⟩ ⟨y, rfl⟩⟩⟩

@[simp]
theorem toBCF_apply (p : MoorePath X) (a : ℝ≥0) : p.toBCF a = p a :=
  (rfl)

/-- The stopped-path distance between two Moore paths: the distance between their lengths plus
the uniform distance between their constant extensions. -/
def stoppedDist (p q : MoorePath X) : ℝ :=
  dist p.length q.length + ⨆ a : ℝ≥0, dist (p a) (q a)

theorem stoppedDist_def (p q : MoorePath X) :
    stoppedDist p q = dist p.length q.length + ⨆ a : ℝ≥0, dist (p a) (q a) :=
  (rfl)

/-- The stopped-path distance equals the length distance plus the `BoundedContinuousFunction`
distance. -/
theorem stoppedDist_eq_dist_add_dist_toBCF (p q : MoorePath X) :
    stoppedDist p q = dist p.length q.length + dist p.toBCF q.toBCF := by
  rw [stoppedDist_def, BoundedContinuousFunction.dist_eq_iSup]
  rfl

theorem stoppedDist_nonneg (p q : MoorePath X) : 0 ≤ stoppedDist p q := by
  rw [stoppedDist_eq_dist_add_dist_toBCF]
  exact add_nonneg dist_nonneg dist_nonneg

@[simp]
theorem stoppedDist_self (p : MoorePath X) : stoppedDist p p = 0 := by
  simp [stoppedDist_eq_dist_add_dist_toBCF]

theorem stoppedDist_comm (p q : MoorePath X) : stoppedDist p q = stoppedDist q p := by
  simp only [stoppedDist_eq_dist_add_dist_toBCF, dist_comm]

theorem stoppedDist_triangle (p q r : MoorePath X) :
    stoppedDist p r ≤ stoppedDist p q + stoppedDist q r := by
  simp only [stoppedDist_eq_dist_add_dist_toBCF]
  linarith [dist_triangle p.length q.length r.length, dist_triangle p.toBCF q.toBCF r.toBCF]

theorem dist_length_le_stoppedDist (p q : MoorePath X) :
    dist p.length q.length ≤ stoppedDist p q := by
  rw [stoppedDist_eq_dist_add_dist_toBCF]
  exact le_add_of_nonneg_right dist_nonneg

theorem dist_toBCF_le_stoppedDist (p q : MoorePath X) :
    dist p.toBCF q.toBCF ≤ stoppedDist p q := by
  rw [stoppedDist_eq_dist_add_dist_toBCF]
  exact le_add_of_nonneg_left dist_nonneg

theorem dist_apply_le_stoppedDist (p q : MoorePath X) (a : ℝ≥0) :
    dist (p a) (q a) ≤ stoppedDist p q :=
  (BoundedContinuousFunction.dist_coe_le_dist a).trans (dist_toBCF_le_stoppedDist p q)

/-- Upper bound on `stoppedDist` from a length bound and a uniform pointwise bound. -/
theorem stoppedDist_le {p q : MoorePath X} {C D : ℝ} (hL : dist p.length q.length ≤ C)
    (hD : 0 ≤ D) (h : ∀ a : ℝ≥0, dist (p a) (q a) ≤ D) :
    stoppedDist p q ≤ C + D := by
  rw [stoppedDist_eq_dist_add_dist_toBCF]
  exact add_le_add hL ((BoundedContinuousFunction.dist_le hD).2 h)

/-- If lengths converge and paths converge uniformly, then `stoppedDist` tends to `0`. -/
theorem tendsto_stoppedDist_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {u : ι → MoorePath X} {q : MoorePath X}
    (hL : Tendsto (fun i ↦ (u i).length) l (𝓝 q.length))
    (hf : TendstoUniformly (fun i (a : ℝ≥0) ↦ u i a) q l) :
    Tendsto (fun i ↦ stoppedDist (u i) q) l (𝓝 0) := by
  have h1 : Tendsto (fun i ↦ dist (u i).length q.length) l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hL
  have h2 : Tendsto (fun i ↦ dist (u i).toBCF q.toBCF) l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2 hf)
  simpa only [stoppedDist_eq_dist_add_dist_toBCF, add_zero] using h1.add h2

private theorem stoppedDist_ball_mem_nhds (p : MoorePath X) {ε : ℝ} (hε : 0 < ε) :
    {q : MoorePath X | stoppedDist p q < ε} ∈ 𝓝 p := by
  let δ : ℝ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  let K : Set ℝ≥0 := Set.Icc 0 (p.length + 1)
  have hV₁ : {q : MoorePath X | dist q.length p.length < δ} ∈ 𝓝 p :=
    (isOpen_lt (continuous_length.dist continuous_const) continuous_const).mem_nhds
      (by simp [hδ])
  have hV₂ : {q : MoorePath X | ∀ a ∈ K, dist (p a) (q a) < ε / 3} ∈ 𝓝 p := by
    have hunif : TendstoUniformlyOn (fun (q : MoorePath X) a ↦ q a) p (𝓝 p) K :=
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
        (continuous_toContinuousMap.tendsto p)) K isCompact_Icc
    exact Metric.tendstoUniformlyOn_iff.1 hunif (ε / 3) (by linarith)
  refine Filter.mem_of_superset (Filter.inter_mem hV₁ hV₂) ?_
  intro q ⟨hq₁, hq₂⟩
  have hqlen : q.length ≤ p.length + 1 := by
    have h1 : (q.length : ℝ) - (p.length : ℝ) < 1 :=
      (le_abs_self _).trans_lt (by simpa [NNReal.dist_eq] using hq₁.trans_le (min_le_right _ _))
    exact_mod_cast (by linarith : (q.length : ℝ) ≤ (p.length : ℝ) + 1)
  have hle : stoppedDist p q ≤ (ε / 3) + (ε / 3) :=
    stoppedDist_le (by rw [dist_comm]; exact (hq₁.trans_le (min_le_left _ _)).le) (by linarith)
      fun a ↦ by
        rw [← dist_apply_min_max_length p q a]
        exact (hq₂ _ ⟨zero_le, (min_le_right _ _).trans (max_le (by simp) hqlen)⟩).le
  simp only [Set.mem_ofPred_eq]
  linarith

/-- The stopped-path distance defines a pseudometric inducing the existing topology on
`MoorePath X`. -/
theorem exists_pseudoMetric_stoppedDist :
    ∃ m : PseudoMetricSpace (MoorePath X),
      m.toUniformSpace.toTopologicalSpace = MoorePath.instTopologicalSpace ∧
      ∀ p q : MoorePath X, @dist _ m.toDist p q = stoppedDist p q := by
  let m0 : PseudoMetricSpace (MoorePath X) :=
    { dist := stoppedDist
      dist_self := stoppedDist_self
      dist_comm := stoppedDist_comm
      dist_triangle := stoppedDist_triangle }
  have hm : m0.toUniformSpace.toTopologicalSpace = MoorePath.instTopologicalSpace := by
    refine TopologicalSpace.ext_nhds fun p ↦ le_antisymm ?_ ?_
    · have hlen : Tendsto (fun q : MoorePath X ↦ q.length)
          (@nhds _ m0.toUniformSpace.toTopologicalSpace p) (𝓝 p.length) :=
        Metric.tendsto_nhds.2 fun ε hε ↦
          Filter.mem_of_superset (@Metric.ball_mem_nhds _ m0 p ε hε) fun q hq ↦
            (dist_length_le_stoppedDist q p).trans_lt hq
      have hmap : Tendsto (fun q : MoorePath X ↦ q.toContinuousMap)
          (@nhds _ m0.toUniformSpace.toTopologicalSpace p) (𝓝 p.toContinuousMap) :=
        ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun _ _ ↦
          Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
            Filter.mem_of_superset (@Metric.ball_mem_nhds _ m0 p ε hε) fun q hq a _ ↦
              (dist_apply_le_stoppedDist p q a).trans_lt (by
                rw [stoppedDist_comm]
                exact hq)
      exact isEmbedding_length_toContinuousMap.tendsto_nhds_iff.2 (hlen.prodMk_nhds hmap)
    · intro s hs
      obtain ⟨ε, hε, hsub⟩ := (@Metric.mem_nhds_iff _ m0 p s).1 hs
      exact Filter.mem_of_superset (stoppedDist_ball_mem_nhds p hε) fun q hq ↦
        hsub (show stoppedDist q p < ε by rwa [stoppedDist_comm])
  exact ⟨m0, hm, fun _ _ ↦ rfl⟩

/-- Pointwise convergence in `MoorePath X` is convergence of `stoppedDist` to `0`. -/
theorem tendsto_nhds_iff_stoppedDist {α : Type*} {l : Filter α}
    {u : α → MoorePath X} {q : MoorePath X} :
    Tendsto u l (𝓝 q) ↔ Tendsto (fun i ↦ stoppedDist (u i) q) l (𝓝 0) := by
  obtain ⟨m, hm, hd⟩ := exists_pseudoMetric_stoppedDist (X := X)
  let : PseudoMetricSpace (MoorePath X) :=
    @PseudoMetricSpace.replaceTopology _ MoorePath.instTopologicalSpace m hm.symm
  have he : ∀ p r : MoorePath X, dist p r = stoppedDist p r := hd
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [he]

/-- On a compact parameter space, convergence of continuous families of Moore paths is uniform
convergence in the stopped-path distance. -/
theorem tendsto_iff_uniform_stoppedDist {K α : Type*} [TopologicalSpace K] [CompactSpace K]
    {l : Filter α} {W : α → C(K, MoorePath X)} {w : C(K, MoorePath X)} :
    Tendsto W l (𝓝 w) ↔
      Tendsto (fun i ↦ ⨆ s : K, stoppedDist (W i s) (w s)) l (𝓝 0) := by
  obtain ⟨m, hm, hd⟩ := exists_pseudoMetric_stoppedDist (X := X)
  let : PseudoMetricSpace (MoorePath X) :=
    @PseudoMetricSpace.replaceTopology _ MoorePath.instTopologicalSpace m hm.symm
  have he : ∀ p q : MoorePath X, dist p q = stoppedDist p q := hd
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [ContinuousMap.dist_eq_iSup, he]

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

@[simp]
theorem stoppedDist_eq_zero {p q : MoorePath X} : stoppedDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hL : dist p.length q.length = 0 :=
      le_antisymm (h ▸ dist_length_le_stoppedDist p q) dist_nonneg
    have hsup : ∀ a : ℝ≥0, dist (p a) (q a) = 0 := fun a ↦
      le_antisymm (h ▸ dist_apply_le_stoppedDist p q a) dist_nonneg
    exact MoorePath.ext (dist_eq_zero.1 hL) fun a ↦ dist_eq_zero.1 (hsup a)
  · rintro rfl
    exact stoppedDist_self p

/-- The stopped-path distance induces the existing topology on `MoorePath X`. -/
theorem exists_metric_stoppedDist :
    ∃ m : MetricSpace (MoorePath X),
      m.toUniformSpace.toTopologicalSpace = MoorePath.instTopologicalSpace ∧
      ∀ p q : MoorePath X, @dist _ m.toDist p q = stoppedDist p q := by
  obtain ⟨pm, hm, hd⟩ := exists_pseudoMetric_stoppedDist (X := X)
  refine ⟨{ pm with eq_of_dist_eq_zero := fun h ↦ stoppedDist_eq_zero.1 (by rwa [← hd]) },
    hm, hd⟩

/-- When `X` is complete, `stoppedDist` is a complete metric inducing the existing topology on
`MoorePath X`. -/
theorem exists_complete_metric_stoppedDist [CompleteSpace X] :
    ∃ m : MetricSpace (MoorePath X),
      m.toUniformSpace.toTopologicalSpace = MoorePath.instTopologicalSpace ∧
      @CompleteSpace (MoorePath X) m.toUniformSpace ∧
      ∀ p q : MoorePath X, @dist _ m.toDist p q = stoppedDist p q := by
  obtain ⟨m, hm, hd⟩ := exists_metric_stoppedDist (X := X)
  refine ⟨m, hm, ?_, hd⟩
  let : MetricSpace (MoorePath X) := m
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hL_cauchy : CauchySeq (fun n ↦ (u n).length) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun k hk n hn ↦
      (dist_length_le_stoppedDist (u k) (u n)).trans_lt (by simpa [hd] using hN k hk n hn)⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hL_cauchy
  have hB_cauchy : CauchySeq (fun n ↦ (u n).toBCF) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun k hk n hn ↦
      (dist_toBCF_le_stoppedDist (u k) (u n)).trans_lt (by simpa [hd] using hN k hk n hn)⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hB_cauchy
  have hf_unif : TendstoUniformly (fun n (a : ℝ≥0) ↦ u n a) f atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hf
  have hpair : Tendsto (fun n ↦ ((u n).length, (u n).toContinuousMap)) atTop
      (𝓝 (L, f.toContinuousMap)) :=
    hL.prodMk_nhds (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun _ _ ↦
      hf_unif.tendstoUniformlyOn)
  obtain ⟨q, hq⟩ := isClosedEmbedding_length_toContinuousMap.isClosed_range.mem_of_tendsto hpair
    (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  obtain ⟨hqL, hqf⟩ := Prod.mk.inj hq
  refine ⟨q, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hL' : Tendsto (fun n ↦ (u n).length) atTop (𝓝 q.length) := by rwa [hqL]
  have hf' : TendstoUniformly (fun n (a : ℝ≥0) ↦ u n a) q atTop := by
    have : (q : ℝ≥0 → X) = f := funext fun a ↦
      congrArg (fun g : C(ℝ≥0, X) ↦ g a) hqf
    rwa [this]
  simpa only [hd] using tendsto_stoppedDist_of_tendstoUniformly hL' hf'

end Metric

section Polish

/-- The space of stopped Moore paths in a completely metrizable space is completely
metrizable. -/
instance instIsCompletelyMetrizableSpace {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace (MoorePath X) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨m, hm, hcomp, _⟩ := exists_complete_metric_stoppedDist (X := X)
  exact ⟨m, hm, hcomp⟩

/-- The space of stopped Moore paths in a Polish space is Polish. -/
instance instPolishSpace {X : Type*} [TopologicalSpace X] [PolishSpace X] :
    PolishSpace (MoorePath X) := by
  have : SecondCountableTopology (MoorePath X) :=
    isEmbedding_length_toContinuousMap.secondCountableTopology
  exact ⟨⟩

end Polish

end TauCeti.MoorePath
