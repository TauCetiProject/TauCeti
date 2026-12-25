/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import TauCeti.Topology.PathSpace.Moore

/-!
# The stopped-path metric and Polish structure on Moore paths

For a pseudometric space `X`, the **stopped-path distance** on `TauCeti.MoorePath X` is
`stoppedDist p q = dist p.length q.length + ⨆ a : ℝ≥0, dist (p a) (q a)`.
Because both paths are stopped at their lengths, the pointwise distance attains its supremum
on the compact interval `[0, max p.length q.length]` and is therefore bounded above.

For a metric space `X`, `stoppedDist` defines a metric inducing the existing compact-open
and duration topology on `MoorePath X` (`exists_metric_stoppedDist`). When `X` is complete,
this metric is complete (`exists_complete_metric_stoppedDist`). The embedding of `MoorePath X`
into `ℝ≥0 × C(ℝ≥0, X)` is a closed embedding whenever `X` is Hausdorff
(`isClosedEmbedding_length_toContinuousMap`), and `MoorePath X` is Polish whenever `X` is
Polish (`instPolishSpace`). Finally, on any compact parameter space `K`, convergence in
`C(K, MoorePath X)` is uniform convergence in `stoppedDist` (`tendsto_iff_uniform_stoppedDist`).

## Main definitions

* `TauCeti.MoorePath.stoppedDist`: the length difference plus the uniform distance between
  constant extensions of two Moore paths.

## Main results

* `TauCeti.MoorePath.isClosedEmbedding_length_toContinuousMap`: the embedding of `MoorePath X`
  into `ℝ≥0 × C(ℝ≥0, X)` is a closed embedding when `X` is Hausdorff.
* `TauCeti.MoorePath.exists_metric_stoppedDist`: `stoppedDist` is a metric inducing the
  existing topology on `MoorePath X`.
* `TauCeti.MoorePath.exists_complete_metric_stoppedDist`: when `X` is complete, `stoppedDist`
  is a complete metric inducing the existing topology on `MoorePath X`.
* `TauCeti.MoorePath.instIsCompletelyMetrizableSpace`: `MoorePath X` is completely metrizable
  when `X` is completely metrizable.
* `TauCeti.MoorePath.instPolishSpace`: `MoorePath X` is Polish when `X` is Polish.
* `TauCeti.MoorePath.tendsto_iff_uniform_stoppedDist`: on a compact space `K`, convergence in
  `C(K, MoorePath X)` is uniform convergence in `stoppedDist`.

## References

* J.-F. Le Gall, *Random geometry on the sphere*, §IV.4, pp. 55–57 (stopped-path space).
-/

public noncomputable section

open Filter Topology
open scoped NNReal

namespace TauCeti.MoorePath

section T2

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The embedding of Moore paths into `ℝ≥0 × C(ℝ≥0, X)` is a closed embedding when the target
is Hausdorff: the stopping condition `f (min t L) = f t` cuts out a closed subset. -/
theorem isClosedEmbedding_length_toContinuousMap :
    Topology.IsClosedEmbedding fun γ : MoorePath X ↦ (γ.length, γ.toContinuousMap) := by
  refine ⟨isEmbedding_length_toContinuousMap, ?_⟩
  have hrange :
      Set.range (fun γ : MoorePath X ↦ (γ.length, γ.toContinuousMap)) =
        ⋂ t : ℝ≥0, {p : ℝ≥0 × C(ℝ≥0, X) | p.2 (min t p.1) = p.2 t} := by
    ext ⟨L, f⟩
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨γ, rfl, rfl⟩ t
      exact γ.apply_min_length t
    · intro h
      refine ⟨⟨f, L, fun t ht ↦ ?_⟩, rfl, rfl⟩
      have ht' := h t
      rwa [min_eq_right ht, eq_comm] at ht'
  rw [hrange]
  refine isClosed_iInter fun t ↦ isClosed_eq ?_ ?_
  · exact Continuous.eval continuous_snd (continuous_const.min continuous_fst)
  · exact (continuous_eval_const t).comp continuous_snd

end T2

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The stopped-path distance between two Moore paths: the distance between their lengths plus
the uniform distance between their constant extensions. -/
def stoppedDist (p q : MoorePath X) : ℝ :=
  dist p.length q.length + ⨆ a : ℝ≥0, dist (p a) (q a)

theorem stoppedDist_def (p q : MoorePath X) :
    stoppedDist p q = dist p.length q.length + ⨆ a : ℝ≥0, dist (p a) (q a) :=
  (rfl)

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

/-- The pointwise distances between two Moore paths are bounded above. -/
theorem bddAbove_range_dist_apply (p q : MoorePath X) :
    BddAbove (Set.range fun a : ℝ≥0 ↦ dist (p a) (q a)) := by
  let K : Set ℝ≥0 := Set.Icc 0 (max p.length q.length)
  have hK : IsCompact K := isCompact_Icc
  have hcont : Continuous (fun a : ℝ≥0 ↦ dist (p a) (q a)) :=
    p.continuous.dist q.continuous
  obtain ⟨C, hC⟩ := (hK.image hcont).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [← dist_apply_min_max_length p q a]
  exact hC ⟨min a (max p.length q.length), ⟨zero_le, min_le_right _ _⟩, rfl⟩

theorem dist_apply_le_iSup (p q : MoorePath X) (a : ℝ≥0) :
    dist (p a) (q a) ≤ ⨆ b : ℝ≥0, dist (p b) (q b) :=
  le_ciSup (bddAbove_range_dist_apply p q) a

theorem iSup_dist_apply_nonneg (p q : MoorePath X) :
    0 ≤ ⨆ a : ℝ≥0, dist (p a) (q a) :=
  le_trans dist_nonneg (dist_apply_le_iSup p q 0)

theorem stoppedDist_nonneg (p q : MoorePath X) : 0 ≤ stoppedDist p q :=
  add_nonneg dist_nonneg (iSup_dist_apply_nonneg p q)

@[simp]
theorem stoppedDist_self (p : MoorePath X) : stoppedDist p p = 0 := by
  simp [stoppedDist_def]

theorem stoppedDist_comm (p q : MoorePath X) : stoppedDist p q = stoppedDist q p := by
  simp only [stoppedDist_def, dist_comm]

theorem stoppedDist_triangle (p q r : MoorePath X) :
    stoppedDist p r ≤ stoppedDist p q + stoppedDist q r := by
  simp only [stoppedDist_def]
  have hlen : dist p.length r.length ≤ dist p.length q.length + dist q.length r.length :=
    dist_triangle _ _ _
  have hsup : (⨆ a : ℝ≥0, dist (p a) (r a)) ≤
      (⨆ a : ℝ≥0, dist (p a) (q a)) + ⨆ a : ℝ≥0, dist (q a) (r a) :=
    ciSup_le fun a ↦ (dist_triangle (p a) (q a) (r a)).trans
      (add_le_add (dist_apply_le_iSup p q a) (dist_apply_le_iSup q r a))
  linarith

theorem dist_length_le_stoppedDist (p q : MoorePath X) :
    dist p.length q.length ≤ stoppedDist p q :=
  le_add_of_nonneg_right (iSup_dist_apply_nonneg p q)

theorem dist_apply_le_stoppedDist (p q : MoorePath X) (a : ℝ≥0) :
    dist (p a) (q a) ≤ stoppedDist p q :=
  (dist_apply_le_iSup p q a).trans (le_add_of_nonneg_left dist_nonneg)

/-- If lengths converge and paths converge uniformly, then `stoppedDist` tends to `0`. -/
theorem tendsto_stoppedDist_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {u : ι → MoorePath X} {q : MoorePath X}
    (hL : Tendsto (fun i ↦ (u i).length) l (𝓝 q.length))
    (hf : TendstoUniformly (fun i (a : ℝ≥0) ↦ u i a) q l) :
    Tendsto (fun i ↦ stoppedDist (u i) q) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlen : ∀ᶠ i in l, dist (u i).length q.length < ε / 2 :=
    Metric.tendsto_nhds.1 hL (ε / 2) (by linarith)
  have hsup : ∀ᶠ i in l, ∀ a : ℝ≥0, dist (q a) (u i a) < ε / 3 :=
    Metric.tendstoUniformly_iff.1 hf (ε / 3) (by linarith)
  filter_upwards [hlen, hsup] with i hiL hif
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (stoppedDist_nonneg _ _), stoppedDist_def]
  have hsup' : (⨆ a : ℝ≥0, dist (u i a) (q a)) ≤ ε / 3 :=
    ciSup_le fun a ↦ by
      rw [dist_comm]
      exact (hif a).le
  linarith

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

private theorem stoppedDist_ball_mem_nhds (p : MoorePath X) {ε : ℝ} (hε : 0 < ε) :
    {q : MoorePath X | stoppedDist p q < ε} ∈ 𝓝 p := by
  let δ : ℝ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  let K : Set ℝ≥0 := Set.Icc 0 (p.length + 1)
  have hV₁ : {q : MoorePath X | dist q.length p.length < δ} ∈ 𝓝 p :=
    (isOpen_lt (continuous_length.dist continuous_const) continuous_const).mem_nhds
      (by simp [hδ])
  have hV₂ : {q : MoorePath X | ∀ a ∈ K, dist (p a) (q a) < ε / 3} ∈ 𝓝 p := by
    have hcont : Continuous (fun q : MoorePath X ↦ q.toContinuousMap) :=
      continuous_snd.comp isEmbedding_length_toContinuousMap.continuous
    have ht : Tendsto (fun q : MoorePath X ↦ q.toContinuousMap) (𝓝 p) (𝓝 p.toContinuousMap) :=
      hcont.continuousAt
    have hunif : TendstoUniformlyOn (fun (q : MoorePath X) a ↦ q a) p (𝓝 p) K :=
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 ht) K isCompact_Icc
    exact Metric.tendstoUniformlyOn_iff.1 hunif (ε / 3) (by linarith)
  refine Filter.mem_of_superset (Filter.inter_mem hV₁ hV₂) ?_
  intro q ⟨hq₁, hq₂⟩
  have hqlen : q.length ≤ p.length + 1 := by
    have h1 : (q.length : ℝ) - (p.length : ℝ) < 1 :=
      (le_abs_self _).trans_lt (by simpa [NNReal.dist_eq] using hq₁.trans_le (min_le_right _ _))
    exact_mod_cast (by linarith : (q.length : ℝ) ≤ (p.length : ℝ) + 1)
  have hsup : (⨆ a : ℝ≥0, dist (p a) (q a)) ≤ ε / 3 :=
    ciSup_le fun a ↦ by
      rw [← dist_apply_min_max_length p q a]
      exact (hq₂ _ ⟨zero_le, (min_le_right _ _).trans (max_le (by simp) hqlen)⟩).le
  have hlen : dist p.length q.length < ε / 3 := by
    rw [dist_comm]
    exact hq₁.trans_le (min_le_left _ _)
  simp only [Set.mem_ofPred_eq, stoppedDist_def]
  linarith

private theorem isOpen_iff_stoppedDist (s : Set (MoorePath X)) :
    IsOpen s ↔ ∀ p ∈ s, ∃ ε > 0, ∀ q, stoppedDist p q < ε → q ∈ s := by
  constructor
  · intro hs p hp
    let l : Filter (MoorePath X) := ⨅ ε : {r : ℝ // 0 < r}, 𝓟 {q | stoppedDist p q < ε}
    have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
    have hdir : Directed (· ≥ ·) (fun ε : {r : ℝ // 0 < r} ↦ {q | stoppedDist p q < ε}) :=
      fun ε₁ ε₂ ↦ ⟨⟨min ε₁.val ε₂.val, lt_min ε₁.property ε₂.property⟩,
        fun _ hq ↦ show stoppedDist p _ < ε₁.val from lt_of_lt_of_le hq (min_le_left _ _),
        fun _ hq ↦ show stoppedDist p _ < ε₂.val from lt_of_lt_of_le hq (min_le_right _ _)⟩
    have hbasis : l.HasBasis (fun _ : {r : ℝ // 0 < r} ↦ True)
        (fun ε ↦ {q | stoppedDist p q < ε}) :=
      Filter.hasBasis_iInf_principal hdir
    have hball : ∀ {ε : ℝ}, 0 < ε → {q : MoorePath X | stoppedDist p q < ε} ∈ l := fun {ε} hε ↦
      hbasis.mem_of_mem (i := ⟨ε, hε⟩) trivial
    have hlen : Tendsto (fun q : MoorePath X ↦ q.length) l (𝓝 p.length) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hball hε] with q hq
      rw [dist_comm]
      exact (dist_length_le_stoppedDist p q).trans_lt hq
    have hmap : Tendsto (fun q : MoorePath X ↦ q.toContinuousMap) l (𝓝 p.toContinuousMap) := by
      rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
      intro K _
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hball hε] with q hq a _
      exact (dist_apply_le_stoppedDist p q a).trans_lt hq
    have ht : Tendsto (id : MoorePath X → MoorePath X) l (𝓝 p) :=
      isEmbedding_length_toContinuousMap.tendsto_nhds_iff.2 (hlen.prodMk_nhds hmap)
    obtain ⟨⟨ε, hε⟩, _, hsub⟩ := hbasis.mem_iff.1 (ht (hs.mem_nhds hp))
    exact ⟨ε, hε, fun q hq ↦ hsub hq⟩
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨ε, hε, hball⟩ := h p hp
    exact Filter.mem_of_superset (stoppedDist_ball_mem_nhds p hε) hball

/-- The stopped-path distance induces the existing topology on `MoorePath X`. -/
theorem exists_metric_stoppedDist :
    ∃ m : MetricSpace (MoorePath X),
      m.toUniformSpace.toTopologicalSpace = MoorePath.instTopologicalSpace ∧
      ∀ p q : MoorePath X, @dist _ m.toDist p q = stoppedDist p q := by
  let m : MetricSpace (MoorePath X) :=
    MetricSpace.ofDistTopology stoppedDist stoppedDist_self stoppedDist_comm
      stoppedDist_triangle isOpen_iff_stoppedDist (fun _ _ h ↦ stoppedDist_eq_zero.1 h)
  exact ⟨m, rfl, fun _ _ ↦ rfl⟩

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
    exact ⟨N, fun m hm n hn ↦
      (dist_length_le_stoppedDist (u m) (u n)).trans_lt (by simpa [hd] using hN m hm n hn)⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hL_cauchy
  have hpt : ∀ a : ℝ≥0, ∃ x : X, Tendsto (fun n ↦ u n a) atTop (𝓝 x) := fun a ↦
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      exact ⟨N, fun m hm n hn ↦
        (dist_apply_le_stoppedDist (u m) (u n) a).trans_lt (by simpa [hd] using hN m hm n hn)⟩
  choose f hf using hpt
  have hf_unif' : TendstoUniformly (fun n (a : ℝ≥0) ↦ u n a) f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by linarith)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn a ↦ ?_⟩
    have hle : dist (f a) (u n a) ≤ ε / 2 :=
      le_of_tendsto ((hf a).dist tendsto_const_nhds) <|
        Filter.eventually_atTop.2 ⟨N, fun m hm ↦
          ((dist_apply_le_stoppedDist (u m) (u n) a).trans_lt
            (by simpa [hd] using hN m hm n hn)).le⟩
    linarith
  have hf_cont : Continuous f :=
    hf_unif'.continuous (Eventually.of_forall fun n ↦ (u n).continuous).frequently
  have hf_stop : ∀ a : ℝ≥0, L ≤ a → f a = f L := fun a ha ↦ by
    have hmin_tendsto : Tendsto (fun n ↦ min a (u n).length) atTop (𝓝 L) := by
      simpa [min_eq_right ha] using (tendsto_const_nhds (x := a)).min hL
    have h1 : Tendsto (fun n ↦ u n (min a (u n).length)) atTop (𝓝 (f L)) :=
      hf_unif'.tendsto_comp hf_cont.continuousAt hmin_tendsto
    have h2 : Tendsto (fun n ↦ u n a) atTop (𝓝 (f a)) := hf_unif'.tendsto_at a
    have heq : (fun n ↦ u n (min a (u n).length)) = (fun n ↦ u n a) :=
      funext fun n ↦ (u n).apply_min_length a
    exact tendsto_nhds_unique (heq ▸ h2) h1
  let q : MoorePath X := ⟨⟨f, hf_cont⟩, L, hf_stop⟩
  refine ⟨q, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [hd] using tendsto_stoppedDist_of_tendstoUniformly hL hf_unif'

/-- On a compact parameter space, convergence of continuous families of Moore paths is uniform
convergence in the stopped-path distance. -/
theorem tendsto_iff_uniform_stoppedDist {K α : Type*} [TopologicalSpace K] [CompactSpace K]
    {l : Filter α} {W : α → C(K, MoorePath X)} {w : C(K, MoorePath X)} :
    Tendsto W l (𝓝 w) ↔
      Tendsto (fun i ↦ ⨆ s : K, stoppedDist (W i s) (w s)) l (𝓝 0) := by
  obtain ⟨m, hm, hd⟩ := exists_metric_stoppedDist (X := X)
  let : MetricSpace (MoorePath X) :=
    @MetricSpace.replaceTopology _ MoorePath.instTopologicalSpace m hm.symm
  have he : ∀ p q : MoorePath X, dist p q = stoppedDist p q := hd
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [ContinuousMap.dist_eq_iSup, he]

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
