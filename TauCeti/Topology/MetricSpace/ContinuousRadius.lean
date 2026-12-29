/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.Compact

import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Continuous radii for covers and diagonal neighbourhoods

A map inducing the topology from a pseudometric space admits a positive continuous radius.
For each source point `x`, the preimage of the ball around `f x` with twice the chosen
radius lies in one member of a prescribed open cover of the source. The radius can also
be bounded by a positive constant assigned to that member. No local finiteness of the
given cover or compactness of the source space is required.

This combines Mathlib's convex-valued partition-of-unity selection theorem
`exists_continuous_forall_mem_convex_of_local_const` with metric balls. In tubular
neighbourhood arguments, comparing the larger of two radii puts both base points
in a single local injectivity neighbourhood.

An open family of diagonal neighbourhoods on a compact pseudometric space also admits a
positive continuous radius over a normal paracompact parameter space, without compactness
of that parameter space. This uses Mathlib's generalized tube lemma, its compact-space
diagonal/uniformity comparison, and the same convex selection theorem. The radii control
individual steps of local transports, without averaging invertible operators.

Similarly, an open subset of `X × Y` containing the graph of a continuous map `F : X → Y` into a
pseudometric space contains `{(x, y) | dist y (F x) < δ x}` for a positive continuous function `δ`
on a normal paracompact space `X` (`IsOpen.exists_continuous_pos_forall_dist_lt`). This is the
variable radius of a relative approximation whose straight-line homotopy must stay in a prescribed
open set. For the zero map into `ℝ` it says that an open subset of `ℝ × X` containing `{0} × X`
contains a tube `{(t, x) | |t| < ε x}` of positive continuous width
(`IsOpen.exists_continuous_pos_forall_abs_lt`), the shape of a collar of variable width around a
noncompact hypersurface.

Along a continuous map `G` into a pseudometric space, an open set `U` has a continuous margin
`ε ≥ 0`, positive wherever `G z ∈ U`, such that every point within `ε z` of `G z` lies in `U`
(`IsOpen.exists_continuous_forall_dist_lt`, and `IsOpen.exists_continuousOn_forall_dist_lt` for
a map continuous on a set). It is the distance to the complement of `U`; for
the open set of invertible operators it is a margin of invertibility. Applied along
`x ↦ (F x, F x)` to the pairs of points of `W` whose images under a retraction `r` are close, it
gives a radius around a lift `F` of `f` through `r` that stays in `W` and keeps `r y` close to
`f x`, over any topological space (`IsOpen.exists_continuous_pos_forall_dist_lt_retraction`).

Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition,
Theorem 6.24, the variable-radius shrinking argument.
-/

public section

open Set Filter Topology

namespace Topology.IsInducing

variable {X Y ι : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- Choose positive continuous radii subordinate to an open cover of the source space.
At each point, one cover member contains every point whose image is within twice the
chosen radius, and its assigned positive bound exceeds that radius. -/
theorem exists_continuous_radius_subordinate (hf : IsInducing f)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ r : C(X, ℝ), (∀ x, 0 < r x) ∧ ∀ x, ∃ i, x ∈ U i ∧ r x < ε i ∧
      ∀ y, dist (f x) (f y) < 2 * r x → y ∈ U i := by
  let := hf.pseudoMetrizableSpace
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  -- At each point the admissible radii form an interval: shrinking preserves admissibility.
  let T : X → Set ℝ := fun x => {r | 0 < r ∧ ∃ i, x ∈ U i ∧ r < ε i ∧
    ∀ y, dist (f x) (f y) < 2 * r → y ∈ U i}
  have hT (x : X) : Convex ℝ (T x) := by
    refine OrdConnected.convex ⟨?_⟩
    rintro a ⟨ha, -⟩ b ⟨-, i, hxi, hb, hball⟩ c ⟨hac, hcb⟩
    exact ⟨ha.trans_le hac, i, hxi, hcb.trans_lt hb, fun y hy ↦ hball y (by linarith)⟩
  have hlocal (x : X) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ T y := by
    obtain ⟨i, hxi⟩ := hcov x
    obtain ⟨O, hO, hpre⟩ := hf.isOpen_iff.mp (hU i)
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hO (f x) (by rwa [← hpre] at hxi)
    have hsub : ∀ z, dist (f z) (f x) < d → z ∈ U i := fun z hz ↦ hpre ▸ hball hz
    have hc : 0 < min (d / 3) (ε i / 2) := lt_min (by positivity) (half_pos (hε i))
    have hcd := min_le_left (d / 3) (ε i / 2)
    refine ⟨min (d / 3) (ε i / 2), ?_⟩
    filter_upwards [(hf.continuous.tendsto x).eventually (Metric.ball_mem_nhds _ hc)]
      with y (hy : dist (f y) (f x) < _)
    refine ⟨hc, i, hsub y (by linarith), (min_le_right _ _).trans_lt (half_lt_self (hε i)),
      fun z hz ↦ hsub z ?_⟩
    linarith [dist_triangle (f z) (f y) (f x), dist_comm (f z) (f y)]
  obtain ⟨r, hr⟩ := exists_continuous_forall_mem_convex_of_local_const hT hlocal
  exact ⟨r, fun x => (hr x).1, fun x => (hr x).2⟩

end Topology.IsInducing

open Metric
open scoped Uniformity

namespace IsOpen

variable {X K : Type*} [TopologicalSpace X] [PseudoMetricSpace K] [CompactSpace K]
  {W : Set (X × K × K)}

/-- Near a parameter whose whole diagonal lies in an open set, one positive radius works
uniformly for all pairs of sufficiently close points of the compact pseudometric space. -/
theorem exists_pos_forall_dist_le (hW : IsOpen W) (x : X)
    (hdiag : ∀ s : K, (x, s, s) ∈ W) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ s t : K, dist s t ≤ ε → (y, s, t) ∈ W := by
  obtain ⟨U, V, hU, hV, hxU, hdiagV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_diagonal hW (by
      rintro ⟨y, s, t⟩ ⟨rfl, hst⟩
      have : s = t := hst
      subst t
      exact hdiag s)
  have hVuniform : V ∈ 𝓤 K := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    exact hV.mem_nhdsSet.mpr hdiagV
  obtain ⟨ε, hε, hεV⟩ := uniformity_basis_dist_le.mem_iff.mp hVuniform
  exact ⟨ε, hε, Filter.mem_of_superset (hU.mem_nhds (hxU (mem_singleton x)))
    fun y hy s t hst ↦ hUV ⟨hy, hεV hst⟩⟩

/-- An open family of diagonal neighbourhoods on a compact pseudometric space admits a continuous
positive radius, bounded by one. No compactness assumption on the parameter space is needed. -/
theorem exists_continuous_pos_forall_dist_le [NormalSpace X] [ParacompactSpace X]
    (hW : IsOpen W) (hdiag : ∀ (x : X) (s : K), (x, s, s) ∈ W) :
    ∃ δ : C(X, ℝ), (∀ x, δ x ∈ Ioo 0 1) ∧
      ∀ (x : X) (s t : K), dist s t ≤ δ x → (x, s, t) ∈ W := by
  let R (x : X) : Set ℝ := {r | r ∈ Ioo 0 1 ∧ ∀ s t : K, dist s t ≤ r → (x, s, t) ∈ W}
  have hconv (x : X) : Convex ℝ (R x) := OrdConnected.convex
    ⟨fun _ ha _ hb _ hc ↦ ⟨⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩,
      fun s t hst ↦ hb.2 s t (hst.trans hc.2)⟩⟩
  have hlocal (x : X) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ R y := by
    obtain ⟨ε, hε, hnear⟩ := hW.exists_pos_forall_dist_le x (hdiag x)
    have := min_le_left ε 1
    have := min_le_right ε 1
    exact ⟨min ε 1 / 2, hnear.mono fun y hy ↦ ⟨⟨by positivity, by linarith⟩,
      fun s t hst ↦ hy s t (by linarith [lt_min hε one_pos])⟩⟩
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hlocal
  exact ⟨δ, fun x ↦ (hδ x).1, fun x ↦ (hδ x).2⟩

/-- **A neighbourhood of positive continuous width around a graph.** Over a normal paracompact
space `X`, an open subset of `X × Y` containing the graph of a continuous map `F` into a
pseudometric space `Y` contains `{(x, y) | dist y (F x) < δ x}` for some positive continuous
function `δ`. No compactness of `X` is needed. -/
theorem exists_continuous_pos_forall_dist_lt [NormalSpace X] [ParacompactSpace X]
    {Y : Type*} [PseudoMetricSpace Y] {U : Set (X × Y)} (hU : IsOpen U) {F : X → Y}
    (hF : Continuous F) (hFU : ∀ x, (x, F x) ∈ U) :
    ∃ δ : C(X, ℝ), (∀ x, 0 < δ x) ∧ ∀ (x : X) (y : Y), dist y (F x) < δ x → (x, y) ∈ U := by
  let R (x : X) : Set ℝ := {r | 0 < r ∧ ∀ y : Y, dist y (F x) < r → (x, y) ∈ U}
  have hconv (x : X) : Convex ℝ (R x) := OrdConnected.convex
    ⟨fun _ ha _ hb _ hc ↦ ⟨ha.1.trans_le hc.1, fun y hy ↦ hb.2 y (hy.trans_le hc.2)⟩⟩
  have hlocal (x : X) : ∃ c : ℝ, ∀ᶠ x' in 𝓝 x, c ∈ R x' := by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds (hFU x))
    obtain ⟨c, hc, hcv⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨c / 2, ?_⟩
    filter_upwards [hu, (hF.tendsto x).eventually (Metric.ball_mem_nhds (F x) (half_pos hc))]
      with x' hx' (hFx' : dist (F x') (F x) < c / 2)
    refine ⟨half_pos hc, fun y hy ↦ huv ⟨hx', hcv ?_⟩⟩
    rw [Metric.mem_ball]
    linarith [dist_triangle y (F x') (F x)]
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hlocal
  exact ⟨δ, fun x ↦ (hδ x).1, fun x ↦ (hδ x).2⟩

/-- **A tube of positive continuous width.** Over a normal paracompact space `X`, an open subset
of `ℝ × X` containing `{0} × X` contains the tube `{(t, x) | |t| < ε x}` of some positive
continuous function `ε`. No compactness of `X` is needed. -/
theorem exists_continuous_pos_forall_abs_lt [NormalSpace X] [ParacompactSpace X]
    {U : Set (ℝ × X)} (hU : IsOpen U) (h0 : ∀ x, (0, x) ∈ U) :
    ∃ ε : C(X, ℝ), (∀ x, 0 < ε x) ∧ ∀ (x : X) (t : ℝ), |t| < ε x → (t, x) ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := (hU.preimage continuous_swap).exists_continuous_pos_forall_dist_lt
    continuous_const h0
  exact ⟨ε, hε, fun x t ht ↦ hεU x t (by rwa [Real.dist_eq, sub_zero])⟩

/-- **A continuous margin inside an open set.** Along a map `G` into a pseudometric space that is
continuous on `s`, an open set `U` has a margin `ε ≥ 0`, continuous on `s` and positive wherever
`G z ∈ U`, such that every point within `ε z` of `G z` lies in `U`. -/
theorem exists_continuousOn_forall_dist_lt {M : Type*} [PseudoMetricSpace M] {U : Set M}
    (hU : IsOpen U) {G : X → M} {s : Set X} (hG : ContinuousOn G s) :
    ∃ ε : X → ℝ, ContinuousOn ε s ∧ (∀ x, 0 ≤ ε x) ∧ (∀ x, G x ∈ U → 0 < ε x) ∧
      ∀ x y, dist y (G x) < ε x → y ∈ U := by
  classical
  -- The distance to the closed complement of `U`, or `1` if `U` is the whole space.
  refine ⟨fun x ↦ if Uᶜ.Nonempty then infDist (G x) Uᶜ else 1, ?_, fun x ↦ ?_, fun x hx ↦ ?_,
    fun x y hy ↦ ?_⟩
  · split_ifs
    · exact (continuous_infDist_pt _).comp_continuousOn hG
    · exact continuousOn_const
  · split_ifs
    · exact infDist_nonneg
    · exact zero_le_one
  · split_ifs with hne
    · exact hU.infDist_compl_pos hne hx
    · exact one_pos
  · split_ifs at hy with hne
    · exact ball_infDist_compl_subset (mem_ball.2 hy)
    · by_contra hyU
      exact hne ⟨y, hyU⟩

/-- **A continuous margin inside an open set.** Along a continuous map `G` into a pseudometric
space, an open set `U` has a continuous margin `ε ≥ 0`, positive wherever `G z ∈ U`, such that
every point within `ε z` of `G z` lies in `U`. -/
theorem exists_continuous_forall_dist_lt {M : Type*} [PseudoMetricSpace M] {U : Set M}
    (hU : IsOpen U) {G : X → M} (hG : Continuous G) :
    ∃ ε : X → ℝ, Continuous ε ∧ (∀ x, 0 ≤ ε x) ∧ (∀ x, G x ∈ U → 0 < ε x) ∧
      ∀ x y, dist y (G x) < ε x → y ∈ U := by
  obtain ⟨ε, hε, h⟩ := hU.exists_continuousOn_forall_dist_lt hG.continuousOn
  exact ⟨ε, continuousOn_univ.mp hε, h⟩

/-- **A radius of positive continuous width around a retracted map.** Let `r : Y → M` be continuous
on an open subset `W` of a pseudometric space, and let `F : X → Y` be a continuous map into `W`,
with `r (F x) = f x`. For a neighbourhood `D` of the diagonal of `M`, there is a positive
continuous `δ` such that every `y` within `δ x` of `F x` lies in `W`, with `(r y, f x) ∈ D`. -/
theorem exists_continuous_pos_forall_dist_lt_retraction {Y M : Type*} [PseudoMetricSpace Y]
    [TopologicalSpace M] {W : Set Y} (hW : IsOpen W) {r : Y → M} (hr : ContinuousOn r W)
    {F : X → Y} (hF : Continuous F) {f : X → M} (hFW : ∀ x, F x ∈ W) (hrF : ∀ x, r (F x) = f x)
    {D : Set (M × M)} (hD : D ∈ 𝓝ˢ (diagonal M)) :
    ∃ δ : C(X, ℝ), (∀ x, 0 < δ x) ∧ ∀ (x : X) (y : Y), dist y (F x) < δ x →
      y ∈ W ∧ (r y, f x) ∈ D := by
  -- The pairs `(y, z)` of points of `W` with `(r y, r z)` in the interior of `D` form an open set
  -- containing the diagonal pairs `(F x, F x)`; take a continuous margin along them.
  let Ω : Set (Y × Y) := (W ×ˢ W) ∩ (fun p ↦ (r p.1, r p.2)) ⁻¹' interior D
  have hΩ : IsOpen Ω := ContinuousOn.isOpen_inter_preimage
    ((hr.comp continuousOn_fst fun _ hp ↦ (mem_prod.1 hp).1).prodMk
      (hr.comp continuousOn_snd fun _ hp ↦ (mem_prod.1 hp).2)) (hW.prod hW) isOpen_interior
  have hFΩ (x : X) : (F x, F x) ∈ Ω :=
    ⟨⟨hFW x, hFW x⟩, subset_interior_iff_mem_nhdsSet.2 hD (by simp)⟩
  obtain ⟨ε, hε, -, hεpos, hεΩ⟩ := hΩ.exists_continuous_forall_dist_lt (hF.prodMk hF)
  refine ⟨⟨ε, hε⟩, fun x ↦ hεpos x (hFΩ x), fun x y hy ↦ ?_⟩
  have h := hεΩ x (y, F x) (by simpa [Prod.dist_eq] using hy)
  exact ⟨h.1.1, by simpa [hrF] using interior_subset h.2⟩

end IsOpen
