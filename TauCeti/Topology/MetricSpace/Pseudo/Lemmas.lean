/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Balls, annuli, and convergence in pseudo-metric spaces

Open balls in locally compact pseudometric spaces are locally compact. Every neighbourhood of a
point contains a closed ball about it of arbitrarily small positive radius
(`TauCeti.exists_pos_lt_closedBall_subset`); for a map continuous at a point, some such ball is
mapped into a given neighbourhood of the image and meets the preimage of a given finite set only
in points with the same image (`TauCeti.exists_pos_image_closedBall_subset`). The open balls about
a point shrink to it as the radius tends to zero (`TauCeti.tendsto_ball_smallSets`), and every
punctured neighbourhood contains the spheres about it of all small enough positive radii
(`TauCeti.eventually_sphere_subset`).

Every positive-radius ball about a point in the closure of the interior of a set contains
a positive-radius ball lying in that set (`TauCeti.exists_ball_subset_inter_ball`).

A point off a closed set has a ball whose points are uniformly far from the set
(`IsClosed.exists_pos_forall_mem_ball_le_dist`).

For finitely many points with prescribed neighbourhoods, a single radius works for all the
points. When the radius tends to zero along a filter, the parameter can be chosen from any set
that meets every member of the filter (`Filter.Tendsto.exists_mem_forall_closedBall_subset`).

The frontier of the closed annulus `closedBall y R \ ball y r` lies on its two boundary spheres
(`TauCeti.frontier_closedBall_sdiff_ball_subset`), and so does that of the open annulus
`ball y R ∩ (closedBall y r)ᶜ` (`TauCeti.frontier_ball_inter_compl_closedBall_subset`). A point
outside a closed ball containing the support of a function lies outside its closed support
(`TauCeti.notMem_tsupport_of_support_subset_closedBall`).

The part of a closed ball `B(ξ, r)` outside a union of closed balls `B(η, R)` depends only on
the centres within `r + R` of `ξ` (`Metric.closedBall_sdiff_biUnion_closedBall_sep`).

Of pairwise disjoint balls, a point of one of them lying in the union of their shrunk concentric
balls lies in its own shrunk ball (`Metric.mem_ball_mul_of_mem_iUnion`).

If `dist (x i) u ^ n ≤ g i` eventually along a filter `l` with `g → 0`, then `x → u` along `l`
(`TauCeti.tendsto_of_dist_pow_le_of_tendsto_zero`).
-/

public section

namespace TauCeti

open Filter Metric Set Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- Open balls in a locally compact pseudometric space are locally compact. -/
instance instLocallyCompactSpaceBall [LocallyCompactSpace X] (c : X) (r : ℝ) :
    LocallyCompactSpace (Metric.ball c r) := Metric.isOpen_ball.locallyCompactSpace

/-- Near a point in the closure of the interior of `s`, every ball of positive radius
contains a ball of positive radius lying in `s`. -/
theorem exists_ball_subset_inter_ball {s : Set X} {x : X} (hx : x ∈ closure (interior s))
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ b : X, ∃ r > 0, ball b r ⊆ s ∩ ball x ρ := by
  obtain ⟨b, hb, hbs⟩ := mem_closure_iff.1 hx _ isOpen_ball (mem_ball_self hρ)
  exact ⟨b, Metric.mem_nhds_iff.1
    (inter_mem (mem_interior_iff_mem_nhds.1 hbs) (isOpen_ball.mem_nhds hb))⟩

/-- Every neighbourhood of `x` contains a closed ball about `x` of positive radius less than any
given `ε > 0`. -/
theorem exists_pos_lt_closedBall_subset {U : Set X} {x : X} (hU : U ∈ 𝓝 x) {ε : ℝ}
    (hε : 0 < ε) : ∃ r, 0 < r ∧ r < ε ∧ closedBall x r ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  exact ⟨min δ (ε / 2), lt_min hδ (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε),
    (closedBall_subset_closedBall (min_le_left _ _)).trans hδU⟩

/-- A point `z` off a closed set `K` has a ball of some radius `ε > 0` all of whose points are at
distance at least `ε` from every point of `K`. -/
theorem _root_.IsClosed.exists_pos_forall_mem_ball_le_dist {K : Set X} (hK : IsClosed K) {z : X}
    (hz : z ∉ K) : ∃ ε > 0, ∀ x ∈ ball z ε, ∀ y ∈ K, ε ≤ dist x y := by
  obtain ⟨ε, hε, h⟩ := (disjoint_singleton_left.2 hz).exists_thickenings isCompact_singleton hK
  rw [thickening_singleton] at h
  exact ⟨ε, hε, fun x hx y hy ↦ not_lt.1 fun hxy ↦
    disjoint_left.1 h hx (mem_thickening_iff.2 ⟨y, hy, hxy⟩)⟩

/-- The open balls about `x` shrink to `x` as the radius tends to zero. This is the open-ball
counterpart of Mathlib's `tendsto_closedBall_smallSets`. -/
theorem tendsto_ball_smallSets (x : X) : Tendsto (ball x) (𝓝 0) (𝓝 x).smallSets :=
  (tendsto_closedBall_smallSets x).smallSets_mono (.of_forall fun _ ↦ ball_subset_closedBall)

/-- If the radius tends to zero along a filter and the parameter frequently lies in `s`, some
parameter in `s` gives closed balls that fit inside the prescribed neighbourhoods of all the
points in a finite family. -/
theorem _root_.Filter.Tendsto.exists_mem_forall_closedBall_subset {α ι : Type*} [Finite ι]
    {l : Filter α} {r : α → ℝ} (hr : Tendsto r l (𝓝 0)) {s : Set α} (hs : ∃ᶠ a in l, a ∈ s)
    {x : ι → X} {U : ι → Set X} (hU : ∀ i, U i ∈ 𝓝 (x i)) :
    ∃ a ∈ s, ∀ i, closedBall (x i) (r a) ⊆ U i := by
  have h : ∀ᶠ a in l, ∀ i, closedBall (x i) (r a) ⊆ U i :=
    eventually_all.mpr fun i ↦ hr.eventually (eventually_closedBall_subset (hU i))
  exact (hs.and_eventually h).exists

/-- If `g` is continuous at `x`, then for a neighbourhood `W` of `g x` and a finite set `Z`, some
closed ball about `x` of positive radius is mapped into `W`, and meets `g ⁻¹' Z` only in points
mapped to `g x`. -/
theorem exists_pos_image_closedBall_subset {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {g : X → Y} {x : X} (hg : ContinuousAt g x) {W : Set Y} (hW : W ∈ 𝓝 (g x)) {Z : Set Y}
    (hZ : Z.Finite) :
    ∃ b > 0, g '' closedBall x b ⊆ W ∧ ∀ y ∈ closedBall x b, g y ∈ Z → g y = g x := by
  have hN : W ∩ (Z \ {g x})ᶜ ∈ 𝓝 (g x) :=
    inter_mem hW ((hZ.sdiff (t := {g x})).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨b, hb, -, hsub⟩ := exists_pos_lt_closedBall_subset (hg hN) one_pos
  refine ⟨b, hb, ?_, fun y hy hyZ ↦ by_contra fun h ↦ (hsub hy).2 ⟨hyZ, h⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hsub hy).1

/-- Every punctured neighbourhood of `x` contains the sphere of radius `r` about `x` for every small
enough `r > 0`. -/
theorem eventually_sphere_subset {U : Set X} {x : X} (hU : U ∈ 𝓝[≠] x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), sphere x r ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr y hy
  refine hεU ⟨(mem_sphere.1 hy).trans_lt hr.2, fun h ↦ hr.1.ne' ?_⟩
  rw [← mem_sphere.1 hy, mem_singleton_iff.1 h, dist_self]

/-- The frontier of the closed annulus `closedBall y R \ ball y r` lies on its two boundary
spheres. -/
theorem frontier_closedBall_sdiff_ball_subset (y : X) (r R : ℝ) :
    frontier (closedBall y R \ ball y r) ⊆ sphere y R ∪ sphere y r := by
  rw [sdiff_eq]
  refine (frontier_inter_subset _ _).trans (union_subset_union ?_ ?_)
  · exact inter_subset_left.trans frontier_closedBall_subset_sphere
  · rw [frontier_compl]
    exact inter_subset_right.trans frontier_ball_subset_sphere

/-- The frontier of the open annulus `ball y R ∩ (closedBall y r)ᶜ` lies on its two bounding
spheres. -/
theorem frontier_ball_inter_compl_closedBall_subset (y : X) (r R : ℝ) :
    frontier (ball y R ∩ (closedBall y r)ᶜ) ⊆ sphere y R ∪ sphere y r :=
  (frontier_inter_subset _ _).trans (union_subset_union
    (inter_subset_left.trans frontier_ball_subset_sphere)
    (inter_subset_right.trans ((frontier_compl _).subset.trans frontier_closedBall_subset_sphere)))

/-- A point outside a closed ball containing the support of `f` lies outside its closed
support. -/
theorem notMem_tsupport_of_support_subset_closedBall {β : Type*} [Zero β] {f : X → β} {c w : X}
    {r : ℝ} (hsupp : Function.support f ⊆ closedBall c r) (hw : r < dist w c) :
    w ∉ tsupport f := fun h ↦
  (mem_closedBall.mp (closure_minimal hsupp isClosed_closedBall h)).not_gt hw

/-- Of pairwise disjoint balls `B(cᵢ, rᵢ)`, a point of `B(cᵢ, rᵢ)` lying in the union of the
smaller concentric balls `B(cⱼ, rⱼ tⱼ)`, `tⱼ ≤ 1`, lies in `B(cᵢ, rᵢ tᵢ)`. -/
theorem _root_.Metric.mem_ball_mul_of_mem_iUnion {ι : Type*} {c : ι → X} {r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j))) {t : ι → ℝ}
    (ht : ∀ i, t i ≤ 1) {w : X} (hw : w ∈ ⋃ j, ball (c j) (r j * t j)) {i : ι}
    (hwi : w ∈ ball (c i) (r i)) : w ∈ ball (c i) (r i * t i) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hw
  obtain rfl | hij := eq_or_ne j i
  · exact hj
  · exact absurd hwi (Set.disjoint_left.1 (hdisj hij)
      (ball_subset_ball (mul_le_of_le_one_right (hr j) (ht j)) hj))

/-- The part of the closed ball `B(ξ, r)` outside the union of the closed balls `B(η, R)`,
`η ∈ s`, depends only on the centres `η ∈ s` within `r + R` of `ξ`. -/
theorem _root_.Metric.closedBall_sdiff_biUnion_closedBall_sep (ξ : X) (r R : ℝ) (s : Set X) :
    closedBall ξ r \ ⋃ η ∈ s, closedBall η R =
      closedBall ξ r \ ⋃ η ∈ {η ∈ s | dist ξ η ≤ r + R}, closedBall η R := by
  ext y
  simp only [Set.mem_sdiff, mem_closedBall, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists,
    not_and, and_imp]
  refine and_congr_right fun hy ↦ ⟨fun h η hη _ ↦ h η hη, fun h η hη hyη ↦ h η hη ?_ hyη⟩
  linarith [dist_triangle_left ξ η y]

/-- If `dist (x i) u ^ n ≤ g i` eventually along `l` and `g` tends to `0`, then `x` tends to `u`
along `l`. -/
theorem tendsto_of_dist_pow_le_of_tendsto_zero {ι : Type*} {l : Filter ι} {x : ι → X} {u : X}
    {n : ℕ} {g : ι → ℝ} (hle : ∀ᶠ i in l, dist (x i) u ^ n ≤ g i) (hg : Tendsto g l (𝓝 0)) :
    Tendsto x l (𝓝 u) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hle, hg.eventually (gt_mem_nhds (pow_pos hε n))] with i hi hgi
  exact lt_of_pow_lt_pow_left₀ n hε.le (hi.trans_lt hgi)

end TauCeti
