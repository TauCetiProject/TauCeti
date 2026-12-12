/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Order.Compact

/-!
# Balls, annuli, and convergence in pseudo-metric spaces

Open balls in locally compact pseudometric spaces are locally compact. Every neighbourhood of a
point contains a closed ball about it of arbitrarily small positive radius
(`TauCeti.exists_pos_lt_closedBall_subset`); for a map continuous at a point, some such ball is
mapped into a given neighbourhood of the image and meets the preimage of a given finite set only
in points with the same image (`TauCeti.exists_pos_image_closedBall_subset`). Every punctured
neighbourhood contains the spheres about it of all small enough positive radii
(`TauCeti.eventually_sphere_subset`).

The frontier of the closed annulus `closedBall y R \ ball y r` lies on its two boundary spheres
(`TauCeti.frontier_closedBall_sdiff_ball_subset`), and so does that of the open annulus
`ball y R ∩ (closedBall y r)ᶜ` (`TauCeti.frontier_ball_inter_compl_closedBall_subset`). A point
outside a closed ball containing the support of a function lies outside its closed support
(`TauCeti.notMem_tsupport_of_support_subset_closedBall`).

Of pairwise disjoint balls, a point of one of them lying in the union of their shrunk concentric
balls lies in its own shrunk ball (`Metric.mem_ball_mul_of_mem_iUnion`).

If `dist (x i) u ^ n ≤ g i` eventually along a filter `l` with `g → 0`, then `x → u` along `l`
(`TauCeti.tendsto_of_dist_pow_le_of_tendsto_zero`).
-/

public section

namespace TauCeti

open Filter Metric Set Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- If a compact set contains arbitrarily good approximate midpoints of two points, it contains
an exact midpoint.

Adapted from `exact_split_of_compact_approximation` in `Geodesics.lean` in the
[Poincaré formalization](https://github.com/frenzymath/PoincareConjecture), which credits
`GromovHausdorff/LengthLimit.lean`. -/
theorem _root_.IsCompact.exists_midpoint_of_approximation {x y : X} {K : Set X} (hK : IsCompact K)
    (happrox : ∀ ε > (0 : ℝ), ∃ z ∈ K,
      dist x z < dist x y / 2 + ε ∧ dist z y < dist x y / 2 + ε) :
    ∃ z ∈ K, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  let f : X → ℝ := fun z ↦ max (dist x z) (dist z y)
  have hf : Continuous f := (continuous_const.dist continuous_id).max
    (continuous_id.dist continuous_const)
  obtain ⟨w, hw, _, _⟩ := happrox 1 zero_lt_one
  obtain ⟨z, hzK, hz⟩ := hK.exists_isMinOn ⟨w, hw⟩ hf.continuousOn
  have hmin : f z ≤ dist x y / 2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, hw, hxw, hwy⟩ := happrox ε hε
    exact (isMinOn_iff.mp hz w hw).trans (max_lt hxw hwy).le
  have hxz := (le_max_left (dist x z) (dist z y)).trans hmin
  have hzy := (le_max_right (dist x z) (dist z y)).trans hmin
  exact ⟨z, hzK, by linarith [dist_triangle x z y], by linarith [dist_triangle x z y]⟩

/-- Open balls in a locally compact pseudometric space are locally compact. -/
instance instLocallyCompactSpaceBall [LocallyCompactSpace X] (c : X) (r : ℝ) :
    LocallyCompactSpace (Metric.ball c r) := Metric.isOpen_ball.locallyCompactSpace

/-- Every neighbourhood of `x` contains a closed ball about `x` of positive radius less than any
given `ε > 0`. -/
theorem exists_pos_lt_closedBall_subset {U : Set X} {x : X} (hU : U ∈ 𝓝 x) {ε : ℝ}
    (hε : 0 < ε) : ∃ r, 0 < r ∧ r < ε ∧ closedBall x r ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  exact ⟨min δ (ε / 2), lt_min hδ (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε),
    (closedBall_subset_closedBall (min_le_left _ _)).trans hδU⟩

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

/-- If `dist (x i) u ^ n ≤ g i` eventually along `l` and `g` tends to `0`, then `x` tends to `u`
along `l`. -/
theorem tendsto_of_dist_pow_le_of_tendsto_zero {ι : Type*} {l : Filter ι} {x : ι → X} {u : X}
    {n : ℕ} {g : ι → ℝ} (hle : ∀ᶠ i in l, dist (x i) u ^ n ≤ g i) (hg : Tendsto g l (𝓝 0)) :
    Tendsto x l (𝓝 u) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hle, hg.eventually (gt_mem_nhds (pow_pos hε n))] with i hi hgi
  exact lt_of_pow_lt_pow_left₀ n hε.le (hi.trans_lt hgi)

end TauCeti
