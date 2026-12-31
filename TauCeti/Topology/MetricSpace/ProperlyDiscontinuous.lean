/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Properly discontinuous actions on metric spaces

For a properly discontinuous action on a locally compact metric space, every point `x` lies in a
ball which meets none of its translates by group elements outside the stabilizer of `x`: a group
element moving that ball to meet itself already fixes `x`.

This separation is one half of the localization of an orbit space near a point with nontrivial
stabilizer. The other half, that the ball is itself invariant under the stabilizer, does not
follow from the hypotheses here: under `ContinuousConstSMul` alone an element fixing `x` need not
preserve a ball about `x`. Once that invariance is supplied — for an isometric action, say, whose
elements fixing `x` preserve every ball about `x` — the orbit space of the whole group near `x`
agrees with the orbit space of the single stabilizer, which for a properly discontinuous action
is a finite group.

On a proper metric space, only finitely many elements of a properly discontinuous action move a
given point a bounded distance.

There is also a criterion for the discreteness of the acting group, which does not assume that the
action is properly discontinuous: a T₁ (equivalently, Hausdorff) topological group is discrete if,
for some point whose orbit map is continuous at `1`, only finitely many of its elements move the
point a distance less than some `r > 0`.

## Main results

* `TauCeti.eventually_smul_eq_self_of_image_smul_ball_inter_nonempty`: for every small enough
  ball about a point, a scalar moving a point of the ball into the ball fixes the centre.
* `TauCeti.exists_ball_disjoint_smul_of_notMem_stabilizer`: a small enough ball about a point is
  disjoint from each of its translates by a group element not fixing that point.
* `IsCompact.exists_pos_forall_dist_smul_lt_imp_smul_eq_self`: uniformly over a compact
  set, the scalars moving a given point sufficiently little have a common fixed point.
* `ProperlyDiscontinuousSMul.finite_setOf_dist_smul_le`: finitely many elements move a point a
  bounded distance.
* `TauCeti.discreteTopology_of_finite_setOf_dist_smul_lt`: a criterion for discreteness.
-/

public section

open Filter Metric MulAction Set Topology

open scoped Pointwise

namespace TauCeti

variable (G : Type*) {X : Type*} [PseudoMetricSpace X] [T2Space X]

/-- **Small balls are separated from translates that move the centre.** For a properly
discontinuous scalar action on a locally compact Hausdorff pseudo-metric space, for every small
enough `r > 0`, a scalar moving some point of the ball of radius `r` about `x` into that ball
fixes `x`. -/
theorem eventually_smul_eq_self_of_image_smul_ball_inter_nonempty [LocallyCompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] (x : X) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ g : G,
      ((g • ·) '' ball x r ∩ ball x r).Nonempty → g • x = x := by
  obtain ⟨U, hU, hfix⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G x
  filter_upwards [(eventually_ball_subset hU).filter_mono nhdsWithin_le_nhds] with r hr g hg
  exact hfix g (hg.mono (inter_subset_inter (image_mono hr) hr))

/-- **A small enough ball meets no translate of itself by an element outside the stabilizer.**
For a properly discontinuous action on a locally compact Hausdorff pseudo-metric space, some ball
about `x` is moved to meet itself only by the elements fixing `x`. -/
theorem exists_ball_disjoint_smul_of_notMem_stabilizer [LocallyCompactSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] (x : X) :
    ∃ r > 0, ∀ g : G, g ∉ stabilizer G x → Disjoint (g • ball x r) (ball x r) := by
  obtain ⟨r, hfix, hr⟩ :=
    ((eventually_smul_eq_self_of_image_smul_ball_inter_nonempty G x).and
      self_mem_nhdsWithin).exists
  refine ⟨r, hr, fun g hg ↦ ?_⟩
  by_contra hdis
  rw [not_disjoint_iff_nonempty_inter, ← image_smul] at hdis
  exact hg (MulAction.mem_stabilizer_iff.mpr (hfix g hdis))

/-- Only finitely many elements of a properly discontinuous action on a proper pseudo-metric space
move a given point a bounded distance. -/
theorem _root_.ProperlyDiscontinuousSMul.finite_setOf_dist_smul_le {Γ X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [SMul Γ X] [ProperlyDiscontinuousSMul Γ X] (x : X)
    (r : ℝ) : {γ : Γ | dist (γ • x) x ≤ r}.Finite :=
  ProperlyDiscontinuousSMul.finite_setOf_smul_mem (isCompact_closedBall x r) x

/-- **A criterion for discreteness**: a T₁ (equivalently, Hausdorff) topological group is discrete
if it acts on a pseudo-metric space with an orbit map at a point `x` which is continuous at `1`, and
only finitely many of its elements move `x` a distance less than some `r > 0`. This is
`TauCeti.discreteTopology_of_finite_setOf_smul_mem` for a ball. -/
theorem discreteTopology_of_finite_setOf_dist_smul_lt {Γ X : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [T1Space Γ] [PseudoMetricSpace X] [MulAction Γ X] {x : X}
    (hcont : ContinuousAt (fun γ : Γ ↦ γ • x) 1) {r : ℝ} (hr : 0 < r)
    (h : {γ : Γ | dist (γ • x) x < r}.Finite) : DiscreteTopology Γ :=
  discreteTopology_of_finite_setOf_smul_mem hcont (ball_mem_nhds x hr) h

end TauCeti

/-- For a properly discontinuous action, the scalars moving a given point by sufficiently
little have a common fixed point. The threshold is uniform on compact sets. -/
theorem IsCompact.exists_pos_forall_dist_smul_lt_imp_smul_eq_self {X : Type*}
    [PseudoMetricSpace X] [T2Space X] [LocallyCompactSpace X] {K : Set X} (hK : IsCompact K)
    (G : Type*) [SMul G X] [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] :
    ∃ ε > 0, ∀ x ∈ K, ∃ y : X, ∀ g : G, dist (g • x) x < ε → g • y = y := by
  choose U hU hfix using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G (T := X)
  have hcover : K ⊆ ⋃ x, interior (U x) :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩
  obtain ⟨ε, hε, h⟩ := lebesgue_number_lemma_of_metric hK (fun _ ↦ isOpen_interior) hcover
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := h x hx
  have hsub := hy.trans interior_subset
  exact ⟨y, fun g hg ↦ hfix y g ⟨g • x, mem_image_of_mem _ (hsub (mem_ball_self hε)),
    hsub (mem_ball.mpr hg)⟩⟩
