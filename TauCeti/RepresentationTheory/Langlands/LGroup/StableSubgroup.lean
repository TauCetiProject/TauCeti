/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Stable
public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Subgroups of the L-group defined by stable closed subgroups

Let a group `W` act through `σ : W →* Aut H` on an affine group `G = Spec H` over `k`, and let
`N` be a closed subgroup of `G` that is stable under `W` (`TauCeti.HopfIdeal.IsStable`). For a
commutative `k`-algebra `K` the elements `(g, w)` with `g ∈ N(K)` form a subgroup `N(K) ⋊ W` of the
L-group `G(K) ⋊ W`.

When `G` is the dual group of a reductive group with its pinned Galois action, the standard
parabolic subgroups of the L-group and their standard Levi subgroups have this form, for `N` a
Galois-stable standard parabolic or Levi subgroup of `G`.

## Main definitions

* `TauCeti.HopfIdeal.IsStable.semidirectSubgroup`: the subgroup `N(K) ⋊ W` of `G(K) ⋊ W`.

## Main results

* `TauCeti.HopfIdeal.IsStable.semidirectSubgroup_sup`: the subgroup defined by an intersection is
  the intersection of the subgroups.
* `TauCeti.HopfIdeal.IsStable.isClosed_semidirectSubgroup`: the subgroup `N(K) ⋊ W` is closed in the
  L-group.

## References

* A. Borel, *Automorphic L-functions*, §3.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.Langlands

namespace TauCeti.HopfIdeal.IsStable

universe u v w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H} {I J : HopfIdeal k H}

/-- **The subgroup `N(K) ⋊ W` of the L-group** `G(K) ⋊ W` defined by a stable closed subgroup `N` of
`G`: it consists of the elements `(g, w)` with `g ∈ N(K)`. -/
def semidirectSubgroup (hI : I.IsStable σ) (K : Type w) [CommRing K] [Algebra k K] :
    Subgroup (LGroup σ K) :=
  leftSubgroup (pointsAction σ K) (quotientPointsSubgroup H I (CommAlgCat.of k K))
    (hI.pointsAction_mem K)

variable (hI : I.IsStable σ) (K : Type w) [CommRing K] [Algebra k K]

/-- An element of the L-group lies in `N(K) ⋊ W` exactly when its `G(K)`-coordinate lies in
`N(K)`. -/
@[simp]
theorem mem_semidirectSubgroup {x : LGroup σ K} : x ∈ hI.semidirectSubgroup K ↔
    x.left ∈ quotientPointsSubgroup H I (CommAlgCat.of k K) :=
  mem_leftSubgroup ..

/-- The subgroup `N(K) ⋊ W` meets `G(K)` in `N(K)`. -/
@[simp]
theorem comap_inl_semidirectSubgroup : (hI.semidirectSubgroup K).comap inl =
    quotientPointsSubgroup H I (CommAlgCat.of k K) :=
  comap_inl_leftSubgroup ..

/-- The subgroup `N(K) ⋊ W` surjects onto `W`. -/
@[simp]
theorem map_rightHom_semidirectSubgroup : (hI.semidirectSubgroup K).map rightHom = ⊤ :=
  map_rightHom_leftSubgroup ..

/-- The subgroup of the L-group defined by the whole group `G` is the whole L-group. -/
@[simp]
theorem semidirectSubgroup_bot (h : (⊥ : HopfIdeal k H).IsStable σ) :
    h.semidirectSubgroup K = ⊤ := by
  ext
  simp [quotientPointsSubgroup_bot]

/-- The subgroup of the L-group defined by the intersection of two stable closed subgroups is the
intersection of the subgroups that they define. This is not a `simp` lemma, since `simp` cannot
find the stability of the two subgroups from the left-hand side. -/
theorem semidirectSubgroup_sup (hJ : J.IsStable σ) :
    (hI.sup hJ).semidirectSubgroup K = hI.semidirectSubgroup K ⊓ hJ.semidirectSubgroup K := by
  ext
  simp [quotientPointsSubgroup_sup]

/-- A larger stable closed subgroup defines a larger subgroup of the L-group. Hopf ideals reverse
inclusion. -/
theorem semidirectSubgroup_le_of_le (hJ : J.IsStable σ) (h : I ≤ J) :
    hJ.semidirectSubgroup K ≤ hI.semidirectSubgroup K := fun x hx ↦ by
  rw [mem_semidirectSubgroup] at hx ⊢
  exact quotientPointsSubgroup_le_of_le H h _ hx

/-- **The subgroup `N(K) ⋊ W` is closed** in the L-group, for a topological `k`-algebra `K` whose
points are closed. -/
theorem isClosed_semidirectSubgroup [TopologicalSpace K] [T1Space K] [TopologicalSpace W] :
    IsClosed (hI.semidirectSubgroup K : Set (LGroup σ K)) := by
  have h : (hI.semidirectSubgroup K : Set (LGroup σ K)) =
      left ⁻¹' (quotientPointsSubgroup H I (CommAlgCat.of k K) : Set (WithConv (H →ₐ[k] K))) :=
    Set.ext fun _ ↦ hI.mem_semidirectSubgroup K
  exact h ▸ (PointTopology.isClosed_quotientPointsSubgroup K H I).preimage continuous_left

end TauCeti.HopfIdeal.IsStable
