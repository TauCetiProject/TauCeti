/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Subgroups of the L-group defined by stable closed subgroups

Let a group `W` act through `σ : W →* Aut H` on an affine group `G = Spec H` over `k`, and let
`I` be the Hopf ideal of a closed subgroup `N` of `G`. The subgroup `N` is stable under `W` if every
`σ w` maps `I` into itself. For a stable `N` and a commutative `k`-algebra `K` the elements `(g, w)`
with `g ∈ N(K)` form a subgroup `N(K) ⋊ W` of the L-group `G(K) ⋊ W`.

When `G` is the dual group of a reductive group with its pinned Galois action, the standard
parabolic subgroups of the L-group and their standard Levi subgroups have this form, for `N` a
Galois-stable standard parabolic or Levi subgroup of `G`.

If `N` is reduced and of finite type over a field, then it is stable exactly when its group of
points over one algebraically closed extension is.

## Main definitions

* `TauCeti.Langlands.LGroup.IsStable`: the closed subgroup cut out by a Hopf ideal is stable under
  the action.
* `TauCeti.Langlands.LGroup.IsStable.semidirectSubgroup`: the subgroup `N(K) ⋊ W` of `G(K) ⋊ W`.

## Main results

* `TauCeti.Langlands.LGroup.isStable_iff_forall_pointsAction_mem`: stability is detected on the
  points over an algebraically closed field.
* `TauCeti.Langlands.LGroup.IsStable.isClosed_semidirectSubgroup`: the subgroup `N(K) ⋊ W` is closed
  in the L-group.

## References

* A. Borel, *Automorphic L-functions*, §3.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u v w

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H} {I J : HopfIdeal k H}

/-- The closed subgroup cut out by the Hopf ideal `I` is **stable** under the action `σ` of `W` if
every `σ w` maps `I` into itself. -/
def IsStable (σ : W →* Aut H) (I : HopfIdeal k H) : Prop :=
  ∀ w, ∀ x ∈ I, (σ w).asIso.hom.hom x ∈ I

/-- Stability, unfolded. -/
theorem isStable_iff : IsStable σ I ↔ ∀ w, ∀ x ∈ I, (σ w).asIso.hom.hom x ∈ I :=
  .rfl

/-- If `W` acts trivially, then every closed subgroup is stable. -/
@[simp]
theorem isStable_one (I : HopfIdeal k H) : IsStable (1 : W →* Aut H) I :=
  fun _ x hx ↦ by simpa using hx

/-- The whole group is stable. -/
@[simp]
theorem isStable_bot : IsStable σ (⊥ : HopfIdeal k H) := fun w x hx ↦ by
  rw [HopfIdeal.mem_bot] at hx ⊢
  rw [hx, map_zero]

namespace IsStable

/-- The automorphisms by which `W` acts preserve membership in the Hopf ideal of a stable closed
subgroup in both directions. -/
theorem apply_mem_iff (hI : IsStable σ I) (w : W) (x : H) :
    (σ w).asIso.hom.hom x ∈ I ↔ x ∈ I := by
  refine ⟨fun hx ↦ ?_, hI w x⟩
  simpa using hI w⁻¹ _ hx

/-- The action of `W` preserves the points of a stable closed subgroup. -/
theorem pointsAction_mem (hI : IsStable σ I) (K : Type w) [CommRing K] [Algebra k K] (w : W)
    (x : WithConv (H →ₐ[k] K)) (hx : x ∈ quotientPointsSubgroup H I (CommAlgCat.of k K)) :
    pointsAction σ K w x ∈ quotientPointsSubgroup H I (CommAlgCat.of k K) := by
  rw [mem_quotientPointsSubgroup_iff] at hx ⊢
  intro h hh
  rw [pointsAction_apply_apply, ← map_inv]
  exact hx _ (hI _ _ hh)

/-- **The subgroup `N(K) ⋊ W` of the L-group** `G(K) ⋊ W` defined by a stable closed subgroup `N` of
`G`: it consists of the elements `(g, w)` with `g ∈ N(K)`. -/
def semidirectSubgroup (hI : IsStable σ I) (K : Type w) [CommRing K] [Algebra k K] :
    Subgroup (LGroup σ K) :=
  leftSubgroup (pointsAction σ K) (quotientPointsSubgroup H I (CommAlgCat.of k K))
    (hI.pointsAction_mem K)

variable (hI : IsStable σ I) (K : Type w) [CommRing K] [Algebra k K]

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
theorem semidirectSubgroup_bot (h : IsStable σ (⊥ : HopfIdeal k H)) :
    h.semidirectSubgroup K = ⊤ := by
  ext
  simp [quotientPointsSubgroup_bot]

/-- A larger stable closed subgroup defines a larger subgroup of the L-group. Hopf ideals reverse
inclusion. -/
theorem semidirectSubgroup_le_of_le (hJ : IsStable σ J) (h : I ≤ J) :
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

end IsStable

/-- A closed subgroup is stable exactly when its inverse image under each of the automorphisms by
which `W` acts is the subgroup itself. -/
theorem isStable_iff_comapOfSurjective_eq : IsStable σ I ↔
    ∀ w, I.comapOfSurjective (σ w).asIso.hom.hom
      (ConcreteCategory.bijective_of_isIso (σ w).asIso.hom).2 = I := by
  refine ⟨fun hI w ↦ HopfIdeal.ext fun x ↦ ?_, fun h w x hx ↦ ?_⟩
  · rw [HopfIdeal.mem_comapOfSurjective, hI.apply_mem_iff]
  · rwa [← h w, HopfIdeal.mem_comapOfSurjective] at hx

end CommRing

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {σ : W →* Aut H} {I : HopfIdeal k H}

/-- **Stability is detected on points.** A reduced closed subgroup `N` of finite type is stable
exactly when the action of `W` preserves its group of points over an algebraically closed
extension of the base field. -/
theorem isStable_iff_forall_pointsAction_mem [Algebra.FiniteType k (H.quotient I)]
    [IsReduced (H.quotient I)] (K : Type w) [Field K] [Algebra k K] [IsAlgClosed K] :
    IsStable σ I ↔ ∀ w, ∀ x ∈ quotientPointsSubgroup H I (CommAlgCat.of k K),
      pointsAction σ K w x ∈ quotientPointsSubgroup H I (CommAlgCat.of k K) := by
  refine ⟨fun hI ↦ hI.pointsAction_mem K, fun h w x hx ↦ ?_⟩
  have hle : I.map (σ w).asIso.hom.hom ≤ I := by
    refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := K) fun p hp ↦ ?_
    rw [mem_quotientPointsSubgroup_map_iff (σ w).asIso.hom]
    convert h w⁻¹ p hp using 1
    ext a
    simp
  exact hle (HopfIdeal.mem_map_of_mem _ hx)

end Field

end TauCeti.Langlands.LGroup
