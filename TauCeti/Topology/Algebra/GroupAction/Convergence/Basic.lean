/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Data.Set.Card
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Convergence actions

A group `G` acting on a topological space `Y` acts on the space of distinct triples of `Y`, the
injective maps `Fin 3 → Y`. The action on `Y` is a *convergence action* if the action on distinct
triples is properly discontinuous. The group carries no topology. Convergence actions are the
dynamical counterpart of discrete groups of isometries of hyperbolic spaces, acting on the boundary
at infinity.

Proper discontinuity is asked on triples and not on points, and this file records what that
excludes: in a convergence action only finitely many elements fix three given points, and an
infinite group preserves no nonempty compact set of distinct triples. In particular a subgroup of
a compact group acts on it by translations as a convergence group only if it is finite, so that an
irrational rotation of the circle does not generate a convergence action.

## Main declarations

* `TauCeti.distinctTriples`: the space of distinct triples, as an invariant set of maps.
* `TauCeti.IsConvergenceAction`: convergence actions, with the characterization
  `TauCeti.isConvergenceAction_iff` by compact sets of injective maps.
* `TauCeti.IsConvergenceAction.of_mulActionHom`: convergence actions pull back along injective
  continuous equivariant maps; in particular they pass to subgroups and are invariant under
  equivariant homeomorphisms.
* `TauCeti.IsConvergenceAction.finite_of_isCompact`: a group with a convergence action that
  preserves a nonempty compact set of distinct triples is finite.
* `TauCeti.isConvergenceAction_subgroup_iff`: translations of a compact group.

## References

* B. H. Bowditch, *Convergence groups and configuration spaces*, in Geometric Group Theory Down
  Under (1999), §1.
* P.-L. Blayac and G. Viaggi, *Divisible convex sets with properly embedded cones*,
  Publ. Math. IHÉS 141 (2025), Definition 6.7.
-/

public section

open Function Set

namespace TauCeti

variable {G H Y Z : Type*} [Group G] [MulAction G Y]

/-- The space of distinct triples of `Y`: the injective maps `Fin 3 → Y`, a set preserved by every
group action on `Y`. As a type it carries the subspace topology of the product. -/
def distinctTriples (G Y : Type*) [Group G] [MulAction G Y] : SubMulAction G (Fin 3 → Y) where
  carrier := {t | Injective t}
  smul_mem' g _ ht := (MulAction.injective g).comp ht

/-- A triple belongs to the space of distinct triples exactly when it is injective. -/
@[simp]
theorem mem_distinctTriples_iff {t : Fin 3 → Y} : t ∈ distinctTriples G Y ↔ Injective t :=
  Iff.rfl

/-- There are distinct triples exactly when the space has at least three points. -/
theorem nonempty_distinctTriples_iff : Nonempty (distinctTriples G Y) ↔ 3 ≤ ENat.card Y := by
  have h := le_encard_iff_exists_fin_injective (univ : Set Y) 3
  rw [encard_univ] at h
  simpa [nonempty_subtype] using h.symm

variable [TopologicalSpace Y]

/-- An action of a group on a topological space is a convergence action if the induced action on
the space of distinct triples is properly discontinuous. -/
def IsConvergenceAction (G Y : Type*) [Group G] [MulAction G Y] [TopologicalSpace Y] : Prop :=
  ProperlyDiscontinuousSMul G (distinctTriples G Y)

/-- The defining characterization of a convergence action. -/
theorem isConvergenceAction_def :
    IsConvergenceAction G Y ↔ ProperlyDiscontinuousSMul G (distinctTriples G Y) :=
  Iff.rfl

/-- An action is a convergence action exactly when, for all compact sets `K` and `L` of injective
maps `Fin 3 → Y`, only finitely many elements of the group move `K` to meet `L`. -/
theorem isConvergenceAction_iff :
    IsConvergenceAction G Y ↔ ∀ K L : Set (Fin 3 → Y), IsCompact K → IsCompact L →
      (∀ t ∈ K, Injective t) → (∀ t ∈ L, Injective t) →
        {g : G | ((g • ·) '' K ∩ L).Nonempty}.Finite := by
  rw [isConvergenceAction_def]
  constructor
  · intro h K L hK hL hKi hLi
    have key {M : Set (Fin 3 → Y)} (hM : IsCompact M) (hMi : ∀ t ∈ M, Injective t) :
        IsCompact ((↑) ⁻¹' M : Set (distinctTriples G Y)) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hM fun t ht ↦ ⟨⟨t, hMi t ht⟩, rfl⟩
    refine (h.finite_disjoint_inter_image (key hK hKi) (key hL hLi)).subset ?_
    rintro g ⟨_, ⟨t, ht, rfl⟩, hgt⟩
    exact ⟨g • ⟨t, hKi t ht⟩, ⟨⟨t, hKi t ht⟩, ht, rfl⟩, hgt⟩
  · refine fun h ↦ ⟨fun {K L} hK hL ↦ ?_⟩
    refine (h _ _ (hK.image continuous_subtypeVal) (hL.image continuous_subtypeVal)
      (forall_mem_image.2 fun t _ ↦ t.property)
      (forall_mem_image.2 fun t _ ↦ t.property)).subset ?_
    rintro g ⟨_, ⟨t, ht, rfl⟩, hgt⟩
    exact ⟨g • (t : Fin 3 → Y), ⟨t, ⟨t, ht, rfl⟩, rfl⟩, ⟨g • t, hgt, rfl⟩⟩

/-- Every action of a finite group is a convergence action. -/
theorem IsConvergenceAction.of_finite [Finite G] : IsConvergenceAction G Y :=
  isConvergenceAction_def.2 inferInstance

/-- Every action on a space with at most two points is a convergence action, since there are no
distinct triples. -/
theorem IsConvergenceAction.of_card_lt_three (hY : ENat.card Y < 3) : IsConvergenceAction G Y := by
  refine isConvergenceAction_iff.2 fun K L _ _ hK _ ↦ ?_
  refine Set.finite_empty.subset ?_
  rintro g ⟨_, ⟨t, ht, -⟩, -⟩
  exact hY.not_ge ((nonempty_distinctTriples_iff (G := G)).1 ⟨⟨t, hK t ht⟩⟩)

section Transfer

variable [Group H] [TopologicalSpace Z] [MulAction H Z]

/-- Convergence actions pull back along injective continuous maps that are equivariant along an
injective map of the acting groups. -/
theorem IsConvergenceAction.of_mulActionHom (h : IsConvergenceAction G Y) {φ : H → G}
    (hφ : Injective φ) (f : Z →ₑ[φ] Y) (hf : Continuous f) (hfi : Injective f) :
    IsConvergenceAction H Z := by
  have := isConvergenceAction_def.1 h
  let F : distinctTriples H Z →ₑ[φ] distinctTriples G Y :=
    { toFun := fun t ↦ ⟨f ∘ t, hfi.comp t.property⟩
      map_smul' := fun g t ↦ Subtype.ext <| funext fun i ↦ map_smulₛₗ f g (t.val i) }
  exact isConvergenceAction_def.2 <| F.properlyDiscontinuousSMul hφ <|
    (continuous_pi fun i ↦ hf.comp ((continuous_apply i).comp continuous_subtypeVal)).subtype_mk _

/-- The restriction of a convergence action to a subgroup is a convergence action. -/
theorem IsConvergenceAction.subgroup (h : IsConvergenceAction G Y) (S : Subgroup G) :
    IsConvergenceAction S Y :=
  h.of_mulActionHom S.subtype_injective (⟨id, fun _ _ ↦ rfl⟩ : Y →ₑ[S.subtype] Y)
    continuous_id injective_id

/-- Being a convergence action is invariant under equivariant homeomorphisms. -/
theorem isConvergenceAction_congr [MulAction G Z] (e : Y ≃ₜ Z)
    (he : ∀ (g : G) (y : Y), e (g • y) = g • e y) :
    IsConvergenceAction G Y ↔ IsConvergenceAction G Z := by
  refine ⟨fun h ↦ h.of_mulActionHom injective_id (MulActionHom.mk e.symm fun g z ↦ ?_)
      e.symm.continuous e.symm.injective,
    fun h ↦ h.of_mulActionHom injective_id (MulActionHom.mk e he) e.continuous e.injective⟩
  rw [e.symm_apply_eq, id, he, e.apply_symm_apply]

end Transfer

/-- A group with a convergence action that maps some nonempty compact set of distinct triples into
itself is finite. -/
theorem IsConvergenceAction.finite_of_isCompact (h : IsConvergenceAction G Y)
    {K : Set (Fin 3 → Y)} (hK : IsCompact K) (hne : K.Nonempty) (hKi : ∀ t ∈ K, Injective t)
    (hinv : ∀ g : G, ∀ t ∈ K, g • t ∈ K) : Finite G := by
  obtain ⟨t, ht⟩ := hne
  refine Set.finite_univ_iff.1 ((isConvergenceAction_iff.1 h K K hK hK hKi hKi).subset ?_)
  exact fun g _ ↦ ⟨g • t, mem_image_of_mem _ ht, hinv g t ht⟩

/-- In a convergence action, only finitely many elements of the group fix three given distinct
points. -/
theorem IsConvergenceAction.finite_stabilizer (h : IsConvergenceAction G Y) {t : Fin 3 → Y}
    (ht : Injective t) : Finite (MulAction.stabilizer G t) :=
  (h.subgroup _).finite_of_isCompact isCompact_singleton (singleton_nonempty t)
    (by simpa using ht) (by simp [Subgroup.smul_def])

/-- A subgroup of a compact group, acting on it by left translations, is a convergence group only if
it is finite. For the circle this says that an irrational rotation does not generate a convergence
action. -/
theorem isConvergenceAction_subgroup_iff {C : Type*} [Group C] [TopologicalSpace C]
    [SeparatelyContinuousMul C] [CompactSpace C] (S : Subgroup C) :
    IsConvergenceAction S C ↔ Finite S := by
  refine ⟨fun h ↦ ?_, fun _ ↦ .of_finite⟩
  by_contra hS
  have := not_finite_iff_infinite.1 hS
  have : Infinite C := .of_injective _ S.subtype_injective
  obtain ⟨t, ht⟩ := (nonempty_distinctTriples_iff (G := S) (Y := C)).2 (by simp)
  have ht (c : C) : Injective fun i ↦ c * t i := (mul_right_injective c).comp ht
  refine hS <| h.finite_of_isCompact (K := range fun (c : C) (i : Fin 3) ↦ c * t i)
    (isCompact_range (by fun_prop)) (range_nonempty _) (forall_mem_range.2 ht) ?_
  rintro g _ ⟨c, rfl⟩
  exact ⟨g * c, funext fun i ↦ by simp [Subgroup.smul_def, mul_assoc]⟩

end TauCeti
