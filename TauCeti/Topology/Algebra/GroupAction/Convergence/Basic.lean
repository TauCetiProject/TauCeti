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
import TauCeti.Topology.Algebra.GroupAction.SubMulAction

/-!
# Convergence actions

A group `G` acting on a topological space `Y` acts on the space of distinct triples of `Y`, the
injective maps `Fin 3 → Y`. The action on `Y` is a *convergence action* if the action on distinct
triples is properly discontinuous. The group carries no topology. Convergence actions are the
dynamical counterpart of discrete groups of isometries of hyperbolic spaces, acting on the boundary
at infinity.

Proper discontinuity is asked on triples and not on points, and this file records what that
excludes: in a convergence action only finitely many elements fix three given points, and no orbit
of an infinite group on distinct triples stays in a compact set of distinct triples. In particular
a subgroup of a compact group acts on it by translations as a convergence group only if it is
finite, so that an irrational rotation of the circle does not generate a convergence action.

## Main declarations

* `TauCeti.distinctTriples`: the space of distinct triples, as an invariant set of maps.
* `TauCeti.IsConvergenceAction`: convergence actions, with the characterization
  `TauCeti.isConvergenceAction_iff` by compact sets of injective maps.
* `TauCeti.IsConvergenceAction.of_mulActionHom`: convergence actions pull back along injective
  continuous equivariant maps; in particular they pass to subgroups and are invariant under
  equivariant homeomorphisms.
* `TauCeti.IsConvergenceAction.finite_setOf_smul_mem`: in a convergence action, only finitely many
  elements move a given triple into a given compact set of distinct triples.
* `TauCeti.IsConvergenceAction.finite_of_isCompact`: a group with a convergence action is finite if
  the orbit of some triple stays in a compact set of distinct triples.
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

/-- For two distinct triples `s` and `t` and two points `a` and `b`, some coordinate of `s` differs
from `a` while the same coordinate of `t` differs from `b`. -/
theorem exists_ne_and_ne_of_mem_distinctTriples {s t : Fin 3 → Y} (hs : s ∈ distinctTriples G Y)
    (ht : t ∈ distinctTriples G Y) (a b : Y) : ∃ i, s i ≠ a ∧ t i ≠ b := by
  rw [mem_distinctTriples_iff] at hs ht
  obtain ⟨i, hia, hib⟩ := Fin.exists_ne_and_ne_of_two_lt (invFun s a) (invFun t b) (by decide)
  exact ⟨i, fun h ↦ hia (h ▸ (leftInverse_invFun hs i).symm),
    fun h ↦ hib (h ▸ (leftInverse_invFun ht i).symm)⟩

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
  simp only [isConvergenceAction_def, SubMulAction.properlyDiscontinuousSMul_iff, subset_def,
    SetLike.mem_coe, mem_distinctTriples_iff]

/-- Every action of a finite group is a convergence action. -/
theorem IsConvergenceAction.of_finite [Finite G] : IsConvergenceAction G Y :=
  isConvergenceAction_def.2 inferInstance

/-- Every action on a space with at most two points is a convergence action, since there are no
distinct triples. -/
theorem IsConvergenceAction.of_card_lt_three (hY : ENat.card Y < 3) : IsConvergenceAction G Y := by
  refine isConvergenceAction_iff.2 fun K L _ _ hK _ ↦ ?_
  refine Set.finite_empty.subset ?_
  rintro g ⟨_, ⟨t, ht, -⟩, -⟩
  exact hY.not_ge ((nonempty_distinctTriples_iff (G := G)).1
    ⟨⟨t, mem_distinctTriples_iff.2 (hK t ht)⟩⟩)

section Transfer

variable [Group H] [TopologicalSpace Z] [MulAction H Z]

/-- Convergence actions pull back along injective continuous maps that are equivariant along an
injective map of the acting groups. -/
theorem IsConvergenceAction.of_mulActionHom (h : IsConvergenceAction G Y) {φ : H → G}
    (hφ : Injective φ) (f : Z →ₑ[φ] Y) (hf : Continuous f) (hfi : Injective f) :
    IsConvergenceAction H Z := by
  have := isConvergenceAction_def.1 h
  let F : distinctTriples H Z →ₑ[φ] distinctTriples G Y :=
    { toFun := fun t ↦ ⟨f ∘ t,
        mem_distinctTriples_iff.2 (hfi.comp (mem_distinctTriples_iff.1 t.property))⟩
      map_smul' := fun g t ↦ Subtype.ext <| funext fun i ↦ by
        simp only [SubMulAction.val_smul, comp_apply, Pi.smul_apply, map_smulₛₗ] }
  exact isConvergenceAction_def.2 <| F.properlyDiscontinuousSMul hφ <|
    (continuous_pi fun i ↦ hf.comp ((continuous_apply i).comp continuous_subtypeVal)).subtype_mk _

/-- The restriction of a convergence action to a subgroup is a convergence action. -/
theorem IsConvergenceAction.subgroup (h : IsConvergenceAction G Y) (S : Subgroup G) :
    IsConvergenceAction S Y :=
  h.of_mulActionHom S.subtype_injective (⟨id, fun g y ↦ Subgroup.smul_def g y⟩ : Y →ₑ[S.subtype] Y)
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

/-- In a convergence action, only finitely many elements of the group move a given triple into a
given compact set of distinct triples. -/
theorem IsConvergenceAction.finite_setOf_smul_mem (h : IsConvergenceAction G Y)
    {K : Set (Fin 3 → Y)} (hK : IsCompact K) (hKi : ∀ s ∈ K, Injective s) (t : Fin 3 → Y) :
    {g : G | g • t ∈ K}.Finite := by
  rcases eq_empty_or_nonempty {g : G | g • t ∈ K} with he | ⟨g₀, hg₀⟩
  · exact he ▸ finite_empty
  · -- The triple `t` is distinct, because its translate `g₀ • t` is.
    have ht : Injective t := mem_distinctTriples_iff.1 <|
      ((distinctTriples G Y).smul_mem_iff' g₀).1 (mem_distinctTriples_iff.2 (hKi _ hg₀))
    refine (isConvergenceAction_iff.1 h {t} K isCompact_singleton hK (by simpa using ht)
      hKi).subset fun g hg ↦ ?_
    exact ⟨g • t, mem_image_of_mem _ (mem_singleton t), hg⟩

/-- A group with a convergence action is finite if the orbit of some triple stays in a compact set
of distinct triples. -/
theorem IsConvergenceAction.finite_of_isCompact (h : IsConvergenceAction G Y)
    {K : Set (Fin 3 → Y)} (hK : IsCompact K) (hKi : ∀ s ∈ K, Injective s) {t : Fin 3 → Y}
    (ht : ∀ g : G, g • t ∈ K) : Finite G :=
  Set.finite_univ_iff.1 ((h.finite_setOf_smul_mem hK hKi t).subset fun g _ ↦ ht g)

/-- In a convergence action, only finitely many elements of the group fix three given distinct
points. -/
theorem IsConvergenceAction.finite_stabilizer (h : IsConvergenceAction G Y) {t : Fin 3 → Y}
    (ht : Injective t) : Finite (MulAction.stabilizer G t) := by
  have := isConvergenceAction_def.1 h
  let t' : distinctTriples G Y := ⟨t, mem_distinctTriples_iff.2 ht⟩
  exact SubMulAction.stabilizer_of_subMul t' ▸ finite_stabilizer_of_properlyDiscontinuousSMul t'

/-- The action of a subgroup of a compact group on it by left translations is a convergence action
exactly when the subgroup is finite. For the circle this says that an irrational rotation does not
generate a convergence action. -/
theorem isConvergenceAction_subgroup_iff {C : Type*} [Group C] [TopologicalSpace C]
    [SeparatelyContinuousMul C] [CompactSpace C] (S : Subgroup C) :
    IsConvergenceAction S C ↔ Finite S := by
  refine ⟨fun h ↦ ?_, fun _ ↦ .of_finite⟩
  by_contra hS
  have := not_finite_iff_infinite.1 hS
  have : Infinite C := .of_injective _ S.subtype_injective
  obtain ⟨t, ht⟩ := (nonempty_distinctTriples_iff (G := S) (Y := C)).2 (by simp)
  have ht (c : C) : Injective fun i ↦ c * t i := (mul_right_injective c).comp
    (mem_distinctTriples_iff.1 ht)
  refine hS <| h.finite_of_isCompact (K := range fun (c : C) (i : Fin 3) ↦ c * t i)
    (isCompact_range (by fun_prop)) (forall_mem_range.2 ht) (t := t) fun g ↦ ?_
  exact ⟨g, funext fun i ↦ by simp [Subgroup.smul_def]⟩

end TauCeti
