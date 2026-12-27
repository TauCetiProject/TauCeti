/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Convergence.Conical
public import TauCeti.Topology.Algebra.GroupAction.Parabolic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Geometrically finite convergence actions

A convergence action of a group by homeomorphisms on a compact metrizable space with at least three
points is *geometrically finite* if every point of the space is conical or bounded parabolic. The
stabilizers of the bounded parabolic points are the *peripheral subgroups* of the action. Such
actions describe relative hyperbolicity dynamically: a group that is not virtually cyclic and is
hyperbolic relative to finitely many finitely generated infinite proper subgroups acts in this way
on its Bowditch boundary, and the peripheral subgroups are the conjugates of the given ones. This is
background from the references and is not formalized here.

The hypothesis on the number of points excludes degenerate examples: on a space with two points
every action is a convergence action, and all points are conical.

## Main declarations

* `TauCeti.IsGeometricallyFiniteAction`: geometrically finite convergence actions.
* `TauCeti.peripheralSubgroups`: the set of peripheral subgroups of an action. For an action by
  homeomorphisms it is closed under conjugation (`TauCeti.conj_smul_mem_peripheralSubgroups_iff`).
* `TauCeti.HasFinitelyGeneratedPeripherals`: the condition that all peripheral subgroups are
  finitely generated. It holds for finitely generated commutative groups
  (`TauCeti.hasFinitelyGeneratedPeripherals_of_commGroup`).
* `TauCeti.IsGeometricallyFiniteAction.of_forall_isConicalPoint`: convergence actions by
  homeomorphisms on compact metrizable spaces with at least three points, all of whose points are
  conical, are geometrically finite. Blayac and Viaggi call such actions uniform.
* `TauCeti.isGeometricallyFiniteAction_congr`, `TauCeti.map_mem_peripheralSubgroups_iff`:
  invariance under equivariant homeomorphisms.
* `TauCeti.IsCollapsing.not_isGeometricallyFiniteAction`: an action for which the whole group is
  collapsing for a pair `(p, p)` is not geometrically finite. Hence a group with a geometrically
  finite action is infinite (`TauCeti.IsGeometricallyFiniteAction.infinite`), does not fix a
  parabolic point (`TauCeti.IsGeometricallyFiniteAction.stabilizer_ne_top`) and is not itself a
  peripheral subgroup (`TauCeti.IsGeometricallyFiniteAction.top_notMem_peripheralSubgroups`).

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012), 1250016,
  §6.
* P.-L. Blayac and G. Viaggi, *Divisible convex sets with properly embedded cones*,
  Publ. Math. IHÉS 141 (2025), Definition 6.7 and Remark 6.8.
-/

public section

open Function MulAction Set TopologicalSpace
open scoped Pointwise

namespace TauCeti

variable {G H Y Z : Type*} [Group G] [MulAction G Y] [TopologicalSpace Y]

/-- An action of a group on a topological space is geometrically finite if it is a convergence
action by homeomorphisms, the space is compact and metrizable and has at least three points, and
each of its points is conical or bounded parabolic. -/
structure IsGeometricallyFiniteAction (G Y : Type*) [Group G] [MulAction G Y]
    [TopologicalSpace Y] : Prop where
  /-- The space is compact. -/
  compactSpace : CompactSpace Y
  /-- The space is metrizable. -/
  metrizableSpace : MetrizableSpace Y
  /-- The space has at least three points. -/
  three_le_card : 3 ≤ ENat.card Y
  /-- The group acts by homeomorphisms. -/
  continuousConstSMul : ContinuousConstSMul G Y
  /-- The action is a convergence action. -/
  isConvergenceAction : IsConvergenceAction G Y
  /-- Every point is conical or bounded parabolic. -/
  isConicalPoint_or_isBoundedParabolicPoint (y : Y) :
    IsConicalPoint G y ∨ IsBoundedParabolicPoint G y

/-- A convergence action by homeomorphisms on a compact metrizable space with at least three points
is geometrically finite if all points are conical. -/
theorem IsGeometricallyFiniteAction.of_forall_isConicalPoint [CompactSpace Y] [MetrizableSpace Y]
    [ContinuousConstSMul G Y] (hY : 3 ≤ ENat.card Y) (h : IsConvergenceAction G Y)
    (hc : ∀ y : Y, IsConicalPoint G y) : IsGeometricallyFiniteAction G Y :=
  ⟨‹_›, ‹_›, hY, ‹_›, h, fun y ↦ .inl (hc y)⟩

/-- The peripheral subgroups of an action: the stabilizers of its bounded parabolic points. -/
def peripheralSubgroups (G Y : Type*) [Group G] [MulAction G Y] [TopologicalSpace Y] :
    Set (Subgroup G) :=
  {P | ∃ p : Y, IsBoundedParabolicPoint G p ∧ stabilizer G p = P}

/-- A subgroup is peripheral exactly when it is the stabilizer of a bounded parabolic point. -/
theorem mem_peripheralSubgroups_iff {P : Subgroup G} :
    P ∈ peripheralSubgroups G Y ↔ ∃ p : Y, IsBoundedParabolicPoint G p ∧ stabilizer G p = P :=
  Iff.rfl

/-- The stabilizer of a bounded parabolic point is a peripheral subgroup. -/
theorem IsBoundedParabolicPoint.stabilizer_mem_peripheralSubgroups {p : Y}
    (hp : IsBoundedParabolicPoint G p) : stabilizer G p ∈ peripheralSubgroups G Y :=
  ⟨p, hp, rfl⟩

/-- Peripheral subgroups are infinite. -/
theorem infinite_of_mem_peripheralSubgroups {P : Subgroup G} (hP : P ∈ peripheralSubgroups G Y) :
    Infinite P := by
  obtain ⟨p, hp, rfl⟩ := hP
  exact hp.isParabolicPoint.infinite_stabilizer.to_subtype

/-- An action has finitely generated peripherals if each of its peripheral subgroups is finitely
generated. -/
def HasFinitelyGeneratedPeripherals (G Y : Type*) [Group G] [MulAction G Y] [TopologicalSpace Y] :
    Prop :=
  ∀ P ∈ peripheralSubgroups G Y, IsMulFG P

/-- The defining characterization of an action with finitely generated peripherals. -/
theorem hasFinitelyGeneratedPeripherals_def :
    HasFinitelyGeneratedPeripherals G Y ↔ ∀ P ∈ peripheralSubgroups G Y, IsMulFG P :=
  Iff.rfl

/-- The peripheral subgroups are finitely generated exactly when the stabilizers of the bounded
parabolic points are. -/
theorem hasFinitelyGeneratedPeripherals_iff : HasFinitelyGeneratedPeripherals G Y ↔
    ∀ p : Y, IsBoundedParabolicPoint G p → IsMulFG (stabilizer G p) :=
  ⟨fun h _ hp ↦ h _ hp.stabilizer_mem_peripheralSubgroups, fun h _ ⟨_, hp, hP⟩ ↦ hP ▸ h _ hp⟩

/-- Every action of a finitely generated commutative group has finitely generated peripherals. -/
theorem hasFinitelyGeneratedPeripherals_of_commGroup {G : Type*} [CommGroup G] [IsMulFG G]
    [MulAction G Y] : HasFinitelyGeneratedPeripherals G Y :=
  fun _ _ ↦ inferInstance

section Transfer

variable [Group H] [MulAction H Z] [TopologicalSpace Z]

/-- A homeomorphism that is equivariant along an isomorphism of the acting groups identifies the
peripheral subgroups. -/
theorem map_mem_peripheralSubgroups_iff (φ : G ≃* H) (e : Y ≃ₜ Z)
    (he : ∀ (g : G) (y : Y), e (g • y) = φ g • e y) {P : Subgroup G} :
    P.map φ.toMonoidHom ∈ peripheralSubgroups H Z ↔ P ∈ peripheralSubgroups G Y := by
  have hstab (p : Y) : stabilizer H (e p) = (stabilizer G p).map φ.toMonoidHom :=
    TauCeti.MulAction.stabilizer_eq_map_of_injOn φ.surjective e.injective.injOn
      (fun _ ↦ mem_univ _) fun g ↦ by simp [he]
  have hinj : Injective (Subgroup.map φ.toMonoidHom) := Subgroup.map_injective φ.injective
  simp only [mem_peripheralSubgroups_iff, e.surjective.exists, hstab,
    isBoundedParabolicPoint_congr φ e he, hinj.eq_iff]

/-- Having finitely generated peripherals is invariant under homeomorphisms that are equivariant
along an isomorphism of the acting groups. -/
theorem hasFinitelyGeneratedPeripherals_congr (φ : G ≃* H) (e : Y ≃ₜ Z)
    (he : ∀ (g : G) (y : Y), e (g • y) = φ g • e y) :
    HasFinitelyGeneratedPeripherals G Y ↔ HasFinitelyGeneratedPeripherals H Z := by
  have hφ : Surjective (Subgroup.map φ.toMonoidHom) := φ.mapSubgroup.surjective
  simp only [HasFinitelyGeneratedPeripherals, hφ.forall, map_mem_peripheralSubgroups_iff φ e he]
  exact forall₂_congr fun P _ ↦ isMulFG_congr (φ.subgroupMap P)

/-- A homeomorphism that is equivariant along an isomorphism of the acting groups carries a
geometrically finite action to a geometrically finite action. -/
theorem IsGeometricallyFiniteAction.map (h : IsGeometricallyFiniteAction G Y) (φ : G ≃* H)
    (e : Y ≃ₜ Z) (he : ∀ (g : G) (y : Y), e (g • y) = φ g • e y) :
    IsGeometricallyFiniteAction H Z where
  compactSpace := have := h.compactSpace; e.compactSpace
  metrizableSpace := have := h.metrizableSpace; e.symm.isEmbedding.metrizableSpace
  three_le_card := ENat.card_congr e.toEquiv ▸ h.three_le_card
  continuousConstSMul :=
    have := h.continuousConstSMul
    let f : Y →ₑ[φ] Z := ⟨e, he⟩
    e.symm.isInducing.continuousConstSMul φ.symm fun {c z} ↦
      map_smulₛₗ (f.inverse' e.symm φ.apply_symm_apply e.left_inv e.right_inv) c z
  isConvergenceAction :=
    let f : Y →ₑ[φ] Z := ⟨e, he⟩
    h.isConvergenceAction.of_mulActionHom φ.symm.injective
      (f.inverse' e.symm φ.apply_symm_apply e.left_inv e.right_inv) e.symm.continuous
      e.symm.injective
  isConicalPoint_or_isBoundedParabolicPoint := e.surjective.forall.2 fun y ↦ by
    rw [isConicalPoint_congr φ.surjective e he, isBoundedParabolicPoint_congr φ e he]
    exact h.isConicalPoint_or_isBoundedParabolicPoint y

/-- Geometric finiteness is invariant under homeomorphisms that are equivariant along an
isomorphism of the acting groups. -/
theorem isGeometricallyFiniteAction_congr (φ : G ≃* H) (e : Y ≃ₜ Z)
    (he : ∀ (g : G) (y : Y), e (g • y) = φ g • e y) :
    IsGeometricallyFiniteAction G Y ↔ IsGeometricallyFiniteAction H Z :=
  let f : Y →ₑ[φ] Z := ⟨e, he⟩
  ⟨fun h ↦ h.map φ e he, fun h ↦ h.map φ.symm e.symm
    (map_smulₛₗ (f.inverse' e.symm φ.apply_symm_apply e.left_inv e.right_inv))⟩

end Transfer

/-- The set of peripheral subgroups of an action by homeomorphisms is closed under conjugation. -/
@[simp]
theorem conj_smul_mem_peripheralSubgroups_iff [ContinuousConstSMul G Y] (g : G) {P : Subgroup G} :
    MulAut.conj g • P ∈ peripheralSubgroups G Y ↔ P ∈ peripheralSubgroups G Y := by
  rw [← map_conj_eq_conj_smul, ← MulEquiv.toMonoidHom_eq_coe]
  exact map_mem_peripheralSubgroups_iff (MulAut.conj g) (Homeomorph.smul g) fun k y ↦ by
    simp [mul_smul]

/-- An action is not geometrically finite if the whole group is collapsing for a pair `(p, p)`. -/
theorem IsCollapsing.not_isGeometricallyFiniteAction {p : Y}
    (hp : IsCollapsing (univ : Set G) p p) : ¬ IsGeometricallyFiniteAction G Y := by
  intro h
  have := h.compactSpace
  have := h.metrizableSpace
  have : Nontrivial Y := (ENat.one_lt_card_iff_nontrivial Y).1
    (Nat.one_lt_ofNat.trans_le h.three_le_card)
  obtain ⟨y, hy⟩ := exists_ne p
  -- A point `y ≠ p` is not conical, and its stabilizer is finite.
  refine (h.isConicalPoint_or_isBoundedParabolicPoint y).elim
    (hp.not_isConicalPoint h.three_le_card) fun hb ↦ ?_
  have hfin := hp.finite_setOf_smul_mem isCompact_singleton (notMem_singleton_iff.2 hy.symm) y
  have hstab : (stabilizer G y : Set G) = {g | g • y ∈ ({y} : Set Y)} :=
    Set.ext fun g ↦ by simp [mem_stabilizer_iff]
  exact hb.isParabolicPoint.infinite_stabilizer (hstab ▸ hfin)

/-- A group with a geometrically finite action is infinite. -/
theorem IsGeometricallyFiniteAction.infinite (h : IsGeometricallyFiniteAction G Y) :
    Infinite G := by
  refine not_finite_iff_infinite.1 fun _ ↦ ?_
  obtain ⟨t, -⟩ := (nonempty_distinctTriples_iff (G := G)).2 h.three_le_card
  exact ((toFinite univ).isCollapsing (t 0) (t 0)).not_isGeometricallyFiniteAction h

/-- In a geometrically finite action, a parabolic point is not fixed by the whole group. -/
theorem IsGeometricallyFiniteAction.stabilizer_ne_top (h : IsGeometricallyFiniteAction G Y) {p : Y}
    (hp : IsParabolicPoint G p) : stabilizer G p ≠ ⊤ := fun htop ↦ by
  refine IsCollapsing.not_isGeometricallyFiniteAction (p := p) ?_ h
  have := isCollapsing_stabilizer_iff.2 hp.properlyDiscontinuousSMul
  rwa [htop, Subgroup.coe_top] at this

/-- The whole group is not a peripheral subgroup of a geometrically finite action. -/
theorem IsGeometricallyFiniteAction.top_notMem_peripheralSubgroups
    (h : IsGeometricallyFiniteAction G Y) : ⊤ ∉ peripheralSubgroups G Y :=
  fun ⟨_, hp, htop⟩ ↦ h.stabilizer_ne_top hp.isParabolicPoint htop

end TauCeti
