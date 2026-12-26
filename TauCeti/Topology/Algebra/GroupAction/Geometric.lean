/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.Algebra.GroupAction.Cocompact.Basic

/-!
# Cobounded, metrically proper and geometric actions

An action on a pseudometric space is cobounded if the translates of a bounded set cover the
space. It is metrically proper if only finitely many acting elements move a bounded set to
meet itself. A geometric action is an isometric, metrically proper and cobounded action on
a nonempty space.

On proper pseudometric spaces, metric properness agrees with proper discontinuity, and for
a continuous group action coboundedness agrees with compactness of the orbit space.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory* (2018), §5.6.
-/

public section

open Set Metric Bornology

namespace TauCeti

variable (G X : Type*) [SMul G X] [PseudoMetricSpace X]

/-- An action is cobounded if the translates of a bounded subset cover the space. -/
@[to_additive IsCoboundedAddAction /-- An additive action is cobounded if the translates of a
bounded subset cover the space. -/]
def IsCoboundedAction : Prop :=
  ∃ B : Set X, IsBounded B ∧ ∀ x : X, ∃ g : G, ∃ b ∈ B, g • b = x

/-- An action is metrically proper if a bounded set meets only finitely many of its translates,
counted by the elements of the acting type. -/
@[to_additive IsMetricallyProperAddAction /-- An additive action is metrically proper if a
bounded set meets only finitely many of its translates, counted by acting elements. -/]
def IsMetricallyProperAction : Prop :=
  ∀ B : Set X, IsBounded B → {g : G | ((g • ·) '' B ∩ B).Nonempty}.Finite

/-- A geometric action is isometric, metrically proper and cobounded, on a nonempty space. -/
@[to_additive IsGeometricAddAction /-- A geometric additive action is isometric, metrically
proper and cobounded, on a nonempty space. -/]
def IsGeometricAction : Prop :=
  Nonempty X ∧ IsIsometricSMul G X ∧ IsMetricallyProperAction G X ∧ IsCoboundedAction G X

/-- Coboundedness is equivalent to the existence of a bounded set whose translates cover
the space. -/
@[to_additive isCoboundedAddAction_def /-- Coboundedness of an additive action is equivalent to
the existence of a bounded set whose translates cover the space. -/]
theorem isCoboundedAction_def : IsCoboundedAction G X ↔
    ∃ B : Set X, IsBounded B ∧ ∀ x : X, ∃ g : G, ∃ b ∈ B, g • b = x := Iff.rfl

/-- Metric properness is equivalent to finiteness of the elements translating a bounded set
to meet itself. -/
@[to_additive isMetricallyProperAddAction_def /-- Metric properness of an additive action is
equivalent to finiteness of the elements translating a bounded set to meet itself. -/]
theorem isMetricallyProperAction_def : IsMetricallyProperAction G X ↔
    ∀ B : Set X, IsBounded B → {g : G | ((g • ·) '' B ∩ B).Nonempty}.Finite := Iff.rfl

/-- Characterization of geometric actions on arbitrary pseudometric spaces. -/
@[to_additive isGeometricAddAction_def /-- Characterization of geometric additive actions on
arbitrary pseudometric spaces. -/]
theorem isGeometricAction_def : IsGeometricAction G X ↔
    Nonempty X ∧ IsIsometricSMul G X ∧ IsMetricallyProperAction G X ∧ IsCoboundedAction G X :=
  Iff.rfl

variable {G X}

/-- The underlying space of a geometric action is nonempty. -/
@[to_additive /-- The underlying space of a geometric additive
action is nonempty. -/]
theorem IsGeometricAction.nonempty (h : IsGeometricAction G X) : Nonempty X := h.1

/-- A geometric action acts by isometries. -/
@[to_additive /-- A geometric additive action acts by
isometries. -/]
theorem IsGeometricAction.isIsometricSMul (h : IsGeometricAction G X) : IsIsometricSMul G X :=
  h.2.1

/-- A geometric action is metrically proper. -/
@[to_additive IsGeometricAddAction.isMetricallyProperAddAction /-- A geometric additive action
is metrically proper. -/]
theorem IsGeometricAction.isMetricallyProperAction (h : IsGeometricAction G X) :
    IsMetricallyProperAction G X := h.2.2.1

/-- A geometric action is cobounded. -/
@[to_additive IsGeometricAddAction.isCoboundedAddAction /-- A geometric additive action is
cobounded. -/]
theorem IsGeometricAction.isCoboundedAction (h : IsGeometricAction G X) : IsCoboundedAction G X :=
  h.2.2.2

/-- For a metrically proper action, only finitely many elements translate a bounded set to meet
itself. -/
@[to_additive /-- For a metrically
proper additive action, only finitely many elements translate a bounded set to meet itself. -/]
theorem IsMetricallyProperAction.finite_image_inter_nonempty (h : IsMetricallyProperAction G X)
    {B : Set X} (hB : IsBounded B) : {g : G | ((g • ·) '' B ∩ B).Nonempty}.Finite := h B hB

/-- For any chosen centre, the translates of a sufficiently large closed ball cover the space
if and only if the action is cobounded. -/
@[to_additive isCoboundedAddAction_iff_exists_closedBall /-- For any chosen centre, the
translates of a sufficiently large closed ball cover the space if and only if the additive
action is cobounded. -/]
theorem isCoboundedAction_iff_exists_closedBall (x₀ : X) :
    IsCoboundedAction G X ↔ ∃ r : ℝ, ∀ x : X, ∃ g : G, ∃ b ∈ closedBall x₀ r, g • b = x := by
  constructor
  · rintro ⟨B, hB, hcover⟩
    obtain ⟨r, hr⟩ := hB.subset_closedBall x₀
    refine ⟨r, fun x ↦ ?_⟩
    obtain ⟨g, b, hb, hgb⟩ := hcover x
    exact ⟨g, b, hr hb, hgb⟩
  · rintro ⟨r, hr⟩
    exact ⟨closedBall x₀ r, isBounded_closedBall, hr⟩

/-- A cocompact action on a pseudometric space is cobounded. -/
@[to_additive IsCocompactAddAction.isCoboundedAddAction /-- A cocompact additive action on a
pseudometric space is cobounded. -/]
theorem IsCocompactAction.isCoboundedAction (h : IsCocompactAction G X) :
    IsCoboundedAction G X := by
  obtain ⟨K, hK, hcover⟩ := (isCocompactAction_def G X).1 h
  exact ⟨K, hK.isBounded, hcover⟩

/-- On a proper pseudometric space, coboundedness is equivalent to cocompactness. -/
@[to_additive isCoboundedAddAction_iff_isCocompactAddAction /-- On a proper pseudometric space,
coboundedness of an additive action is equivalent to cocompactness. -/]
theorem isCoboundedAction_iff_isCocompactAction [ProperSpace X] :
    IsCoboundedAction G X ↔ IsCocompactAction G X := by
  refine ⟨?_, IsCocompactAction.isCoboundedAction⟩
  rw [isCocompactAction_def]
  rintro ⟨B, hB, hcover⟩
  refine ⟨closure B, hB.isCompact_closure, fun x ↦ ?_⟩
  obtain ⟨g, b, hb, hgb⟩ := hcover x
  exact ⟨g, b, subset_closure hb, hgb⟩

/-- A metrically proper action is properly discontinuous. -/
@[to_additive /-- A metrically proper
additive action is properly discontinuous. -/]
theorem IsMetricallyProperAction.properlyDiscontinuousSMul (h : IsMetricallyProperAction G X) :
    ProperlyDiscontinuousSMul G X where
  finite_disjoint_inter_image {K L} hK hL := by
    apply (h (K ∪ L) (hK.isBounded.union hL.isBounded)).subset
    intro g hg
    exact hg.mono (inter_subset_inter (image_mono subset_union_left) subset_union_right)

/-- A metrically proper action has finite point stabilizers. -/
@[to_additive /-- A metrically proper additive action has finite point stabilizers. -/]
theorem IsMetricallyProperAction.finite_stabilizer' (h : IsMetricallyProperAction G X) (x : X) :
    {g : G | g • x = x}.Finite := by
  let := h.properlyDiscontinuousSMul
  exact ProperlyDiscontinuousSMul.finite_stabilizer' G x

/-- The stabilizer subgroup of a point under a metrically proper group action is finite. -/
@[to_additive /-- The stabilizer subgroup of a point under a metrically proper additive group
action is finite. -/]
theorem IsMetricallyProperAction.finite_stabilizer {H : Type*} [Group H] [MulAction H X]
    (h : IsMetricallyProperAction H X) (x : X) : (MulAction.stabilizer H x : Set H).Finite :=
  h.finite_stabilizer' x

/-- On a proper pseudometric space, an action is metrically proper if and only if it is properly
discontinuous. -/
@[to_additive isMetricallyProperAddAction_iff_properlyDiscontinuousVAdd /-- On a proper
pseudometric space, an additive action is metrically proper if and only if it is properly
discontinuous. -/]
theorem isMetricallyProperAction_iff_properlyDiscontinuousSMul [ProperSpace X] :
    IsMetricallyProperAction G X ↔ ProperlyDiscontinuousSMul G X := by
  refine ⟨IsMetricallyProperAction.properlyDiscontinuousSMul, fun h B hB ↦ ?_⟩
  exact (h.finite_disjoint_inter_image hB.isCompact_closure hB.isCompact_closure).subset
    fun _ hg ↦ hg.mono (inter_subset_inter (image_mono subset_closure) subset_closure)

/-- A group action by homeomorphisms on a proper pseudometric space is cobounded if and only if
its orbit space is compact. -/
@[to_additive isCoboundedAddAction_iff_compactSpace_orbitRelQuotient /-- An additive group
action by homeomorphisms on a proper pseudometric space is cobounded if and only if its orbit
space is compact. -/]
theorem isCoboundedAction_iff_compactSpace_orbitRelQuotient {G X : Type*} [Group G]
    [PseudoMetricSpace X] [ProperSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    IsCoboundedAction G X ↔ CompactSpace (MulAction.orbitRel.Quotient G X) := by
  exact isCoboundedAction_iff_isCocompactAction.trans
    isCocompactAction_iff_compactSpace_orbitRelQuotient

/-- On a nonempty proper pseudometric space, an isometric action is geometric exactly when
it is properly discontinuous and cocompact. -/
@[to_additive isGeometricAddAction_iff /-- On a nonempty proper pseudometric
space, an isometric additive action is geometric exactly when it is properly discontinuous
and cocompact. -/]
theorem isGeometricAction_iff [ProperSpace X] [Nonempty X] [IsIsometricSMul G X] :
    IsGeometricAction G X ↔ ProperlyDiscontinuousSMul G X ∧ IsCocompactAction G X := by
  rw [IsGeometricAction, isMetricallyProperAction_iff_properlyDiscontinuousSMul,
    isCoboundedAction_iff_isCocompactAction]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

/-- An isometric group action on a nonempty proper pseudometric space is geometric if and only
if it is properly discontinuous and its orbit space is compact. -/
@[to_additive isGeometricAddAction_iff_compactSpace_orbitRelQuotient /-- An isometric additive
group action on a nonempty proper pseudometric space is geometric if and only if it is properly
discontinuous and its orbit space is compact. -/]
theorem isGeometricAction_iff_compactSpace_orbitRelQuotient {G X : Type*} [Group G]
    [PseudoMetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X] [IsIsometricSMul G X] :
    IsGeometricAction G X ↔
      ProperlyDiscontinuousSMul G X ∧ CompactSpace (MulAction.orbitRel.Quotient G X) := by
  rw [isGeometricAction_iff, isCocompactAction_iff_compactSpace_orbitRelQuotient]

end TauCeti
