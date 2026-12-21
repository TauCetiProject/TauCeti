/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Cobounded, metrically proper and geometric actions

An action on a pseudometric space is cobounded if the translates of a bounded set cover the
space. It is metrically proper if only finitely many translates of any bounded set meet that
set. A geometric action is an isometric, metrically proper and cobounded action on a nonempty
space.

On proper pseudometric spaces, metric properness agrees with proper discontinuity, and for
a continuous group action coboundedness agrees with compactness of the orbit space.

## References

* C. Druţu and M. Kapovich, *Geometric Group Theory* (2018), §5.6.
-/

public section

open Set Metric Bornology

namespace TauCeti

variable (G X : Type*) [SMul G X] [PseudoMetricSpace X]

/-- An action is cobounded if the translates of a bounded subset cover the space. -/
def IsCoboundedAction : Prop :=
  ∃ B : Set X, IsBounded B ∧ ∀ x : X, ∃ g : G, ∃ b ∈ B, g • b = x

/-- An action is metrically proper if a bounded set meets only finitely many of its translates,
counted by the elements of the acting type. -/
def IsMetricallyProperAction : Prop :=
  ∀ B : Set X, IsBounded B → {g : G | ((g • ·) '' B ∩ B).Nonempty}.Finite

/-- A geometric action is isometric, metrically proper and cobounded, on a nonempty space. -/
def IsGeometricAction : Prop :=
  Nonempty X ∧ IsIsometricSMul G X ∧ IsMetricallyProperAction G X ∧ IsCoboundedAction G X

variable {G X}

/-- For any chosen centre, the translates of a sufficiently large closed ball cover the space
if and only if the action is cobounded. -/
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

/-- On a proper space, coboundedness is equivalent to the existence of a compact set whose
translates cover the space. -/
theorem isCoboundedAction_iff_exists_isCompact [ProperSpace X] :
    IsCoboundedAction G X ↔ ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ k ∈ K, g • k = x := by
  constructor
  · rintro ⟨B, hB, hcover⟩
    refine ⟨closure B, hB.isCompact_closure, fun x ↦ ?_⟩
    obtain ⟨g, b, hb, hgb⟩ := hcover x
    exact ⟨g, b, subset_closure hb, hgb⟩
  · rintro ⟨K, hK, hcover⟩
    exact ⟨K, hK.isBounded, hcover⟩

/-- Metric properness implies proper discontinuity. Both compact sets are contained in their
bounded union. In particular, point stabilisers are finite by
`ProperlyDiscontinuousSMul.finite_stabilizer'`. -/
theorem IsMetricallyProperAction.properlyDiscontinuousSMul (h : IsMetricallyProperAction G X) :
    ProperlyDiscontinuousSMul G X where
  finite_disjoint_inter_image {K L} hK hL := by
    apply (h (K ∪ L) (hK.isBounded.union hL.isBounded)).subset
    intro g hg
    exact hg.mono (inter_subset_inter (image_mono subset_union_left) subset_union_right)

/-- On a proper pseudometric space, proper discontinuity implies metric properness, by taking
the compact closure of any bounded set. -/
theorem isMetricallyProperAction_iff_properlyDiscontinuousSMul [ProperSpace X] :
    IsMetricallyProperAction G X ↔ ProperlyDiscontinuousSMul G X := by
  refine ⟨IsMetricallyProperAction.properlyDiscontinuousSMul, fun h B hB ↦ ?_⟩
  exact (h.finite_disjoint_inter_image hB.isCompact_closure hB.isCompact_closure).subset
    fun _ hg ↦ hg.mono (inter_subset_inter (image_mono subset_closure) subset_closure)

/-- A group action by homeomorphisms on a proper pseudometric space is cobounded if and only if
its orbit space is compact. -/
theorem isCoboundedAction_iff_compactSpace_orbitRelQuotient (G X : Type*) [Group G]
    [PseudoMetricSpace X] [ProperSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    IsCoboundedAction G X ↔ CompactSpace (MulAction.orbitRel.Quotient G X) := by
  rw [isCoboundedAction_iff_exists_isCompact,
    MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact]
  constructor
  · rintro ⟨K, hK, hcover⟩
    refine ⟨K, hK, fun x ↦ ?_⟩
    obtain ⟨g, k, hk, rfl⟩ := hcover x
    exact ⟨g⁻¹, by simpa using hk⟩
  · rintro ⟨K, hK, hcover⟩
    refine ⟨K, hK, fun x ↦ ?_⟩
    obtain ⟨g, hg⟩ := hcover x
    exact ⟨g⁻¹, g • x, hg, inv_smul_smul g x⟩

/-- An isometric group action on a nonempty proper pseudometric space is geometric if and only
if it is properly discontinuous and its orbit space is compact. -/
theorem isGeometricAction_iff (G X : Type*) [Group G] [PseudoMetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction G X] [IsIsometricSMul G X] :
    IsGeometricAction G X ↔
      ProperlyDiscontinuousSMul G X ∧ CompactSpace (MulAction.orbitRel.Quotient G X) := by
  rw [IsGeometricAction, isMetricallyProperAction_iff_properlyDiscontinuousSMul,
    isCoboundedAction_iff_compactSpace_orbitRelQuotient]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

end TauCeti
