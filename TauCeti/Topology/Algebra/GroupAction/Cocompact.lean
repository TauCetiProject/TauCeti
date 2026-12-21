/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Cocompact actions

An action on a topological space is cocompact if the translates of a compact set cover
that space. For group actions this implies compactness of the orbit space. The converse
holds for actions by homeomorphisms on weakly locally compact spaces.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory* (2018), §5.6.
-/

public section

open Set

namespace TauCeti

variable (G X : Type*) [TopologicalSpace X] [SMul G X]

/-- An action is cocompact if the translates of a compact subset cover the space. -/
@[to_additive IsCocompactAddAction /-- An additive action is cocompact if the translates of a
compact subset cover the space. -/]
def IsCocompactAction : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ k ∈ K, g • k = x

/-- Cocompactness is equivalent to the existence of a compact set whose translates cover the
space. -/
@[to_additive isCocompactAddAction_def /-- Cocompactness of an additive action is equivalent to
the existence of a compact set whose translates cover the space. -/]
theorem isCocompactAction_def : IsCocompactAction G X ↔
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ k ∈ K, g • k = x := Iff.rfl

variable {H Y : Type*} [Group H] [TopologicalSpace Y] [MulAction H Y]

/-- A cocompact group action has compact orbit space. -/
@[to_additive /-- A cocompact additive group action has compact orbit space. -/]
theorem IsCocompactAction.compactSpace_orbitRelQuotient (h : IsCocompactAction H Y) :
    CompactSpace (MulAction.orbitRel.Quotient H Y) := by
  obtain ⟨K, hK, hcover⟩ := h
  refine MulAction.compactSpace_orbitRelQuotient_of_isCompact hK fun x ↦ ?_
  obtain ⟨g, k, hk, rfl⟩ := hcover x
  exact ⟨g⁻¹, by simpa using hk⟩

/-- For an action by homeomorphisms on a weakly locally compact space, cocompactness is
equivalent to compactness of the orbit space. -/
@[to_additive isCocompactAddAction_iff_compactSpace_orbitRelQuotient /-- For an additive action
by homeomorphisms on a weakly locally compact space, cocompactness is equivalent to compactness
of the orbit space. -/]
theorem isCocompactAction_iff_compactSpace_orbitRelQuotient {H Y : Type*} [Group H]
    [TopologicalSpace Y] [MulAction H Y] [ContinuousConstSMul H Y] [WeaklyLocallyCompactSpace Y] :
    IsCocompactAction H Y ↔ CompactSpace (MulAction.orbitRel.Quotient H Y) := by
  refine ⟨IsCocompactAction.compactSpace_orbitRelQuotient, fun h ↦ ?_⟩
  obtain ⟨K, hK, hcover⟩ := MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact.1 h
  refine ⟨K, hK, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := hcover x
  exact ⟨g⁻¹, g • x, hg, inv_smul_smul g x⟩

end TauCeti
