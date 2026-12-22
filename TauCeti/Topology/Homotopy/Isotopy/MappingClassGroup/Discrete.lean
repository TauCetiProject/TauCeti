/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
public import TauCeti.Topology.Homeomorph.Discrete
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Finite.Perm

/-!
# Ambient mapping classes of a discrete space

In a totally disconnected space, for instance a discrete space, every point stays put along an
ambient isotopy, because the track `t ↦ Φ (t, x)` of a point is a continuous map from the
connected unit interval, so its range is a single point. Hence only the identity is ambient
isotopic to the identity, and the ambient mapping class group of a totally disconnected space is
its group of homeomorphisms. For a discrete space these are the permutations of the points
(`Homeomorph.mulEquivPermOfDiscreteTopology`). A finite discrete space with `n` points therefore
has `n!` mapping classes: for the two-point space the swap is not isotopic to the identity, and
the group has two elements; for a one-point space it is trivial.

## Main results

* `TauCeti.AmbientIsotopy.apply_eq_of_totallyDisconnectedSpace`: an ambient isotopy of a totally
  disconnected space fixes every point at all times.
* `TauCeti.ambientIsotopicToIdSubgroup_eq_bot_of_totallyDisconnectedSpace`: only the identity is
  ambient isotopic to the identity in a totally disconnected space.
* `TauCeti.ambientMappingClassGroupEquivOfTotallyDisconnectedSpace`: the ambient mapping class
  group of a totally disconnected space is its homeomorphism group.
* `TauCeti.ambientMappingClassGroupEquivPermOfDiscreteTopology`: the ambient mapping class group
  of a discrete space is its permutation group.
* `TauCeti.natCard_ambientMappingClassGroup_of_discreteTopology`: a finite discrete space with
  `n` points has `n!` mapping classes.
* `TauCeti.natCard_ambientMappingClassGroup_bool`: the two-point space has two mapping classes.
-/

public section

namespace TauCeti

section TotallyDisconnectedSpace

variable {X : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X]

/-- An ambient isotopy of a totally disconnected space fixes every point at all times: the track
of a point is a continuous map from the connected unit interval, so its range is preconnected and
hence a single point. -/
@[simp]
theorem AmbientIsotopy.apply_eq_of_totallyDisconnectedSpace (Φ : AmbientIsotopy X)
    (t : unitInterval) (x : X) : Φ.toContinuousMap (t, x) = x := by
  have hc : Continuous fun s : unitInterval ↦ Φ.toContinuousMap (s, x) := by fun_prop
  exact ((isPreconnected_range hc).subsingleton ⟨t, rfl⟩ ⟨0, rfl⟩).trans (Φ.map_zero_left x)

/-- In a totally disconnected space the only homeomorphism ambient isotopic to the identity is the
identity. -/
theorem ambientIsotopicToIdSubgroup_eq_bot_of_totallyDisconnectedSpace :
    ambientIsotopicToIdSubgroup X = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun f hf ↦ ?_
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
  ext x
  rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
  exact Φ.apply_eq_of_totallyDisconnectedSpace 1 x

variable (X) in
/-- The ambient mapping class group of a totally disconnected space is its homeomorphism
group. -/
noncomputable def ambientMappingClassGroupEquivOfTotallyDisconnectedSpace :
    AmbientMappingClassGroup X ≃* (X ≃ₜ X) :=
  (QuotientGroup.quotientMulEquivOfEq
    ambientIsotopicToIdSubgroup_eq_bot_of_totallyDisconnectedSpace).trans QuotientGroup.quotientBot

/-- The equivalence sends the class of a homeomorphism to the homeomorphism. -/
@[simp]
theorem ambientMappingClassGroupEquivOfTotallyDisconnectedSpace_mk (f : X ≃ₜ X) :
    ambientMappingClassGroupEquivOfTotallyDisconnectedSpace X (QuotientGroup.mk f) = f := by
  rw [ambientMappingClassGroupEquivOfTotallyDisconnectedSpace, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact (QuotientGroup.quotientBot_apply _).trans (QuotientGroup.kerLift_mk _ f)

/-- The inverse equivalence sends a homeomorphism to its class. -/
@[simp]
theorem ambientMappingClassGroupEquivOfTotallyDisconnectedSpace_symm_apply (f : X ≃ₜ X) :
    (ambientMappingClassGroupEquivOfTotallyDisconnectedSpace X).symm f = QuotientGroup.mk f :=
  (MulEquiv.symm_apply_eq _).2 (ambientMappingClassGroupEquivOfTotallyDisconnectedSpace_mk f).symm

end TotallyDisconnectedSpace

section DiscreteTopology

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

variable (X) in
/-- The ambient mapping class group of a discrete space is the group of permutations of its
points. -/
noncomputable def ambientMappingClassGroupEquivPermOfDiscreteTopology :
    AmbientMappingClassGroup X ≃* Equiv.Perm X :=
  (ambientMappingClassGroupEquivOfTotallyDisconnectedSpace X).trans
    (Homeomorph.mulEquivPermOfDiscreteTopology X)

/-- The equivalence sends the class of a homeomorphism to its underlying permutation. -/
@[simp]
theorem ambientMappingClassGroupEquivPermOfDiscreteTopology_mk (f : X ≃ₜ X) :
    ambientMappingClassGroupEquivPermOfDiscreteTopology X (QuotientGroup.mk f) = f.toEquiv := by
  rw [ambientMappingClassGroupEquivPermOfDiscreteTopology, MulEquiv.trans_apply,
    ambientMappingClassGroupEquivOfTotallyDisconnectedSpace_mk,
    Homeomorph.mulEquivPermOfDiscreteTopology_apply]

/-- The inverse equivalence sends a permutation to the class of the corresponding
homeomorphism. -/
@[simp]
theorem ambientMappingClassGroupEquivPermOfDiscreteTopology_symm_apply (e : Equiv.Perm X) :
    (ambientMappingClassGroupEquivPermOfDiscreteTopology X).symm e =
      QuotientGroup.mk e.toHomeomorphOfDiscrete := by
  rw [ambientMappingClassGroupEquivPermOfDiscreteTopology, MulEquiv.symm_trans_apply,
    Homeomorph.mulEquivPermOfDiscreteTopology_symm_apply,
    ambientMappingClassGroupEquivOfTotallyDisconnectedSpace_symm_apply]

/-- **A finite discrete space with `n` points has `n!` mapping classes.** -/
theorem natCard_ambientMappingClassGroup_of_discreteTopology [Finite X] :
    Nat.card (AmbientMappingClassGroup X) = (Nat.card X).factorial := by
  rw [Nat.card_congr (ambientMappingClassGroupEquivPermOfDiscreteTopology X).toEquiv,
    Nat.card_perm]

/-- **The two-point space has two mapping classes**: the identity and the swap, which is not
ambient isotopic to the identity. -/
theorem natCard_ambientMappingClassGroup_bool : Nat.card (AmbientMappingClassGroup Bool) = 2 := by
  rw [natCard_ambientMappingClassGroup_of_discreteTopology, Nat.card_eq_fintype_card,
    Fintype.card_bool, Nat.factorial_two]

/-- A one-point space has one mapping class. -/
theorem natCard_ambientMappingClassGroup_unit : Nat.card (AmbientMappingClassGroup Unit) = 1 := by
  rw [natCard_ambientMappingClassGroup_of_discreteTopology, Nat.card_eq_fintype_card,
    Fintype.card_unit, Nat.factorial_one]

end DiscreteTopology

end TauCeti
