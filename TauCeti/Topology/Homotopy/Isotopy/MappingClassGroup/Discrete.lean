/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Finite.Perm

/-!
# Ambient mapping classes of a discrete space

In a discrete space every point stays put along an ambient isotopy, because the track
`t ↦ Φ (t, x)` of a point is a continuous map from the connected unit interval to a discrete
space. Hence only the identity is ambient isotopic to the identity, and the ambient mapping class
group of a discrete space is its group of homeomorphisms, the permutations of the points. For the
two-point space the swap is not isotopic to the identity, and the group has two elements; for a
one-point space it is trivial.

## Main results

* `TauCeti.AmbientIsotopy.apply_eq_of_discreteTopology`: an ambient isotopy of a discrete space
  fixes every point at all times.
* `TauCeti.ambientIsotopicToIdSubgroup_eq_bot`: only the identity is ambient isotopic to the
  identity in a discrete space.
* `TauCeti.ambientMappingClassGroupEquivOfDiscreteTopology`: the ambient mapping class group of a
  discrete space is its homeomorphism group.
* `TauCeti.natCard_ambientMappingClassGroup_bool`: the two-point space has two mapping classes.
-/

public section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- An ambient isotopy of a discrete space fixes every point at all times: the track of a point is
a continuous map from the connected unit interval to a discrete space. -/
theorem AmbientIsotopy.apply_eq_of_discreteTopology (Φ : AmbientIsotopy X) (t : unitInterval)
    (x : X) : Φ.toContinuousMap (t, x) = x := by
  have hc : Continuous fun s : unitInterval ↦ Φ.toContinuousMap (s, x) := by fun_prop
  exact (hc.isConst_of_preconnectedSpace t 0).trans (Φ.map_zero_left x)

/-- In a discrete space the only homeomorphism ambient isotopic to the identity is the
identity. -/
theorem ambientIsotopicToIdSubgroup_eq_bot : ambientIsotopicToIdSubgroup X = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun f hf ↦ ?_
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
  ext x
  rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
  exact Φ.apply_eq_of_discreteTopology 1 x

variable (X) in
/-- The ambient mapping class group of a discrete space is its homeomorphism group. -/
noncomputable def ambientMappingClassGroupEquivOfDiscreteTopology :
    AmbientMappingClassGroup X ≃* (X ≃ₜ X) :=
  (QuotientGroup.quotientMulEquivOfEq ambientIsotopicToIdSubgroup_eq_bot).trans
    QuotientGroup.quotientBot

/-- The equivalence sends the class of a homeomorphism to the homeomorphism. -/
@[simp]
theorem ambientMappingClassGroupEquivOfDiscreteTopology_mk (f : X ≃ₜ X) :
    ambientMappingClassGroupEquivOfDiscreteTopology X (QuotientGroup.mk f) = f := by
  rw [ambientMappingClassGroupEquivOfDiscreteTopology, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- The ambient mapping class group of a discrete space is the group of permutations of its
points. -/
noncomputable def ambientMappingClassGroupEquivPermOfDiscreteTopology :
    AmbientMappingClassGroup X ≃ Equiv.Perm X :=
  (ambientMappingClassGroupEquivOfDiscreteTopology X).toEquiv.trans
    { toFun := Homeomorph.toEquiv
      invFun := Equiv.toHomeomorphOfDiscrete
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **The two-point space has two mapping classes**: the identity and the swap, which is not
ambient isotopic to the identity. -/
theorem natCard_ambientMappingClassGroup_bool : Nat.card (AmbientMappingClassGroup Bool) = 2 := by
  rw [Nat.card_congr ambientMappingClassGroupEquivPermOfDiscreteTopology, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_bool]
  rfl

/-- A one-point space has one mapping class. -/
theorem natCard_ambientMappingClassGroup_unit : Nat.card (AmbientMappingClassGroup Unit) = 1 := by
  rw [Nat.card_congr ambientMappingClassGroupEquivPermOfDiscreteTopology, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_unit]
  rfl

end TauCeti
