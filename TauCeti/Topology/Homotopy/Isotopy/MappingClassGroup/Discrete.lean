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
group of a discrete space is its group of homeomorphisms, the permutations of the points. A finite
discrete space with `n` points therefore has `n!` mapping classes: for the two-point space the swap
is not isotopic to the identity, and the group has two elements; for a one-point space it is
trivial.

## Main results

* `TauCeti.AmbientIsotopy.apply_eq_of_discreteTopology`: an ambient isotopy of a discrete space
  fixes every point at all times.
* `TauCeti.ambientIsotopicToIdSubgroup_eq_bot`: only the identity is ambient isotopic to the
  identity in a discrete space.
* `Homeomorph.mulEquivPermOfDiscreteTopology`: the homeomorphism group of a discrete space is its
  permutation group.
* `TauCeti.ambientMappingClassGroupEquivOfDiscreteTopology`: the ambient mapping class group of a
  discrete space is its homeomorphism group.
* `TauCeti.natCard_ambientMappingClassGroup_of_discreteTopology`: a finite discrete space with
  `n` points has `n!` mapping classes.
* `TauCeti.natCard_ambientMappingClassGroup_bool`: the two-point space has two mapping classes.
-/

public section

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

namespace Homeomorph

variable (X) in
/-- **The homeomorphism group of a discrete space is its permutation group**: every bijection of
a discrete space is a homeomorphism (`Equiv.toHomeomorphOfDiscrete`). -/
@[expose] def mulEquivPermOfDiscreteTopology : (X ≃ₜ X) ≃* Equiv.Perm X where
  toFun := Homeomorph.toEquiv
  invFun := Equiv.toHomeomorphOfDiscrete
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem mulEquivPermOfDiscreteTopology_apply (f : X ≃ₜ X) :
    mulEquivPermOfDiscreteTopology X f = f.toEquiv :=
  rfl

@[simp]
theorem mulEquivPermOfDiscreteTopology_symm_apply (e : Equiv.Perm X) :
    (mulEquivPermOfDiscreteTopology X).symm e = e.toHomeomorphOfDiscrete :=
  rfl

end Homeomorph

namespace TauCeti

/-- An ambient isotopy of a discrete space fixes every point at all times: the track of a point is
a continuous map from the connected unit interval to a discrete space. -/
@[simp]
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

/-- The inverse equivalence sends a homeomorphism to its class. -/
@[simp]
theorem ambientMappingClassGroupEquivOfDiscreteTopology_symm_apply (f : X ≃ₜ X) :
    (ambientMappingClassGroupEquivOfDiscreteTopology X).symm f = QuotientGroup.mk f :=
  (MulEquiv.symm_apply_eq _).2 (ambientMappingClassGroupEquivOfDiscreteTopology_mk f).symm

variable (X) in
/-- The ambient mapping class group of a discrete space is the group of permutations of its
points. -/
noncomputable def ambientMappingClassGroupEquivPermOfDiscreteTopology :
    AmbientMappingClassGroup X ≃* Equiv.Perm X :=
  (ambientMappingClassGroupEquivOfDiscreteTopology X).trans
    (Homeomorph.mulEquivPermOfDiscreteTopology X)

/-- The equivalence sends the class of a homeomorphism to its underlying permutation. -/
@[simp]
theorem ambientMappingClassGroupEquivPermOfDiscreteTopology_mk (f : X ≃ₜ X) :
    ambientMappingClassGroupEquivPermOfDiscreteTopology X (QuotientGroup.mk f) = f.toEquiv := by
  rw [ambientMappingClassGroupEquivPermOfDiscreteTopology, MulEquiv.trans_apply,
    ambientMappingClassGroupEquivOfDiscreteTopology_mk,
    Homeomorph.mulEquivPermOfDiscreteTopology_apply]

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

end TauCeti
