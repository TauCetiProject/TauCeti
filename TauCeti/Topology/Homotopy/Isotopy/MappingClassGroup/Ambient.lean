/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup

import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# The group of ambient isotopy classes of homeomorphisms

An ambient isotopy is a continuous family whose level-preserving total map is a
homeomorphism. Its endpoint lies in a normal subgroup of all self-homeomorphisms.
-/

public section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Homeomorphisms joined to the identity by an ambient isotopy. -/
noncomputable def ambientIsotopicToIdSubgroup (X : Type*) [TopologicalSpace X] :
    Subgroup (X ≃ₜ X) where
  carrier := Set.range (AmbientIsotopy.finalHomeomorph (Y := X))
  one_mem' := ⟨AmbientIsotopy.refl X, AmbientIsotopy.finalHomeomorph_refl⟩
  mul_mem' := by
    rintro _ _ ⟨Φ, rfl⟩ ⟨Ψ, rfl⟩
    exact ⟨Ψ.trans Φ, AmbientIsotopy.finalHomeomorph_trans Ψ Φ⟩
  inv_mem' := by
    rintro _ ⟨Φ, rfl⟩
    exact ⟨Φ.symm, Φ.finalHomeomorph_symm⟩

@[simp]
theorem mem_ambientIsotopicToIdSubgroup {f : X ≃ₜ X} :
    f ∈ ambientIsotopicToIdSubgroup X ↔ ∃ Φ : AmbientIsotopy X, Φ.finalHomeomorph = f :=
  Iff.rfl

instance ambientIsotopicToIdSubgroup.normal : (ambientIsotopicToIdSubgroup X).Normal where
  conj_mem f hf g := by
    obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
    exact mem_ambientIsotopicToIdSubgroup.2 ⟨Φ.conj g, Φ.finalHomeomorph_conj g⟩

/-- The final homeomorphism of an ambient isotopy is isotopic to the identity. -/
theorem ambientIsotopicToIdSubgroup_le_isotopicToIdSubgroup :
    ambientIsotopicToIdSubgroup X ≤ isotopicToIdSubgroup X := by
  intro f hf
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
  exact finalHomeomorph_mem_isotopicToIdSubgroup Φ

/-- The self-homeomorphisms of a space modulo ambient isotopy. -/
abbrev AmbientMappingClassGroup (X : Type*) [TopologicalSpace X] :=
  (X ≃ₜ X) ⧸ ambientIsotopicToIdSubgroup X

namespace AmbientMappingClassGroup

/-- Every ambient isotopy is an isotopy, so ambient mapping classes map to topological mapping
classes of the same homeomorphism. -/
noncomputable def toMappingClassGroupFull (X : Type*) [TopologicalSpace X] :
    AmbientMappingClassGroup X →* MappingClassGroupFull X :=
  QuotientGroup.lift _ (MappingClassGroupFull.mk X) fun f hf ↦ by
    obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.mp hf
    exact MappingClassGroupFull.mk_finalHomeomorph_eq_one Φ

/-- An ambient mapping class maps to the ordinary isotopy class of the same homeomorphism. -/
@[simp]
theorem toMappingClassGroupFull_mk (f : X ≃ₜ X) :
    toMappingClassGroupFull X (QuotientGroup.mk f) = MappingClassGroupFull.mk X f := by
  rw [toMappingClassGroupFull, QuotientGroup.lift_mk']

/-- Every topological mapping class is the class of an ambient mapping class. -/
theorem toMappingClassGroupFull_surjective : Function.Surjective (toMappingClassGroupFull X) :=
  fun c ↦ by
    obtain ⟨f, rfl⟩ := MappingClassGroupFull.mk_surjective c
    exact ⟨QuotientGroup.mk f, toMappingClassGroupFull_mk f⟩

end AmbientMappingClassGroup

end TauCeti
