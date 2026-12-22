/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
public import TauCeti.Topology.Homeomorph.PreservingSet

/-!
# The complement-isotopy subgroup of a marked set

An ambient homeomorphism preserving the marked set belongs to this normal subgroup
when its restriction to the complement is ambient isotopic to the identity.
Restriction to the complement descends to an injective homomorphism
`restrictComplAmbientMappingClassHom` from marked mapping classes to the ambient mapping class
group of the complement.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- The normal subgroup of marked homeomorphisms that restrict to the identity ambient
isotopy class of the complement. -/
noncomputable def ambientIsotopicToIdRelSubgroup (P : Set X) :
    Subgroup (homeomorphPreservingSet P) :=
  (ambientIsotopicToIdSubgroup (Pᶜ : Set X)).comap (restrictComplHomeomorph P)

instance ambientIsotopicToIdRelSubgroup.normal : (ambientIsotopicToIdRelSubgroup P).Normal := by
  unfold ambientIsotopicToIdRelSubgroup
  infer_instance

/-- Membership records that the restriction is ambient isotopic to the identity. -/
theorem mem_ambientIsotopicToIdRelSubgroup {e : homeomorphPreservingSet P} :
    e ∈ ambientIsotopicToIdRelSubgroup P ↔
      restrictComplHomeomorph P e ∈ ambientIsotopicToIdSubgroup (Pᶜ : Set X) :=
  Iff.rfl

/-- Restriction to the complement of a marked set descends to ambient isotopy classes. -/
noncomputable def restrictComplAmbientMappingClassHom (P : Set X) :
    (homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P) →*
      AmbientMappingClassGroup (Pᶜ : Set X) :=
  QuotientGroup.map _ _ (restrictComplHomeomorph P) (by
    intro e he
    rw [Subgroup.mem_comap]
    exact mem_ambientIsotopicToIdRelSubgroup.mp he)

/-- The quotient restriction sends a marked homeomorphism class to its restriction class. -/
@[simp]
theorem restrictComplAmbientMappingClassHom_mk (e : homeomorphPreservingSet P) :
    restrictComplAmbientMappingClassHom P (QuotientGroup.mk e) =
      QuotientGroup.mk (restrictComplHomeomorph P e) := by
  rw [restrictComplAmbientMappingClassHom, QuotientGroup.map_mk]

/-- Restriction is injective on mapping classes relative to the marks: the relative subgroup
is exactly the preimage of the ambient isotopy subgroup of the complement. -/
theorem restrictComplAmbientMappingClassHom_injective (P : Set X) :
    Function.Injective (restrictComplAmbientMappingClassHom P) :=
  (QuotientGroup.map_injective_iff _ _ _ _).mpr fun _ he ↦
    mem_ambientIsotopicToIdRelSubgroup.mpr he

end TauCeti
