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

end TauCeti
