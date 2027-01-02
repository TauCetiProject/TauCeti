/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.FinitePunctures
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Fixing

/-!
# Removing finite punctures from relative ambient mapping classes

Let the marked points of a compact Hausdorff space have connected punctured neighbourhoods.
Restriction to their complement identifies mapping classes of marked homeomorphisms fixing
a disjoint subset with mapping classes of the complement relative to the same subset.
In particular, a relative isotopy on the complement extends while fixing both the marked
points and the specified subset pointwise.
-/

public noncomputable section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- Endpoints of ambient isotopies fixing every mark and the specified subset throughout. -/
def ambientIsotopicToIdMarkedFixingSubgroup (P : Set X) (C : Set (Pᶜ : Set X)) :
    Subgroup (markedHomeomorphFixingSubgroup P C) :=
  (ambientIsotopicToIdFixing (P ∪ Subtype.val '' C)).comap
    ((homeomorphPreservingSet P).subtype.comp (markedHomeomorphFixingSubgroup P C).subtype)

/-- The marked relative identity class consists of endpoints of ambient isotopies fixing both
the marks and the specified subset pointwise at every time. -/
@[simp]
theorem mem_ambientIsotopicToIdMarkedFixingSubgroup_iff {C : Set (Pᶜ : Set X)}
    (f : markedHomeomorphFixingSubgroup P C) :
    f ∈ ambientIsotopicToIdMarkedFixingSubgroup P C ↔
      ∃ Ψ : AmbientIsotopy X, Ψ.finalHomeomorph = f.val.val ∧
        ∀ t, EqOn (fun x ↦ Ψ.toContinuousMap (t, x)) id (P ∪ Subtype.val '' C) :=
  mem_ambientIsotopicToIdFixing

instance {C : Set (Pᶜ : Set X)} : (ambientIsotopicToIdMarkedFixingSubgroup P C).Normal := by
  rw [ambientIsotopicToIdMarkedFixingSubgroup, ← Subgroup.normalizer_eq_top_iff, eq_top_iff]
  intro g _
  apply Subgroup.le_normalizer_comap
  apply Subgroup.mem_comap.mpr
  apply homeomorphPreservingSet_le_normalizer_ambientIsotopicToIdFixing
  have hfix := mem_markedHomeomorphFixingSubgroup_iff.mp g.prop
  rw [MonoidHom.comp_apply, Subgroup.subtype_apply, Subgroup.subtype_apply,
    mem_homeomorphPreservingSet, image_union, mem_homeomorphPreservingSet.mp g.val.prop,
    hfix.image_eq_self]

/-- Classes of marked homeomorphisms fixing the given subset of the complement, modulo
ambient isotopies fixing the marks and the subset pointwise throughout. -/
abbrev MarkedAmbientMappingClassGroupFixing (P : Set X) (C : Set (Pᶜ : Set X)) :=
  markedHomeomorphFixingSubgroup P C ⧸ ambientIsotopicToIdMarkedFixingSubgroup P C

variable [CompactSpace X] [T2Space X]

private theorem ambientIsotopicToIdMarkedFixingSubgroup_eq_comap (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) (C : Set (Pᶜ : Set X)) :
    ambientIsotopicToIdMarkedFixingSubgroup P C =
      (ambientIsotopicToIdFixingSubgroup C).comap (restrictComplHomeomorphFixing P C) := by
  ext f
  rw [mem_ambientIsotopicToIdMarkedFixingSubgroup_iff, Subgroup.mem_comap,
    mem_ambientIsotopicToIdFixingSubgroup, restrictComplHomeomorphFixing_val]
  symm
  exact exists_ambientIsotopy_restrictComplHomeomorph_iff hP hloc f.val C

/-- Removing the marks identifies the relative mapping classes of the compact space with the
relative mapping classes of its punctured complement. -/
def restrictComplMappingClassFixingEquiv (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    (C : Set (Pᶜ : Set X)) :
    MarkedAmbientMappingClassGroupFixing P C ≃* AmbientMappingClassGroupFixing C := by
  have heq : ⇑(restrictComplHomeomorphEquiv hP hloc) = ⇑(restrictComplHomeomorph P) :=
    funext (restrictComplHomeomorphEquiv_apply hP hloc)
  have he : Function.Bijective (restrictComplHomeomorph P) :=
    heq ▸ (restrictComplHomeomorphEquiv hP hloc).bijective
  have hbij := restrictComplHomeomorphFixing_bijective C he
  let e := MulEquiv.ofBijective (restrictComplHomeomorphFixing P C) hbij
  apply QuotientGroup.congr _ _ e
  rw [ambientIsotopicToIdMarkedFixingSubgroup_eq_comap hP hloc C]
  exact Subgroup.map_comap_eq_self_of_surjective hbij.surjective _

/-- On representatives, the relative mapping class equivalence restricts the homeomorphism. -/
@[simp]
theorem restrictComplMappingClassFixingEquiv_mk (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) {C : Set (Pᶜ : Set X)}
    (f : markedHomeomorphFixingSubgroup P C) :
    restrictComplMappingClassFixingEquiv hP hloc C (QuotientGroup.mk f) =
      QuotientGroup.mk (restrictComplHomeomorphFixing P C f) := by
  unfold restrictComplMappingClassFixingEquiv
  exact QuotientGroup.congr_mk _ _ _ _ f

end TauCeti
