/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.FinitePunctures
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Fixing
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.Homotopy.Isotopy.Restrict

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

/-- Homeomorphisms preserving the marks and fixing a specified subset of the complement. -/
def markedHomeomorphFixingSubgroup (P : Set X) (C : Set (Pᶜ : Set X)) :
    Subgroup (homeomorphPreservingSet P) :=
  (fixingSubgroup ((Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) C).comap (restrictComplHomeomorph P)

/-- Fixing a subset of the complement is equivalent to fixing its image in the ambient space. -/
theorem mem_markedHomeomorphFixingSubgroup_iff {C : Set (Pᶜ : Set X)}
    {f : homeomorphPreservingSet P} :
    f ∈ markedHomeomorphFixingSubgroup P C ↔ EqOn f.val id (Subtype.val '' C) := by
  rw [markedHomeomorphFixingSubgroup, Subgroup.mem_comap, mem_fixingSubgroup_iff]
  constructor
  · rintro hf _ ⟨x, hx, rfl⟩
    simpa only [Homeomorph.smul_def, coe_restrictComplHomeomorph_apply, id_eq] using
      congrArg Subtype.val (hf x hx)
  · intro hf x hx
    apply Subtype.ext
    rw [Homeomorph.smul_def, coe_restrictComplHomeomorph_apply]
    exact hf (mem_image_of_mem _ hx)

/-- Restrict a marked homeomorphism fixing the specified subset to the punctured space. -/
def restrictComplHomeomorphFixing (P : Set X) (C : Set (Pᶜ : Set X)) :
    markedHomeomorphFixingSubgroup P C →*
      fixingSubgroup ((Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) C :=
  (restrictComplHomeomorph P).subgroupComap _

/-- Restriction relative to a fixed subset acts by the usual puncture restriction. -/
@[simp]
theorem restrictComplHomeomorphFixing_val {C : Set (Pᶜ : Set X)}
    (f : markedHomeomorphFixingSubgroup P C) :
    (restrictComplHomeomorphFixing P C f).val = restrictComplHomeomorph P f.val :=
  (rfl)

/-- Endpoints of ambient isotopies fixing every mark and the specified subset throughout. -/
def ambientIsotopicToIdMarkedFixingSubgroup (P : Set X) (C : Set (Pᶜ : Set X)) :
    Subgroup (markedHomeomorphFixingSubgroup P C) :=
  ((ambientIsotopicToIdFixingSubgroup (P ∪ Subtype.val '' C)).map
    (fixingSubgroup (X ≃ₜ X) (P ∪ Subtype.val '' C)).subtype).comap
      ((homeomorphPreservingSet P).subtype.comp (markedHomeomorphFixingSubgroup P C).subtype)

/-- The marked relative identity class consists of endpoints of ambient isotopies fixing both
the marks and the specified subset pointwise at every time. -/
theorem mem_ambientIsotopicToIdMarkedFixingSubgroup_iff {C : Set (Pᶜ : Set X)}
    (f : markedHomeomorphFixingSubgroup P C) :
    f ∈ ambientIsotopicToIdMarkedFixingSubgroup P C ↔
      ∃ Ψ : AmbientIsotopy X, Ψ.finalHomeomorph = f.val.val ∧
        ∀ t, EqOn (fun x ↦ Ψ.toContinuousMap (t, x)) id (P ∪ Subtype.val '' C) := by
  rw [ambientIsotopicToIdMarkedFixingSubgroup, Subgroup.mem_comap, Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, hgf⟩
    change g.val = f.val.val at hgf
    rw [← hgf]
    exact mem_ambientIsotopicToIdFixingSubgroup.mp hg
  · rintro ⟨Ψ, hΨ, hfix⟩
    have hf : f.val.val ∈ fixingSubgroup (X ≃ₜ X) (P ∪ Subtype.val '' C) := by
      rw [mem_fixingSubgroup_iff]
      intro x hx
      simpa only [Homeomorph.smul_def, ← hΨ, AmbientIsotopy.finalHomeomorph_apply,
        AmbientIsotopy.final_apply, id_eq] using hfix 1 hx
    exact ⟨⟨f.val.val, hf⟩, mem_ambientIsotopicToIdFixingSubgroup.mpr ⟨Ψ, hΨ, hfix⟩, rfl⟩

instance {C : Set (Pᶜ : Set X)} : (ambientIsotopicToIdMarkedFixingSubgroup P C).Normal where
  conj_mem f hf g := by
    obtain ⟨Ψ, hΨ, hfix⟩ := (mem_ambientIsotopicToIdMarkedFixingSubgroup_iff f).mp hf
    refine (mem_ambientIsotopicToIdMarkedFixingSubgroup_iff _).mpr
      ⟨Ψ.conj g.val.val, ?_, fun t x hx ↦ ?_⟩
    · rw [Ψ.finalHomeomorph_conj, hΨ]
      rfl
    · have hpre : g.val.val.symm x ∈ P ∪ Subtype.val '' C := by
        rcases hx with hx | hx
        · have hg := Set.ext_iff.mp (preimage_eq_of_mem_homeomorphPreservingSet (g⁻¹).val) x
          exact mem_union_left _ (hg.mpr hx)
        · have hg := mem_markedHomeomorphFixingSubgroup_iff.mp (g⁻¹).prop hx
          change g.val.val.symm x = x at hg
          rw [hg]
          exact mem_union_right _ hx
      simp only [AmbientIsotopy.conj_apply, hfix t hpre, id_eq, Homeomorph.apply_symm_apply]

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
  constructor
  · rintro ⟨Φ, hΦ, hΦC⟩
    obtain ⟨Ψ, ⟨hΨ, hΨP⟩, -⟩ := existsUnique_ambientIsotopy_extension hP hloc Φ
    refine ⟨Ψ, ?_, fun t x hx ↦ ?_⟩
    · refine (existsUnique_homeomorph_extension hP hloc Φ.finalHomeomorph).unique ?_ ?_
      · simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using hΨ 1
      · intro y
        rw [hΦ, coe_restrictComplHomeomorph_apply]
    · rcases hx with hx | ⟨y, hy, rfl⟩
      · exact hΨP t x hx
      · exact (hΨ t y).trans (congrArg Subtype.val (hΦC t hy))
  · rintro ⟨Ψ, hΨ, hfix⟩
    have hkeep (t : unitInterval) (x : X) : Ψ.toContinuousMap (t, x) ∈ Pᶜ ↔ x ∈ Pᶜ := by
      let g : homeomorphPreservingSet P := ⟨Ψ.homeomorph t,
        mem_homeomorphPreservingSet_of_apply_eq (σ := 1) fun p ↦ by
          simpa only [Equiv.Perm.one_apply, AmbientIsotopy.homeomorph_apply, id_eq] using
            hfix t (mem_union_left _ p.prop)⟩
      apply not_congr
      simpa only [g, mem_preimage, AmbientIsotopy.homeomorph_apply] using
        Set.ext_iff.mp (preimage_eq_of_mem_homeomorphPreservingSet g) x
    refine ⟨Ψ.restrict Pᶜ hkeep, ?_, fun t y hy ↦ ?_⟩
    · apply DFunLike.ext
      intro y
      apply Subtype.ext
      rw [coe_restrictComplHomeomorph_apply, ← hΨ]
      simp only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        AmbientIsotopy.coe_restrict_apply]
    · apply Subtype.ext
      simpa only [AmbientIsotopy.coe_restrict_apply, id_eq] using
        hfix t (mem_union_right _ (mem_image_of_mem _ hy))

/-- Removing the marks identifies the relative mapping classes of the compact space with the
relative mapping classes of its punctured complement. -/
def restrictComplMappingClassFixingEquiv (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    (C : Set (Pᶜ : Set X)) :
    MarkedAmbientMappingClassGroupFixing P C ≃* AmbientMappingClassGroupFixing C := by
  have heq : ⇑(restrictComplHomeomorphEquiv hP hloc) = ⇑(restrictComplHomeomorph P) :=
    funext (restrictComplHomeomorphEquiv_apply hP hloc)
  have he : Function.Bijective (restrictComplHomeomorph P) :=
    heq ▸ (restrictComplHomeomorphEquiv hP hloc).bijective
  have hbij : Function.Bijective (restrictComplHomeomorphFixing P C) :=
    ⟨MonoidHom.subgroupComap_injective _ _ he.injective,
      MonoidHom.subgroupComap_surjective _ _ he.surjective⟩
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
