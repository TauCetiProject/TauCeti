/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.Topology.Homeomorph.PreservingSet
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Ambient mapping classes relative to a fixed subset

Homeomorphisms fixing a subset pointwise are quotiented by ambient isotopies fixing
that subset at every time. The forgetful homomorphism sends a relative class to the
ordinary ambient class of the same homeomorphism.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Endpoints of ambient isotopies that fix the subset pointwise throughout. -/
def ambientIsotopicToIdFixing (B : Set X) : Subgroup (X ≃ₜ X) where
  carrier := {f | ∃ Φ : AmbientIsotopy X, Φ.finalHomeomorph = f ∧
    ∀ t, EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id B}
  one_mem' := ⟨AmbientIsotopy.refl X, AmbientIsotopy.finalHomeomorph_refl,
    fun t x _ ↦ AmbientIsotopy.refl_apply (t, x)⟩
  mul_mem' := by
    rintro f g ⟨Φ, hΦ, hΦB⟩ ⟨Ψ, hΨ, hΨB⟩
    refine ⟨Ψ.trans Φ, ?_, fun t x hx ↦ ?_⟩
    · rw [AmbientIsotopy.finalHomeomorph_trans, hΦ, hΨ]
      ext x
      simp only [Homeomorph.trans_apply, Homeomorph.mul_apply]
    · simp only [AmbientIsotopy.trans_apply, hΨB t hx, id_eq, hΦB t hx]
  inv_mem' := by
    rintro f ⟨Φ, hΦ, hΦB⟩
    refine ⟨Φ.symm, ?_, fun t x hx ↦ Φ.symm_apply_eq_self_iff.mpr (hΦB t hx)⟩
    rw [AmbientIsotopy.finalHomeomorph_symm, hΦ]
    ext x
    exact (Homeomorph.inv_apply f x).symm

/-- Relative isotopy to the identity requires pointwise fixation at every time. -/
@[simp]
theorem mem_ambientIsotopicToIdFixing {B : Set X} {f : X ≃ₜ X} :
    f ∈ ambientIsotopicToIdFixing B ↔
      ∃ Φ : AmbientIsotopy X, Φ.finalHomeomorph = f ∧
        ∀ t, EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id B :=
  Iff.rfl

/-- Conjugating by a homeomorphism preserving the subset preserves relative isotopy to the
identity. -/
theorem homeomorphPreservingSet_le_normalizer_ambientIsotopicToIdFixing (B : Set X) :
    homeomorphPreservingSet B ≤ Subgroup.normalizer (ambientIsotopicToIdFixing B) := by
  rw [Subgroup.le_normalizer_iff]
  intro g hg f hf
  obtain ⟨Φ, hΦ, hfix⟩ := mem_ambientIsotopicToIdFixing.mp hf
  refine mem_ambientIsotopicToIdFixing.mpr ⟨Φ.conj g, by rw [Φ.finalHomeomorph_conj, hΦ], ?_⟩
  intro t x hx
  have hpre := Set.ext_iff.mp
    (preimage_eq_of_mem_homeomorphPreservingSet (⟨g, hg⟩ : homeomorphPreservingSet B)⁻¹) x
  simp only [Subgroup.coe_inv, mem_preimage, Homeomorph.inv_apply] at hpre
  simp only [AmbientIsotopy.conj_apply, hfix t (hpre.mpr hx), id_eq, Homeomorph.apply_symm_apply]

/-- Endpoints of isotopies fixing the subset, viewed in its pointwise fixing subgroup. -/
def ambientIsotopicToIdFixingSubgroup (B : Set X) :
    Subgroup (fixingSubgroup (X ≃ₜ X) B) :=
  (ambientIsotopicToIdFixing B).subgroupOf (fixingSubgroup (X ≃ₜ X) B)

/-- A homeomorphism fixing the subset represents the relative identity class exactly when
it is the endpoint of an isotopy fixing the subset throughout. -/
@[simp]
theorem mem_ambientIsotopicToIdFixingSubgroup {B : Set X}
    {f : fixingSubgroup (X ≃ₜ X) B} :
    f ∈ ambientIsotopicToIdFixingSubgroup B ↔
      ∃ Φ : AmbientIsotopy X, Φ.finalHomeomorph = f.val ∧
        ∀ t, EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id B :=
  mem_ambientIsotopicToIdFixing

instance {B : Set X} : (ambientIsotopicToIdFixingSubgroup B).Normal := by
  apply Subgroup.normal_subgroupOf_of_le_normalizer
  apply le_trans _ (homeomorphPreservingSet_le_normalizer_ambientIsotopicToIdFixing B)
  intro g hg
  apply mem_homeomorphPreservingSet.mpr
  exact EqOn.image_eq_self (by
    simpa only [mem_fixingSubgroup_iff, Homeomorph.smul_def, EqOn, id_eq] using hg)

/-- Ambient mapping classes fixing a subset pointwise, with isotopies relative to it. -/
abbrev AmbientMappingClassGroupFixing (B : Set X) :=
  fixingSubgroup (X ≃ₜ X) B ⧸ ambientIsotopicToIdFixingSubgroup B

namespace AmbientMappingClassGroupFixing

/-- Forget the requirement that a homeomorphism and its isotopy fix the subset. -/
noncomputable def toAmbientMappingClassGroup (B : Set X) :
    AmbientMappingClassGroupFixing B →* AmbientMappingClassGroup X :=
  QuotientGroup.map _ _ (fixingSubgroup (X ≃ₜ X) B).subtype fun _ hf ↦ by
    obtain ⟨Φ, hΦ, -⟩ := mem_ambientIsotopicToIdFixingSubgroup.mp hf
    exact mem_ambientIsotopicToIdSubgroup.mpr ⟨Φ, hΦ⟩

/-- Forgetting the fixed subset leaves the representative unchanged. -/
@[simp]
theorem toAmbientMappingClassGroup_mk {B : Set X} (f : fixingSubgroup (X ≃ₜ X) B) :
    toAmbientMappingClassGroup B (QuotientGroup.mk f) = QuotientGroup.mk f.val :=
  QuotientGroup.map_mk _ _ _ _ _

end AmbientMappingClassGroupFixing

end TauCeti
