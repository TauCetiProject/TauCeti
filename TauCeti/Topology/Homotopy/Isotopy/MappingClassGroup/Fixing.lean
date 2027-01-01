/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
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
def ambientIsotopicToIdFixingSubgroup (B : Set X) :
    Subgroup (fixingSubgroup (X ≃ₜ X) B) where
  carrier := {f | ∃ Φ : AmbientIsotopy X, Φ.finalHomeomorph = f.val ∧
    ∀ t, EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id B}
  one_mem' := ⟨AmbientIsotopy.refl X, AmbientIsotopy.finalHomeomorph_refl,
    fun t x _ ↦ AmbientIsotopy.refl_apply (t, x)⟩
  mul_mem' := by
    rintro f g ⟨Φ, hΦ, hΦB⟩ ⟨Ψ, hΨ, hΨB⟩
    refine ⟨Ψ.trans Φ, ?_, fun t x hx ↦ ?_⟩
    · rw [AmbientIsotopy.finalHomeomorph_trans, hΦ, hΨ]
      ext x
      simp only [Homeomorph.trans_apply, Subgroup.coe_mul, Homeomorph.mul_apply]
    · simp only [AmbientIsotopy.trans_apply, hΨB t hx, id_eq, hΦB t hx]
  inv_mem' := by
    rintro f ⟨Φ, hΦ, hΦB⟩
    refine ⟨Φ.symm, ?_, fun t x hx ↦ Φ.symm_apply_eq_self_iff.mpr (hΦB t hx)⟩
    rw [AmbientIsotopy.finalHomeomorph_symm, hΦ]
    ext x
    simp only [Subgroup.coe_inv, Homeomorph.inv_apply]

/-- Relative isotopy to the identity requires pointwise fixation at every time. -/
@[simp]
theorem mem_ambientIsotopicToIdFixingSubgroup {B : Set X}
    {f : fixingSubgroup (X ≃ₜ X) B} :
    f ∈ ambientIsotopicToIdFixingSubgroup B ↔
      ∃ Φ : AmbientIsotopy X, Φ.finalHomeomorph = f.val ∧
        ∀ t, EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id B :=
  Iff.rfl

instance {B : Set X} : (ambientIsotopicToIdFixingSubgroup B).Normal where
  conj_mem f hf g := by
    obtain ⟨Φ, hΦ, hΦB⟩ := mem_ambientIsotopicToIdFixingSubgroup.mp hf
    refine mem_ambientIsotopicToIdFixingSubgroup.mpr ⟨Φ.conj g.val, ?_, fun t x hx ↦ ?_⟩
    · rw [Φ.finalHomeomorph_conj, hΦ]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    · have hg := (mem_fixingSubgroup_iff (X ≃ₜ X)).mp g.prop x hx
      rw [Homeomorph.smul_def] at hg
      have hginv : g.val.symm x = x := g.val.symm_apply_eq.mpr hg.symm
      simp only [AmbientIsotopy.conj_apply, hginv, hΦB t hx, id_eq]
      exact hg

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
