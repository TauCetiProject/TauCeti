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

A homeomorphism `e : X ≃ₜ Y` transports ambient isotopies of `X` to ambient isotopies of `Y`
(`TauCeti.AmbientIsotopy.transport`), so conjugation by `e` carries
`ambientIsotopicToIdSubgroup X` onto `ambientIsotopicToIdSubgroup Y`
(`TauCeti.map_homeoCongr_ambientIsotopicToIdSubgroup`) and induces an isomorphism
`AmbientMappingClassGroup X ≃* AmbientMappingClassGroup Y`, `[f] ↦ [e f e⁻¹]`
(`TauCeti.AmbientMappingClassGroup.congr`). It is
functorial in `e` and compatible with the comparison map to the topological mapping class group
(`TauCeti.AmbientMappingClassGroup.toMappingClassGroupFull_congr`). For a self-homeomorphism
`k` it is conjugation by the class of `k` (`TauCeti.AmbientMappingClassGroup.congr_self_apply`).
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

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Conjugation by a homeomorphism `e : X ≃ₜ Y` sends homeomorphisms ambient isotopic to the
identity on `X` to homeomorphisms ambient isotopic to the identity on `Y`. -/
theorem homeoCongr_mem_ambientIsotopicToIdSubgroup (e : X ≃ₜ Y) {f : X ≃ₜ X}
    (hf : f ∈ ambientIsotopicToIdSubgroup X) :
    Homeomorph.homeoCongr e f ∈ ambientIsotopicToIdSubgroup Y := by
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
  exact mem_ambientIsotopicToIdSubgroup.2 ⟨Φ.transport e, by
    rw [AmbientIsotopy.finalHomeomorph_transport]
    ext y
    simp⟩

/-- Conjugation by a homeomorphism `e : X ≃ₜ Y` preserves ambient isotopy to the identity. -/
theorem homeoCongr_mem_ambientIsotopicToIdSubgroup_iff (e : X ≃ₜ Y) {f : X ≃ₜ X} :
    Homeomorph.homeoCongr e f ∈ ambientIsotopicToIdSubgroup Y ↔
      f ∈ ambientIsotopicToIdSubgroup X := by
  refine ⟨fun h ↦ ?_, homeoCongr_mem_ambientIsotopicToIdSubgroup e⟩
  simpa [← Homeomorph.homeoCongr_symm] using homeoCongr_mem_ambientIsotopicToIdSubgroup e.symm h

/-- Conjugation by a homeomorphism `e : X ≃ₜ Y` carries `ambientIsotopicToIdSubgroup X` onto
`ambientIsotopicToIdSubgroup Y`. -/
theorem map_homeoCongr_ambientIsotopicToIdSubgroup (e : X ≃ₜ Y) :
    (ambientIsotopicToIdSubgroup X).map (Homeomorph.homeoCongr e : (X ≃ₜ X) →* (Y ≃ₜ Y)) =
      ambientIsotopicToIdSubgroup Y := by
  ext f
  rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, Homeomorph.homeoCongr_symm]
  exact homeoCongr_mem_ambientIsotopicToIdSubgroup_iff e.symm

namespace AmbientMappingClassGroup

/-- A homeomorphism `e : X ≃ₜ Y` induces an isomorphism of ambient mapping class groups,
`[f] ↦ [e ∘ f ∘ e⁻¹]`. -/
noncomputable def congr (e : X ≃ₜ Y) : AmbientMappingClassGroup X ≃* AmbientMappingClassGroup Y :=
  QuotientGroup.congr _ _ (Homeomorph.homeoCongr e) (map_homeoCongr_ambientIsotopicToIdSubgroup e)

/-- The induced isomorphism sends the class of `f` to the class of `e ∘ f ∘ e⁻¹`. -/
@[simp]
theorem congr_mk (e : X ≃ₜ Y) (f : X ≃ₜ X) :
    congr e (QuotientGroup.mk f) = QuotientGroup.mk (Homeomorph.homeoCongr e f) :=
  QuotientGroup.congr_mk _ _ _ _ _

/-- The isomorphism induced by the identity homeomorphism is the identity. -/
@[simp]
theorem congr_refl : congr (Homeomorph.refl X) = MulEquiv.refl (AmbientMappingClassGroup X) := by
  ext a
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  simp

/-- The isomorphism induced by a composite homeomorphism is the composite of the induced
isomorphisms. -/
@[simp]
theorem congr_trans (e : X ≃ₜ Y) (e' : Y ≃ₜ Z) :
    congr (e.trans e') = (congr e).trans (congr e') := by
  ext a
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  simp

/-- The isomorphism induced by `e.symm` is the inverse of the one induced by `e`. -/
@[simp]
theorem congr_symm (e : X ≃ₜ Y) : (congr e).symm = congr e.symm := by
  ext a
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  simp [MulEquiv.symm_apply_eq, ← Homeomorph.homeoCongr_symm]

/-- **Conjugation by a self-homeomorphism is inner on ambient mapping classes**: the isomorphism
induced by `k : X ≃ₜ X` is conjugation by the class of `k`. -/
theorem congr_self_apply (k : X ≃ₜ X) (a : AmbientMappingClassGroup X) :
    congr k a = (QuotientGroup.mk k : AmbientMappingClassGroup X) * a * (QuotientGroup.mk k)⁻¹ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  rw [congr_mk, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  congr 1
  ext x
  simp only [Homeomorph.homeoCongr_apply_apply, Homeomorph.mul_apply, Homeomorph.inv_apply]

/-- Transport of ambient mapping classes is compatible with the comparison map to topological
mapping classes. -/
theorem toMappingClassGroupFull_congr (e : X ≃ₜ Y) (a : AmbientMappingClassGroup X) :
    toMappingClassGroupFull Y (congr e a) =
      MappingClassGroupFull.congr e (toMappingClassGroupFull X a) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  simp

end AmbientMappingClassGroup

end TauCeti
