/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homeomorph.Congr
public import TauCeti.Topology.Homotopy.AmbientIsotopyConj
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

/-!
# Transport of ambient mapping classes along a homeomorphism

A homeomorphism `e : X ≃ₜ Y` transports ambient isotopies of `X` to ambient isotopies of `Y`
(`TauCeti.AmbientIsotopy.transport`), so conjugation by `e` carries `Homeo₀(X)` onto `Homeo₀(Y)`
(`TauCeti.map_homeoCongr_ambientIsotopicToIdSubgroup`) and induces an isomorphism
`Mod^±(X) ≃* Mod^±(Y)`, `[f] ↦ [e f e⁻¹]` (`TauCeti.AmbientMappingClassGroup.congr`). It is
functorial in `e` and compatible with the comparison map to the topological mapping class group
(`TauCeti.AmbientMappingClassGroup.toMappingClassGroupFull_congr`).

## Main definitions

* `TauCeti.AmbientMappingClassGroup.congr e`: the isomorphism `Mod^±(X) ≃* Mod^±(Y)` induced by
  `e : X ≃ₜ Y`.

## Main results

* `TauCeti.homeoCongr_mem_ambientIsotopicToIdSubgroup_iff`,
  `TauCeti.map_homeoCongr_ambientIsotopicToIdSubgroup`: conjugation by `e` preserves `Homeo₀`.
* `TauCeti.AmbientMappingClassGroup.congr_mk`, `congr_refl`, `congr_trans`, `congr_symm`.
* `TauCeti.AmbientMappingClassGroup.toMappingClassGroupFull_congr`: compatibility with
  `TauCeti.MappingClassGroupFull.congr`.
-/

public section

noncomputable section

namespace TauCeti

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Conjugating the final homeomorphism of an ambient isotopy by `e : X ≃ₜ Y` gives the final
homeomorphism of the transported ambient isotopy. -/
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

/-- Conjugation by a homeomorphism `e : X ≃ₜ Y` carries `Homeo₀(X)` onto `Homeo₀(Y)`. -/
theorem map_homeoCongr_ambientIsotopicToIdSubgroup (e : X ≃ₜ Y) :
    (ambientIsotopicToIdSubgroup X).map (Homeomorph.homeoCongr e : (X ≃ₜ X) →* (Y ≃ₜ Y)) =
      ambientIsotopicToIdSubgroup Y := by
  ext f
  rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, Homeomorph.homeoCongr_symm]
  exact homeoCongr_mem_ambientIsotopicToIdSubgroup_iff e.symm

namespace AmbientMappingClassGroup

/-- A homeomorphism `e : X ≃ₜ Y` induces an isomorphism of ambient mapping class groups,
`[f] ↦ [e ∘ f ∘ e⁻¹]`. -/
def congr (e : X ≃ₜ Y) : AmbientMappingClassGroup X ≃* AmbientMappingClassGroup Y :=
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

/-- Transport of ambient mapping classes is compatible with the comparison map to topological
mapping classes. -/
theorem toMappingClassGroupFull_congr (e : X ≃ₜ Y) (a : AmbientMappingClassGroup X) :
    toMappingClassGroupFull Y (congr e a) =
      MappingClassGroupFull.congr e (toMappingClassGroupFull X a) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  simp

end AmbientMappingClassGroup

end TauCeti
