/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Compact
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

/-!
# Ambient and topological mapping classes of compact manifolds

Every ambient isotopy is an isotopy, so `Homeo₀(X)`, the final homeomorphisms of ambient isotopies,
lies in the subgroup of homeomorphisms isotopic to the identity, and the identity of `X ≃ₜ X`
induces a surjective homomorphism `Mod^±(X) → MappingClassGroupFull X`
(`TauCeti.AmbientMappingClassGroup.toMappingClassGroupFull_surjective`). For a compact connected
Hausdorff space charted on a finite-dimensional real normed space, every isotopy of a homeomorphism
is ambient (`TauCeti.isotopic_iff_ambientIsotopic`), so the two subgroups agree
(`TauCeti.ambientIsotopicToIdSubgroup_eq_isotopicToIdSubgroup`) and the homomorphism is an
isomorphism (`TauCeti.ambientMappingClassGroupMulEquiv`). This applies to closed surfaces and to
the circle.

## Main definitions

* `TauCeti.ambientMappingClassGroupMulEquiv`: `Mod^±(X) ≃* MappingClassGroupFull X` for a compact
  connected Hausdorff manifold without boundary.

## Main results

* `TauCeti.ambientIsotopicToIdSubgroup_le_isotopicToIdSubgroup`: `Homeo₀(X)` consists of
  homeomorphisms isotopic to the identity.
* `TauCeti.AmbientMappingClassGroup.toMappingClassGroupFull_surjective`: every mapping class is
  the image of an ambient mapping class.
* `TauCeti.ambientIsotopicToIdSubgroup_eq_isotopicToIdSubgroup`: for a compact connected Hausdorff
  manifold, isotopy to the identity is ambient.
* `TauCeti.AmbientMappingClassGroup.toMappingClassGroupFull_bijective`: the comparison map is
  bijective.
-/

public section

noncomputable section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The final homeomorphism of an ambient isotopy is isotopic to the identity. -/
theorem ambientIsotopicToIdSubgroup_le_isotopicToIdSubgroup :
    ambientIsotopicToIdSubgroup X ≤ isotopicToIdSubgroup X := by
  intro f hf
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
  exact finalHomeomorph_mem_isotopicToIdSubgroup Φ

/-- Every topological mapping class is the class of an ambient mapping class. -/
theorem AmbientMappingClassGroup.toMappingClassGroupFull_surjective :
    Function.Surjective (AmbientMappingClassGroup.toMappingClassGroupFull X) := fun c ↦ by
  obtain ⟨f, rfl⟩ := MappingClassGroupFull.mk_surjective c
  exact ⟨QuotientGroup.mk f, AmbientMappingClassGroup.toMappingClassGroupFull_mk f⟩

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [CompactSpace X] [T2Space X] [ConnectedSpace X]

include E

/-- **Isotopy to the identity is ambient on a compact connected manifold.** If `X` is a compact
connected Hausdorff space charted on a finite-dimensional real normed space `E`, a homeomorphism
isotopic to the identity is the final homeomorphism of an ambient isotopy. -/
theorem isotopicToIdSubgroup_le_ambientIsotopicToIdSubgroup :
    isotopicToIdSubgroup X ≤ ambientIsotopicToIdSubgroup X := fun f hf ↦ by
  have hiso : Isotopic ((Homeomorph.refl X : X ≃ₜ X) : C(X, X)) (f : C(X, X)) := by
    simpa using (mem_isotopicToIdSubgroup.1 hf).symm
  obtain ⟨Φ, hΦ⟩ := ambientIsotopic_def.1 ((isotopic_iff_ambientIsotopic (E := E) _ _).1 hiso)
  exact mem_ambientIsotopicToIdSubgroup.2 ⟨Φ, Homeomorph.ext fun x ↦ by
    simpa [AmbientIsotopy.finalHomeomorph_apply] using DFunLike.congr_fun hΦ x⟩

/-- On a compact connected Hausdorff manifold, `Homeo₀(X)` is the subgroup of homeomorphisms
isotopic to the identity. -/
theorem ambientIsotopicToIdSubgroup_eq_isotopicToIdSubgroup :
    ambientIsotopicToIdSubgroup X = isotopicToIdSubgroup X :=
  le_antisymm ambientIsotopicToIdSubgroup_le_isotopicToIdSubgroup
    (isotopicToIdSubgroup_le_ambientIsotopicToIdSubgroup E)

/-- On a compact connected Hausdorff manifold, the comparison map from ambient mapping classes to
topological mapping classes is bijective. -/
theorem AmbientMappingClassGroup.toMappingClassGroupFull_bijective :
    Function.Bijective (AmbientMappingClassGroup.toMappingClassGroupFull X) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha ↦ ?_, toMappingClassGroupFull_surjective⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  rw [toMappingClassGroupFull_mk, ← MonoidHom.mem_ker, MappingClassGroupFull.ker_mk] at ha
  exact (QuotientGroup.eq_one_iff f).2 (isotopicToIdSubgroup_le_ambientIsotopicToIdSubgroup E ha)

/-- **`Mod^±(X) ≃* MappingClassGroupFull X`** for a compact connected Hausdorff space `X` charted
on a finite-dimensional real normed space `E`: ambient isotopy classes of homeomorphisms are
isotopy classes. -/
def ambientMappingClassGroupMulEquiv :
    AmbientMappingClassGroup X ≃* MappingClassGroupFull X :=
  MulEquiv.ofBijective _ (AmbientMappingClassGroup.toMappingClassGroupFull_bijective (X := X) E)

@[simp]
theorem ambientMappingClassGroupMulEquiv_mk (f : X ≃ₜ X) :
    ambientMappingClassGroupMulEquiv E (QuotientGroup.mk f) = MappingClassGroupFull.mk X f :=
  AmbientMappingClassGroup.toMappingClassGroupFull_mk f

end TauCeti
