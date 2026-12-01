/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.GroupAction
public import TauCeti.Topology.Circle.Degree

/-!
# Ambient mapping classes of the circle

An ambient isotopy `Φ` of the unit circle moves every loop `γ` through loops `Φ_s ∘ γ`, so the
final homeomorphism of `Φ` preserves the degree of every loop
(`TauCeti.AmbientIsotopy.degree_map_final`). The *degree* of a homeomorphism `f` of the circle is
the degree of the loop `f ∘ expLoop` (`Circle.homeomorphDegree`); it is `1` on `Homeo₀(S¹)`
(`Circle.homeomorphDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup`), and `-1` on complex
conjugation, the inversion `z ↦ z⁻¹` (`Circle.homeomorphDegree_inv`). So the reflection is not
ambient isotopic to the identity and `Mod^±(S¹)` is nontrivial
(`Circle.nontrivial_ambientMappingClassGroup`), while every rotation is
(`Circle.smul_mem_ambientIsotopicToIdSubgroup`, the circle being path connected).

## Main definitions

* `Circle.homeomorphDegree`: the degree of a self-homeomorphism of the circle.

## Main results

* `TauCeti.AmbientIsotopy.degree_map_final`: ambient isotopies preserve the degree of loops.
* `Circle.homeomorphDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup`: elements of `Homeo₀(S¹)`
  have degree `1`.
* `Circle.inv_notMem_ambientIsotopicToIdSubgroup`: the reflection `z ↦ z⁻¹` is not in
  `Homeo₀(S¹)`.
* `Circle.smul_mem_ambientIsotopicToIdSubgroup`: every rotation is in `Homeo₀(S¹)`.
* `Circle.nontrivial_ambientMappingClassGroup`: `Mod^±(S¹)` is nontrivial.
-/

public section

open scoped unitInterval
open TauCeti

/-- **Ambient isotopies preserve the degree of loops.** The final map of an ambient isotopy of the
circle carries every loop to a loop of the same degree, since `Φ_s ∘ γ` is a homotopy through
loops. -/
theorem TauCeti.AmbientIsotopy.degree_map_final (Φ : AmbientIsotopy Circle) {x : Circle}
    (γ : Path x x) : Circle.degree (γ.map Φ.final.continuous) = Circle.degree γ :=
  (Circle.degree_eq_of_homotopy γ (γ.map Φ.final.continuous)
    ⟨fun p ↦ Φ.toContinuousMap (p.1, γ p.2), by fun_prop⟩
    (fun t ↦ Φ.map_zero_left (γ t)) (fun _ ↦ by simp [AmbientIsotopy.final_apply])
    (fun s ↦ by simp)).symm

namespace Circle

/-- The degree of a self-homeomorphism `f` of the circle: the degree of the loop `f ∘ expLoop`,
the image of the loop running once counterclockwise around the circle. -/
noncomputable def homeomorphDegree (f : Circle ≃ₜ Circle) : ℤ :=
  degree (expLoop.map f.continuous)

theorem homeomorphDegree_def (f : Circle ≃ₜ Circle) :
    homeomorphDegree f = degree (expLoop.map f.continuous) :=
  (rfl)

/-- The identity has degree `1`. -/
@[simp]
theorem homeomorphDegree_refl : homeomorphDegree (Homeomorph.refl Circle) = 1 :=
  (degree_congr _ expLoop fun _ ↦ rfl).trans degree_expLoop

/-- **Homeomorphisms ambient isotopic to the identity have degree `1`.** -/
theorem homeomorphDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup {f : Circle ≃ₜ Circle}
    (hf : f ∈ ambientIsotopicToIdSubgroup Circle) : homeomorphDegree f = 1 := by
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
  rw [homeomorphDegree_def, ← degree_expLoop, ← Φ.degree_map_final expLoop]
  exact degree_congr _ _ fun _ ↦ by simp [AmbientIsotopy.finalHomeomorph_apply]

/-- **The reflection has degree `-1`.** Inversion `z ↦ z⁻¹`, complex conjugation on the unit
circle, runs `expLoop` once clockwise. -/
@[simp]
theorem homeomorphDegree_inv : homeomorphDegree (Homeomorph.inv Circle) = -1 := by
  rw [homeomorphDegree_def]
  exact (degree_congr _ expLoop.inv fun _ ↦ rfl).trans (by rw [degree_inv, degree_expLoop])

/-- **The reflection is not ambient isotopic to the identity.** -/
theorem inv_notMem_ambientIsotopicToIdSubgroup :
    Homeomorph.inv Circle ∉ ambientIsotopicToIdSubgroup Circle := fun h ↦ by
  have := homeomorphDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup h
  rw [homeomorphDegree_inv] at this
  exact absurd this (by decide)

/-- **Every rotation is ambient isotopic to the identity**, the circle being path connected. -/
theorem smul_mem_ambientIsotopicToIdSubgroup (z : Circle) :
    (Homeomorph.smul z : Circle ≃ₜ Circle) ∈ ambientIsotopicToIdSubgroup Circle :=
  smul_mem_ambientIsotopicToIdSubgroup_of_pathConnectedSpace z

/-- **`Mod^±(S¹)` is nontrivial**: the class of the reflection is not the identity. -/
theorem mk_inv_ne_one :
    (QuotientGroup.mk (Homeomorph.inv Circle) : AmbientMappingClassGroup Circle) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff]
  exact inv_notMem_ambientIsotopicToIdSubgroup

/-- **`Mod^±(S¹)` is nontrivial.** -/
theorem nontrivial_ambientMappingClassGroup : Nontrivial (AmbientMappingClassGroup Circle) :=
  ⟨⟨_, 1, mk_inv_ne_one⟩⟩

end Circle
