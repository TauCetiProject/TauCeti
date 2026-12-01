/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

/-!
# Ambient mapping classes of the circle

An ambient isotopy `Φ` of the unit circle is a homotopy from the identity to its final map
(`TauCeti.AmbientIsotopy.toHomotopy`), so every element of `Homeo₀(S¹)` has degree `1`
(`Circle.circleDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup`, by homotopy invariance of
`ContinuousMap.circleDegree`). Complex conjugation, the inversion `z ↦ z⁻¹`, has degree `-1`
(the case `n = -1` of `ContinuousMap.circleDegree_zpow`). So the reflection is not ambient
isotopic to the identity and `Mod^±(S¹)` is nontrivial (`Circle.mk_inv_ne_one`), while every
rotation is ambient isotopic to the identity
(`TauCeti.smul_mem_ambientIsotopicToIdSubgroup_of_pathConnectedSpace`, the circle being path
connected).

## Main results

* `Circle.circleDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup`: elements of `Homeo₀(S¹)` have
  degree `1`.
* `Circle.inv_notMem_ambientIsotopicToIdSubgroup`: the reflection `z ↦ z⁻¹` is not in
  `Homeo₀(S¹)`.
* `Circle.mk_inv_ne_one`: the class of the reflection in `Mod^±(S¹)` is not the identity, giving
  the instance `Nontrivial (AmbientMappingClassGroup Circle)`.
-/

public section

open TauCeti

namespace Circle

/-- **Homeomorphisms ambient isotopic to the identity have degree `1`.** -/
theorem circleDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup {f : Circle ≃ₜ Circle}
    (hf : f ∈ ambientIsotopicToIdSubgroup Circle) : (f : C(Circle, Circle)).circleDegree = 1 := by
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
  rw [AmbientIsotopy.ofClass_finalHomeomorph,
    ← ContinuousMap.Homotopic.circleDegree_eq ⟨Φ.toHomotopy⟩, ContinuousMap.circleDegree_id]

/-- **The reflection is not ambient isotopic to the identity.** -/
theorem inv_notMem_ambientIsotopicToIdSubgroup :
    Homeomorph.inv Circle ∉ ambientIsotopicToIdSubgroup Circle := fun h ↦ by
  have := circleDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup h
  have hinv : (Homeomorph.inv Circle : C(Circle, Circle)) = ⟨(· ^ (-1 : ℤ)), continuous_zpow _⟩ :=
    ContinuousMap.ext fun z ↦ (zpow_neg_one z).symm
  rw [hinv, ContinuousMap.circleDegree_zpow] at this
  exact absurd this (by decide)

/-- **`Mod^±(S¹)` is nontrivial**: the class of the reflection is not the identity. -/
theorem mk_inv_ne_one :
    (QuotientGroup.mk (Homeomorph.inv Circle) : AmbientMappingClassGroup Circle) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff]
  exact inv_notMem_ambientIsotopicToIdSubgroup

/-- **`Mod^±(S¹)` is nontrivial.** -/
instance : Nontrivial (AmbientMappingClassGroup Circle) :=
  ⟨⟨_, 1, mk_inv_ne_one⟩⟩

end Circle
