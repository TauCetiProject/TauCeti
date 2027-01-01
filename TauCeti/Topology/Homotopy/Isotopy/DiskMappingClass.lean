/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Alexander
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

/-!
# The relative mapping class group of the disc `Mod(D₀)` is trivial

For the closed unit ball `D = closedBall (0 : E) 1`, the boundary-fixing homeomorphisms form a
subgroup `boundaryFixingHomeomorph E` of `D ≃ₜ D`. Mapping them to the ambient mapping class group
`AmbientMappingClassGroup D` gives the subgroup `boundaryFixingMappingClass E`, the minimal
relative mapping class quotient of the disc: it is the image of boundary-fixing homeomorphisms
modulo ambient isotopy.

Alexander's trick (`Homeomorph.alexanderIsotopyClosedBall`) is an ambient isotopy of `D` from the
identity to `f` which fixes the unit sphere at every time. Hence every boundary-fixing
homeomorphism is ambient isotopic to the identity through boundary-fixing homeomorphisms; in
particular its ambient mapping class is trivial, and the relative mapping class group
`Mod(D₀)` is the trivial group.

## Main results

* `TauCeti.boundaryFixingHomeomorph`: the subgroup of homeomorphisms of the closed unit ball fixing
  the unit sphere pointwise.
* `TauCeti.boundaryFixing_relative_ambientIsotopy_one`: every boundary-fixing homeomorphism `f` is
  the final homeomorphism of an ambient isotopy fixing the unit sphere at every time.
* `TauCeti.boundaryFixingMappingClass`: the image of boundary-fixing homeomorphisms in
  `AmbientMappingClassGroup D`, the relative mapping class quotient of the disc.
* `TauCeti.boundaryFixingMappingClass_eq_bot` and `boundaryFixingMappingClass_subsingleton`:
  this subgroup is trivial.
-/

public section

noncomputable section

open Metric
open unitInterval
open scoped Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The subgroup of homeomorphisms of the closed unit ball fixing the unit sphere pointwise. -/
def boundaryFixingHomeomorph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subgroup (closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1) where
  carrier := {f | ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x}
  one_mem' := by
    intro x _
    rfl
  mul_mem' := by
    intro f g hf hg x hx
    change f (g x) = x
    rw [hg x hx, hf x hx]
  inv_mem' := by
    intro f hf x hx
    apply f.injective
    change f (f.symm x) = f x
    rw [f.apply_symm_apply, hf x hx]

/-- **Alexander's trick relative to the boundary.** Every homeomorphism of the closed unit ball
fixing the unit sphere pointwise is the final homeomorphism of an ambient isotopy which fixes the
unit sphere at every time. -/
theorem boundaryFixing_relative_ambientIsotopy_one
    (f : closedBall (0 : F) 1 ≃ₜ closedBall (0 : F) 1)
    (hf : ∀ x : closedBall (0 : F) 1, ‖(x : F)‖ = 1 → f x = x) :
    ∃ Φ : AmbientIsotopy (closedBall (0 : F) 1),
      (∀ (t : I) (x : closedBall (0 : F) 1), ‖(x : F)‖ = 1 →
        Φ.toContinuousMap (t, x) = x) ∧
      Φ.finalHomeomorph = f := by
  refine ⟨f.alexanderIsotopyClosedBall hf, ?_, ?_⟩
  · intro t x hx
    exact f.alexanderIsotopyClosedBall_apply_of_norm_eq_one hf t x hx
  · apply Homeomorph.ext
    intro x
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply]
    exact f.alexanderIsotopyClosedBall_final hf x

/-- The relative mapping class quotient of the disc: the image of boundary-fixing
homeomorphisms in the ambient mapping class group of the closed unit ball. -/
def boundaryFixingMappingClass (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subgroup (AmbientMappingClassGroup (closedBall (0 : E) 1)) :=
  (boundaryFixingHomeomorph E).map
    (QuotientGroup.mk' (ambientIsotopicToIdSubgroup (closedBall (0 : E) 1)))

/-- **`Mod(D₀) = 1`.** The relative mapping class quotient of the disc is the trivial subgroup:
Alexander's trick puts every boundary-fixing homeomorphism in the ambient-isotopy class of the
identity. -/
theorem boundaryFixingMappingClass_eq_bot :
    boundaryFixingMappingClass (E := F) = ⊥ := by
  apply le_antisymm
  · intro a ha
    rw [Subgroup.mem_bot]
    obtain ⟨f, hf, rfl⟩ := Subgroup.mem_map.mp ha
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact mem_ambientIsotopicToIdSubgroup.mpr
      ⟨f.alexanderIsotopyClosedBall hf, by
        apply Homeomorph.ext
        intro x
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply]
        exact f.alexanderIsotopyClosedBall_final hf x⟩
  · exact bot_le

/-- The relative mapping class quotient of the disc is trivial. -/
theorem boundaryFixingMappingClass_subsingleton :
    Subsingleton (boundaryFixingMappingClass (E := F)) := by
  refine ⟨fun a b => ?_⟩
  apply Subtype.ext
  have ha : (a : AmbientMappingClassGroup (closedBall (0 : F) 1)) = 1 := by
    have hmem : (a : AmbientMappingClassGroup (closedBall (0 : F) 1)) ∈
        (⊥ : Subgroup (AmbientMappingClassGroup (closedBall (0 : F) 1))) := by
      rw [← boundaryFixingMappingClass_eq_bot]
      exact a.property
    simpa using hmem
  have hb : (b : AmbientMappingClassGroup (closedBall (0 : F) 1)) = 1 := by
    have hmem : (b : AmbientMappingClassGroup (closedBall (0 : F) 1)) ∈
        (⊥ : Subgroup (AmbientMappingClassGroup (closedBall (0 : F) 1))) := by
      rw [← boundaryFixingMappingClass_eq_bot]
      exact b.property
    simpa using hmem
  rw [ha, hb]

end TauCeti
