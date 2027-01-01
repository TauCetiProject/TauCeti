/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Alexander
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

/-!
# The relative mapping class group of the one-punctured disc `Mod(D₁)` is trivial

For the closed unit ball `D = closedBall (0 : E) 1`, the one-punctured disc `D₁` marks the centre
`discCenter E` as a puncture. Relative mapping classes fix the boundary sphere and the marked
centre pointwise (and isotopies fix both throughout). This file defines the corresponding
subgroup `boundaryAndCenterFixingHomeomorph E` and its image
`boundaryAndCenterFixingMappingClass E` in `AmbientMappingClassGroup D`.

Alexander's trick (`Homeomorph.alexanderIsotopyClosedBall`) is an ambient isotopy of the closed
unit ball from the identity to `f` which fixes the sphere at every time. Its pointwise formula is
`x ↦ t • f (t⁻¹ • x)` for `t > 0` and the identity at `t = 0`, so if `f` fixes the centre then the
centre stays fixed at every time. Hence every boundary-and-centre-fixing homeomorphism is ambient
isotopic to the identity through boundary-and-centre-fixing homeomorphisms; the relative
mapping class quotient of the one-punctured disc is trivial.

## Main results

* `TauCeti.discCenter`: the centre `0` of the closed unit ball.
* `TauCeti.boundaryAndCenterFixingHomeomorph`: homeomorphisms fixing the unit sphere and the centre
  pointwise.
* `TauCeti.boundaryAndCenterFixing_relative_ambientIsotopy_one`: every such homeomorphism is the
  final homeomorphism of an ambient isotopy fixing the sphere and the centre at every time.
* `TauCeti.boundaryAndCenterFixingMappingClass`, `..._eq_bot`, `..._subsingleton`: the relative
  mapping class quotient of the one-punctured disc is trivial.
-/

public section

noncomputable section

open Metric
open unitInterval
open scoped Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The centre of the closed unit ball, `0 : E`. -/
def discCenter (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    closedBall (0 : E) 1 :=
  ⟨0, by simp⟩

/-- Alexander's ball isotopy fixes the centre when the homeomorphism does. -/
private theorem alexanderIsotopyClosedBall_apply_center
    (f : closedBall (0 : F) 1 ≃ₜ closedBall (0 : F) 1)
    (hf : ∀ x : closedBall (0 : F) 1, ‖(x : F)‖ = 1 → f x = x)
    (h0 : f (discCenter F) = discCenter F) (t : I) :
    (f.alexanderIsotopyClosedBall hf).toContinuousMap (t, discCenter F) = discCenter F := by
  by_cases ht : t = 0
  · subst ht
    exact AmbientIsotopy.map_zero_left _ (discCenter F)
  · apply Subtype.ext
    rw [Homeomorph.coe_alexanderIsotopyClosedBall_apply]
    rw [Homeomorph.alexanderIsotopy_apply_of_ne_zero (f.extendClosedBall hf) 2
      (f.norm_extendClosedBall_sub_le hf) ht]
    have hzero : (f.extendClosedBall hf) (0 : F) = 0 := by
      simpa [discCenter] using (Homeomorph.extendClosedBall_coe f hf (discCenter F)).trans
        (congrArg Subtype.val h0)
    simp [hzero, discCenter]

/-- The subgroup of homeomorphisms of the closed unit ball fixing the unit sphere and the centre
pointwise. -/
def boundaryAndCenterFixingHomeomorph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subgroup (closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1) where
  carrier := {f | (∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x) ∧
    f (discCenter E) = discCenter E}
  one_mem' := by
    constructor
    · intro x _
      rfl
    · rfl
  mul_mem' := by
    intro f g hf hg
    constructor
    · intro x hx
      change f (g x) = x
      rw [hg.1 x hx, hf.1 x hx]
    · change f (g (discCenter E)) = discCenter E
      rw [hg.2, hf.2]
  inv_mem' := by
    intro f hf
    constructor
    · intro x hx
      apply f.injective
      change f (f.symm x) = f x
      rw [f.apply_symm_apply, hf.1 x hx]
    · apply f.injective
      change f (f.symm (discCenter E)) = f (discCenter E)
      rw [f.apply_symm_apply, hf.2]

/-- **Alexander's trick relative to the boundary and the marked centre.** Every homeomorphism of
the closed unit ball fixing the unit sphere and the centre pointwise is the final homeomorphism of
an ambient isotopy which fixes the unit sphere and the centre at every time. -/
theorem boundaryAndCenterFixing_relative_ambientIsotopy_one
    (f : closedBall (0 : F) 1 ≃ₜ closedBall (0 : F) 1)
    (hf : ∀ x : closedBall (0 : F) 1, ‖(x : F)‖ = 1 → f x = x)
    (h0 : f (discCenter F) = discCenter F) :
    ∃ Φ : AmbientIsotopy (closedBall (0 : F) 1),
      (∀ (t : I) (x : closedBall (0 : F) 1), ‖(x : F)‖ = 1 →
        Φ.toContinuousMap (t, x) = x) ∧
      (∀ t : I, Φ.toContinuousMap (t, discCenter F) = discCenter F) ∧
      Φ.finalHomeomorph = f := by
  refine ⟨f.alexanderIsotopyClosedBall hf, ?_, ?_, ?_⟩
  · intro t x hx
    exact f.alexanderIsotopyClosedBall_apply_of_norm_eq_one hf t x hx
  · intro t
    exact alexanderIsotopyClosedBall_apply_center f hf h0 t
  · apply Homeomorph.ext
    intro x
    rw [AmbientIsotopy.finalHomeomorph_apply]
    exact f.alexanderIsotopyClosedBall_final hf x

/-- The relative mapping class quotient of the one-punctured disc: the image of
boundary-and-centre-fixing homeomorphisms in the ambient mapping class group of the closed unit
ball. -/
def boundaryAndCenterFixingMappingClass (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subgroup (AmbientMappingClassGroup (closedBall (0 : E) 1)) :=
  (boundaryAndCenterFixingHomeomorph E).map
    (QuotientGroup.mk' (ambientIsotopicToIdSubgroup (closedBall (0 : E) 1)))

/-- **`Mod(D₁) = 1`.** The relative mapping class quotient of the one-punctured disc is the
trivial subgroup: Alexander's trick puts every boundary-and-centre-fixing homeomorphism in the
ambient-isotopy class of the identity. -/
theorem boundaryAndCenterFixingMappingClass_eq_bot :
    boundaryAndCenterFixingMappingClass (E := F) = ⊥ := by
  apply le_antisymm
  · intro a ha
    rw [Subgroup.mem_bot]
    obtain ⟨f, hf, rfl⟩ := Subgroup.mem_map.mp ha
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact mem_ambientIsotopicToIdSubgroup.mpr
      ⟨f.alexanderIsotopyClosedBall hf.1, by
        apply Homeomorph.ext
        intro x
        rw [AmbientIsotopy.finalHomeomorph_apply]
        exact f.alexanderIsotopyClosedBall_final hf.1 x⟩
  · exact bot_le

/-- The relative mapping class quotient of the one-punctured disc is trivial. -/
theorem boundaryAndCenterFixingMappingClass_subsingleton :
    Subsingleton (boundaryAndCenterFixingMappingClass (E := F)) := by
  refine ⟨fun a b => ?_⟩
  apply Subtype.ext
  have ha : (a : AmbientMappingClassGroup (closedBall (0 : F) 1)) = 1 := by
    have hmem : (a : AmbientMappingClassGroup (closedBall (0 : F) 1)) ∈
        (⊥ : Subgroup (AmbientMappingClassGroup (closedBall (0 : F) 1))) := by
      rw [← boundaryAndCenterFixingMappingClass_eq_bot]
      exact a.property
    simpa using hmem
  have hb : (b : AmbientMappingClassGroup (closedBall (0 : F) 1)) = 1 := by
    have hmem : (b : AmbientMappingClassGroup (closedBall (0 : F) 1)) ∈
        (⊥ : Subgroup (AmbientMappingClassGroup (closedBall (0 : F) 1))) := by
      rw [← boundaryAndCenterFixingMappingClass_eq_bot]
      exact b.property
    simpa using hmem
  rw [ha, hb]

end TauCeti
