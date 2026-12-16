/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore
public import TauCeti.Topology.Convenient.GeneratedBy

/-!
# Moore paths and loops under generation of the topology

Write `k` for generation by a family of test spaces. The counit `kX → X` induces a
homeomorphism `k(MoorePath (kX)) ≃ₜ k(MoorePath X)` and likewise for based Moore loops.
Thus one can form these convenient path spaces before or after refining the target.
The comparison preserves endpoints, duration and concatenation exactly.

The time ray must be generated, as must its product with each test space. For compact
Hausdorff tests these conditions follow from local compactness and Hausdorffness
(import `TauCeti.Topology.Convenient.CompactlyGenerated`). No condition is imposed on
`X`. In particular the lift of paths is only asserted to be continuous on families
whose parameter space times the ray is generated. This includes the generated product
used to parametrize pairs of loops.

The lift uses `ContinuousMap.toGeneratedBy` on the stopped paths of G. W. Whitehead,
*Elements of Homotopy Theory*, Chapter III.
-/

public noncomputable section

open Topology WithGeneratedByTopology
open scoped NNReal

namespace TauCeti

variable {ι : Type*} (G : ι → Type*) [∀ i, TopologicalSpace (G i)]
  {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

namespace MoorePath

variable [IsGeneratedBy G ℝ≥0]

/-- Lift a stopped path to the generated refinement of the target, keeping its duration. -/
def toGeneratedBy (γ : MoorePath X) : MoorePath (WithGeneratedByTopology G X) where
  toContinuousMap := γ.toContinuousMap.toGeneratedBy G
  length := γ.length
  apply_of_length_le' t ht := by
    simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.toGeneratedBy_apply]
    exact congrArg (equiv (X := G) (Y := X)).symm (γ.apply_of_length_le' t ht)

@[simp]
theorem toContinuousMap_toGeneratedBy (γ : MoorePath X) :
    (γ.toGeneratedBy G).toContinuousMap = γ.toContinuousMap.toGeneratedBy G := (rfl)

@[simp]
theorem length_toGeneratedBy (γ : MoorePath X) :
    (γ.toGeneratedBy G).length = γ.length := (rfl)

@[simp]
theorem source_toGeneratedBy (γ : MoorePath X) :
    (γ.toGeneratedBy G).source = equiv.symm γ.source := by simp [source_def]

@[simp]
theorem target_toGeneratedBy (γ : MoorePath X) :
    (γ.toGeneratedBy G).target = equiv.symm γ.target := by simp [target_def]

@[simp]
theorem map_counit_toGeneratedBy (γ : MoorePath X) :
    (γ.toGeneratedBy G).map (counit G X) = γ := by
  ext <;> simp

@[simp]
theorem toGeneratedBy_map_counit (γ : MoorePath (WithGeneratedByTopology G X)) :
    (γ.map (counit G X)).toGeneratedBy G = γ := by
  ext <;> simp

@[simp]
theorem toGeneratedBy_refl (x : X) :
    (refl x).toGeneratedBy G = refl (equiv.symm x) := by
  ext <;> simp

@[simp]
theorem toGeneratedBy_constOfLength (x : X) (L : ℝ≥0) :
    (constOfLength x L).toGeneratedBy G = constOfLength (equiv.symm x) L := by
  ext <;> simp

@[simp]
theorem toGeneratedBy_symm (γ : MoorePath X) :
    γ.symm.toGeneratedBy G = (γ.toGeneratedBy G).symm := by
  ext <;> simp

/-- Concatenation commutes with lifting, with the same break time. -/
@[simp]
theorem toGeneratedBy_trans (γ δ : MoorePath X) (h : γ.target = δ.source) :
    (γ.trans δ h).toGeneratedBy G =
      (γ.toGeneratedBy G).trans (δ.toGeneratedBy G) (by simp [h]) := by
  apply Function.LeftInverse.injective (toGeneratedBy_map_counit (X := X) G)
  simp

/-- A family lifts continuously exactly when it is continuous, provided its
parameter space times the time ray is generated. -/
@[simp]
theorem continuous_toGeneratedBy_iff [IsGeneratedBy G (T × ℝ≥0)] {f : T → MoorePath X} :
    Continuous (fun t ↦ (f t).toGeneratedBy G) ↔ Continuous f := by
  rw [continuous_iff, continuous_iff]
  simp only [length_toGeneratedBy, toContinuousMap_toGeneratedBy,
    ContinuousMap.toGeneratedBy_apply]
  exact and_congr_right fun _ ↦ IsGeneratedBy.equiv_symm_comp_continuous_iff
    (X := G) (fun p : T × ℝ≥0 ↦ f p.1 p.2)

variable [∀ i, IsGeneratedBy G (G i × ℝ≥0)]

/-- Applying the counit pointwise is a homeomorphism after generating both path spaces. -/
def generatedByHomeomorph (X : Type*) [TopologicalSpace X] :
    WithGeneratedByTopology G (MoorePath (WithGeneratedByTopology G X)) ≃ₜ
      WithGeneratedByTopology G (MoorePath X) where
  toFun γ := equiv.symm ((equiv γ).map (counit G X))
  invFun γ := equiv.symm ((equiv γ).toGeneratedBy G)
  left_inv γ := by simp
  right_inv γ := by simp
  continuous_toFun := (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := G) _).2
    ((continuous_map (counit G X)).comp continuous_equiv)
  continuous_invFun := by
    have : IsGeneratedBy G (WithGeneratedByTopology G (MoorePath X) × ℝ≥0) :=
      IsGeneratedBy.prod_right
    exact (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := G) _).2
      ((continuous_toGeneratedBy_iff G).2 continuous_equiv)

@[simp]
theorem generatedByHomeomorph_apply
    (γ : WithGeneratedByTopology G (MoorePath (WithGeneratedByTopology G X))) :
    generatedByHomeomorph G X γ = equiv.symm ((equiv γ).map (counit G X)) := (rfl)

@[simp]
theorem generatedByHomeomorph_symm_apply (γ : WithGeneratedByTopology G (MoorePath X)) :
    (generatedByHomeomorph G X).symm γ = equiv.symm ((equiv γ).toGeneratedBy G) := (rfl)

end MoorePath

namespace MooreLoopSpace

variable [IsGeneratedBy G ℝ≥0] {x : X}

/-- Lifting based loops is a monoid homomorphism for Moore concatenation. -/
def toGeneratedBy (x : X) :
    MooreLoopSpace X x →* MooreLoopSpace (WithGeneratedByTopology G X) (equiv.symm x) where
  toFun γ := ⟨γ.toMoorePath.toGeneratedBy G, by simp, by simp⟩
  map_one' := ext (by simp)
  map_mul' γ δ := ext (by simp)

@[simp]
theorem toMoorePath_toGeneratedBy (γ : MooreLoopSpace X x) :
    (toGeneratedBy G x γ).toMoorePath = γ.toMoorePath.toGeneratedBy G := (rfl)

@[simp]
theorem length_toGeneratedBy (γ : MooreLoopSpace X x) :
    (toGeneratedBy G x γ).length = γ.length := by
  simp only [← length_toMoorePath, toMoorePath_toGeneratedBy, MoorePath.length_toGeneratedBy]

@[simp]
theorem map_counit_toGeneratedBy (γ : MooreLoopSpace X x) :
    map (counit G X) (by simp) (toGeneratedBy G x γ) = γ :=
  ext (by simp)

@[simp]
theorem toGeneratedBy_map_counit
    (γ : MooreLoopSpace (WithGeneratedByTopology G X) (equiv.symm x)) :
    toGeneratedBy G x (map (counit G X) (by simp) γ) = γ :=
  ext (by simp)

@[simp]
theorem toGeneratedBy_constOfLength (x : X) (L : ℝ≥0) :
    toGeneratedBy G x (constOfLength x L) = constOfLength (equiv.symm x) L :=
  ext (by simp)

@[simp]
theorem toGeneratedBy_symm (γ : MooreLoopSpace X x) :
    toGeneratedBy G x γ.symm = (toGeneratedBy G x γ).symm :=
  ext (by simp)

/-- The lifting criterion for families of based loops. -/
@[simp]
theorem continuous_toGeneratedBy_iff [IsGeneratedBy G (T × ℝ≥0)] {f : T → MooreLoopSpace X x} :
    Continuous (fun t ↦ toGeneratedBy G x (f t)) ↔ Continuous f := by
  rw [isEmbedding_toMoorePath.continuous_iff, isEmbedding_toMoorePath.continuous_iff
    (f := f)]
  exact MoorePath.continuous_toGeneratedBy_iff G (f := toMoorePath ∘ f)

variable [∀ i, IsGeneratedBy G (G i × ℝ≥0)]

/-- The based-loop comparison after generation, induced by the counit monoid map. -/
def generatedByHomeomorph (x : X) :
    WithGeneratedByTopology G (MooreLoopSpace (WithGeneratedByTopology G X) (equiv.symm x)) ≃ₜ
      WithGeneratedByTopology G (MooreLoopSpace X x) where
  toFun γ := equiv.symm (map (counit G X) (by simp) (equiv γ))
  invFun γ := equiv.symm (toGeneratedBy G x (equiv γ))
  left_inv γ := by simp
  right_inv γ := by simp
  continuous_toFun := (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := G) _).2
    ((map (counit G X) (x := equiv.symm x) (y := x) (by simp)).continuous.comp continuous_equiv)
  continuous_invFun := by
    have : IsGeneratedBy G (WithGeneratedByTopology G (MooreLoopSpace X x) × ℝ≥0) :=
      IsGeneratedBy.prod_right
    exact (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := G) _).2
      ((continuous_toGeneratedBy_iff G).2 continuous_equiv)

@[simp]
theorem generatedByHomeomorph_apply
    (γ : WithGeneratedByTopology G
      (MooreLoopSpace (WithGeneratedByTopology G X) (equiv.symm x))) :
    generatedByHomeomorph G x γ = equiv.symm (map (counit G X) (by simp) (equiv γ)) := (rfl)

@[simp]
theorem generatedByHomeomorph_symm_apply (γ : WithGeneratedByTopology G (MooreLoopSpace X x)) :
    (generatedByHomeomorph G x).symm γ = equiv.symm (toGeneratedBy G x (equiv γ)) := (rfl)

end MooreLoopSpace

end TauCeti
