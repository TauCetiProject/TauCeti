/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Complete.Framed.Lift
public import TauCeti.RingTheory.Deformation.PowerSeries
public import TauCeti.RepresentationTheory.Matrix.Schur
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Normalized frame coordinates for Schur deformations

Fix a continuous lift `ρ` of a Schur representation and a nonempty family of frames.
Each framed class over the class of `ρ` has a unique representative with underlying
lift `ρ` and a specified diagonal entry of one frame equal to one. The other entries
of the differences from the identity are free parameters in the maximal ideal.
This describes the fibres of forgetting frames over complete coefficients and is
compatible with coefficient change.

The uniqueness argument applies `MonoidHom.IsSchur.of_map` and
`MonoidHom.IsSchur.mem_range_scalar_of_commute` over the complete ring, as in
`Lift.mem_stabilizer_iff_of_isSchur` over Artinian rings.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*,
  Invent. Math. 178 (2009), §4.1, Proposition 4.1.
* P. Allen et al., *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  Lemma 6.2.4.
-/

public section

open CategoryTheory IsLocalRing Matrix

universe u v w x y

namespace TauCeti.Deformation

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} {T : Type y} {A B : CompleteLocalAlg Λ k}

/-- Positions of the free entries of a family of frames normalized at `(t₀, i₀, i₀)`. -/
abbrev FrameIndex (t₀ : T) (i₀ : n) :=
  {p : T × n × n // p ≠ (t₀, i₀, i₀)}

/-- Normalizing removes one scalar parameter from the entire family of frames. -/
theorem natCard_frameIndex [Finite T] [Finite n] (t₀ : T) (i₀ : n) :
    (Nat.card (FrameIndex t₀ i₀) : ℤ) = (Nat.card n : ℤ) ^ 2 * Nat.card T - 1 := by
  classical
  have h := Nat.card_congr (Equiv.optionSubtypeNe (t₀, i₀, i₀))
  rw [Finite.card_option, Nat.card_prod, Nat.card_prod] at h
  rw [eq_sub_iff_add_eq, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, FrameIndex, h]
  push_cast
  ring

variable [Fintype n] [DecidableEq n]

namespace CompleteLocalAlg

@[simp]
theorem augmentation_strictKernel_apply (a : A.strictKernel n) (i j : n) :
    A.augmentation (a.val i j) = (1 : Matrix n n k) i j := by
  have h := congrArg (fun g : GL n k ↦ g i j) (mem_strictKernel_iff.mp a.property)
  simpa only [GeneralLinearGroup.map_apply, RingHom.coe_coe, GeneralLinearGroup.coe_one] using h

variable (t₀ : T) (i₀ : n)

open Classical in
private theorem exists_frame_of_coordinates (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left)
    (t : T) :
    ∃ a : A.strictKernel n, ∀ i j, a.val i j = (1 : Matrix n n A.obj.left) i j +
      if h : (t, i, j) ≠ (t₀, i₀, i₀) then (x ⟨_, h⟩).val else 0 := by
  let M : Matrix n n A.obj.left := Matrix.of fun i j ↦ (1 : Matrix n n A.obj.left) i j +
    if h : (t, i, j) ≠ (t₀, i₀, i₀) then (x ⟨_, h⟩).val else 0
  let π := A.augmentation.toRingHom
  let : IsLocalHom π := .of_surjective _ A.augmentation_surjective
  have hM : M.map π = 1 := by
    ext i j
    simp only [M, Matrix.map_apply, of_apply, π, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_add]
    have hx (p) : A.augmentation (x p) = 0 := augmentation_eq_zero_iff.mpr (x p).property
    split <;> simp [hx, Matrix.one_apply, apply_ite A.augmentation]
  obtain ⟨g, hg⟩ := (Matrix.isUnit_map_iff π M).mp (hM ▸ isUnit_one)
  have hstrict : g ∈ A.strictKernel n := by
    rw [mem_strictKernel_iff]
    apply Units.ext
    rw [GeneralLinearGroup.val_map_apply, hg, GeneralLinearGroup.coe_one]
    exact hM
  exact ⟨⟨g, hstrict⟩, fun i j ↦ congr_fun₂ hg i j⟩

/-- The frame at `t` in the normalized family `1 + X`, with distinguished entry one. -/
noncomputable def frameOfCoordinates (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left) (t : T) :
    A.strictKernel n :=
  (exists_frame_of_coordinates t₀ i₀ x t).choose

open Classical in
theorem frameOfCoordinates_apply (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left)
    (t : T) (i j : n) :
    (frameOfCoordinates t₀ i₀ x t).val i j = (1 : Matrix n n A.obj.left) i j +
      if h : (t, i, j) ≠ (t₀, i₀, i₀) then (x ⟨_, h⟩).val else 0 :=
  (exists_frame_of_coordinates t₀ i₀ x t).choose_spec i j

@[simp]
theorem frameOfCoordinates_apply_self (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left) :
    (frameOfCoordinates t₀ i₀ x t₀).val i₀ i₀ = 1 := by
  simp [frameOfCoordinates_apply]

theorem frameOfCoordinates_injective :
    Function.Injective (frameOfCoordinates (A := A) t₀ i₀) := by
  intro x y h
  funext ⟨⟨t, i, j⟩, hp⟩
  apply Subtype.ext
  have he := congrArg (fun g : A.strictKernel n ↦ g.val i j) (congrFun h t)
  simpa only [frameOfCoordinates_apply, dite_eq_left hp, add_right_inj] using he

/-- The sole constraint on the family is the normalization of one diagonal entry. -/
theorem mem_range_frameOfCoordinates_iff (a : T → A.strictKernel n) :
    a ∈ Set.range (frameOfCoordinates t₀ i₀) ↔ (a t₀).val i₀ i₀ = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact frameOfCoordinates_apply_self _ _ _
  intro ha
  have hmem (t : T) (i j : n) :
      (a t).val i j - (1 : Matrix n n A.obj.left) i j ∈ maximalIdeal A.obj.left := by
    rw [← augmentation_eq_zero_iff, map_sub, augmentation_strictKernel_apply]
    simp [Matrix.one_apply, apply_ite A.augmentation]
  refine ⟨fun p ↦ ⟨_, hmem p.val.1 p.val.2.1 p.val.2.2⟩, ?_⟩
  funext t
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  intro i j
  rw [frameOfCoordinates_apply]
  split
  · exact add_sub_cancel _ _
  · rename_i h
    simp only [ne_eq, Prod.mk.injEq, not_not] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [ha]

@[simp]
theorem strictKernelMap_frameOfCoordinates (f : A ⟶ B)
    (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left) (t : T) :
    strictKernelMap n f (frameOfCoordinates t₀ i₀ x t) =
      frameOfCoordinates t₀ i₀ ((maximalIdealFunctor Λ k _).map f x) t := by
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  intro i j
  simp only [coe_strictKernelMap_apply, GeneralLinearGroup.map_apply, RingHom.coe_coe,
    frameOfCoordinates_apply, map_add]
  erw [frameOfCoordinates_apply]
  split <;> simp [Matrix.one_apply, apply_ite f.hom.left.hom]

end CompleteLocalAlg

namespace ContinuousLift

open CompleteLocalAlg

variable {G : Type w} [Monoid G] [TopologicalSpace G] {ρbar : G →* GL n k}
  (ρ : ContinuousLift ρbar A) (t₀ : T) (i₀ : n)

/-- Equip a lift with the family of frames given by normalized coordinates. -/
noncomputable def withFrameCoordinates (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left) :
    ContinuousFramedStrictClass ρbar T A :=
  ContinuousFramedStrictClass.mk ⟨ρ, frameOfCoordinates t₀ i₀ x⟩

theorem withFrameCoordinates_def (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left) :
    ρ.withFrameCoordinates t₀ i₀ x =
      ContinuousFramedStrictClass.mk ⟨ρ, frameOfCoordinates t₀ i₀ x⟩ := (rfl)

@[simp]
theorem forgetFraming_withFrameCoordinates (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left) :
    (ρ.withFrameCoordinates t₀ i₀ x).forgetFraming = ContinuousStrictClass.mk ρ := by
  rw [withFrameCoordinates_def, ContinuousFramedStrictClass.forgetFraming_mk]

@[simp]
theorem map_withFrameCoordinates (f : A ⟶ B) (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left) :
    (ρ.withFrameCoordinates t₀ i₀ x).map f =
      (ρ.map f).withFrameCoordinates t₀ i₀ ((maximalIdealFunctor Λ k _).map f x) := by
  erw [withFrameCoordinates_def, ContinuousFramedStrictClass.map_mk, withFrameCoordinates_def]
  congr 1
  apply ContinuousFramedLift.ext
  · rw [ContinuousFramedLift.toContinuousLift_map]
  · funext t
    rw [ContinuousFramedLift.frame_map]
    exact strictKernelMap_frameOfCoordinates t₀ i₀ f x t

-- Divide all frames by the same diagonal unit, which acts trivially on the lift.
private theorem exists_normalized_frame (a : T → A.strictKernel n) :
    ∃ b : A.strictKernel n, b • ρ = ρ ∧ (b * a t₀).val i₀ i₀ = 1 := by
  have ha : A.augmentation ((a t₀).val i₀ i₀) = 1 := by
    rw [augmentation_strictKernel_apply, Matrix.one_apply_eq]
  obtain ⟨u, hu⟩ := isUnit_iff_augmentation_ne_zero.mpr (ne_zero_of_eq_one ha)
  have hπ : Units.map ((A.augmentation : A.obj.left →+* k) : A.obj.left →* k) u = 1 :=
    Units.ext ((congrArg A.augmentation hu).trans ha)
  have hb : GeneralLinearGroup.scalar n u⁻¹ ∈ A.strictKernel n := by
    rw [mem_strictKernel_iff, GeneralLinearGroup.map_scalar, map_inv, hπ, inv_one, map_one]
  refine ⟨⟨_, hb⟩, ContinuousLift.ext fun g ↦ ?_, ?_⟩
  · rw [smul_apply, mul_inv_eq_iff_eq_mul]
    exact GeneralLinearGroup.scalar_commute _ _
  · simp only [Subgroup.coe_mul, GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, diagonal_mul]
    rw [← hu, Units.inv_mul]

/-- Normalized frames on a fixed lift exhaust the fibre over its strict class, even
without the Schur hypothesis. -/
theorem mem_range_withFrameCoordinates_iff (c : ContinuousFramedStrictClass ρbar T A) :
    c ∈ Set.range (ρ.withFrameCoordinates t₀ i₀) ↔
      c.forgetFraming = ContinuousStrictClass.mk ρ := by
  constructor
  · rintro ⟨x, rfl⟩
    exact forgetFraming_withFrameCoordinates _ _ _ _
  obtain ⟨y, rfl⟩ := ContinuousFramedStrictClass.mk_surjective c
  rw [ContinuousFramedStrictClass.forgetFraming_mk, ContinuousStrictClass.mk_eq_mk_iff]
  rintro ⟨b, rfl⟩
  obtain ⟨d, hd, hd₀⟩ := (b • y.toContinuousLift).exists_normalized_frame t₀ i₀
    (b • y).frame
  obtain ⟨x, hx⟩ := (mem_range_frameOfCoordinates_iff t₀ i₀
    (d • b • y).frame).mpr (by rw [ContinuousFramedLift.frame_smul]; exact hd₀)
  refine ⟨x, ?_⟩
  rw [withFrameCoordinates_def, hx]
  have he : (d • b • y).toContinuousLift = b • y.toContinuousLift := by
    simpa only [ContinuousFramedLift.toContinuousLift_smul] using hd
  rw [← he]
  exact (ContinuousFramedStrictClass.mk_smul d _).trans
    (ContinuousFramedStrictClass.mk_smul b y)

/-- For Schur reduction the normalized coordinates are unique. A simultaneous conjugator
fixing the lift is scalar, and the distinguished entry forces that scalar to be one. -/
theorem withFrameCoordinates_injective (hρ : ρbar.IsSchur) :
    Function.Injective (ρ.withFrameCoordinates t₀ i₀) := by
  intro x y h
  rw [withFrameCoordinates_def, withFrameCoordinates_def,
    ContinuousFramedStrictClass.mk_eq_mk_iff] at h
  obtain ⟨b, hb⟩ := h
  have hfix := congrArg ContinuousFramedLift.toContinuousLift hb
  rw [ContinuousFramedLift.toContinuousLift_smul] at hfix
  have hframe (t : T) : b * frameOfCoordinates t₀ i₀ x t = frameOfCoordinates t₀ i₀ y t := by
    simpa only [ContinuousFramedLift.frame_smul] using congrArg (fun z ↦ z.frame t) hb
  let : IsLocalHom (A.augmentation : A.obj.left →+* k) :=
    .of_surjective _ A.augmentation_surjective
  have hs : ρ.toMonoidHom.IsSchur := MonoidHom.IsSchur.of_map
    (A.augmentation : A.obj.left →+* k) (by rw [ρ.map_augmentation_comp']; exact hρ)
  obtain ⟨u, hu⟩ := hs.mem_range_scalar_of_commute (c := b.val) fun g ↦ by
    have he := DFunLike.congr_fun hfix g
    rw [smul_apply, mul_inv_eq_iff_eq_mul] at he
    exact he
  -- Read the scalar at the normalized entry of the distinguished frame.
  have hdiag := congrArg (fun a : A.strictKernel n ↦ a.val i₀ i₀) (hframe t₀)
  simp only [Subgroup.coe_mul, ← hu, GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, diagonal_mul, frameOfCoordinates_apply_self, mul_one] at hdiag
  have hu₁ : u = 1 := Units.ext hdiag
  have hb₁ : b = 1 := Subtype.ext <| hu.symm.trans (by rw [hu₁, map_one]; rfl)
  apply frameOfCoordinates_injective t₀ i₀
  funext t
  simpa only [hb₁, one_mul] using hframe t

end ContinuousLift

end TauCeti.Deformation
