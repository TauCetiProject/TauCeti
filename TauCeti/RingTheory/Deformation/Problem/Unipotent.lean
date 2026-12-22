/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Problem.Basic

/-!
# The deformation problem of lifts that are unipotent at an element

Let `ρbar : G →* GL n k` be a residual representation and `g : G` an element with
`(ρbar g - 1) ^ m = 0`. The lifts `ρ` of `ρbar` with `(ρ g - 1) ^ m = 0` form a deformation problem.

For `g` a generator of tame inertia at a place away from the characteristic of `k`, and `n` and `m`
equal to two, this is the condition that inertia acts unipotently on a rank-two lift.

## Main definitions

* `TauCeti.Deformation.DeformationProblem.unipotentAt g m h`: the lifts `ρ` with
  `(ρ g - 1) ^ m = 0`.

## References

* L. Clozel, M. Harris and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS 108 (2008), §2.2, Definition 2.2.2.
-/

public section

open CategoryTheory Matrix

universe u v w x

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {A B : ArtinLocalAlg Λ k}

/-- Pushing a lift forward along `f` applies `f` to the entries of `(ρ g - 1) ^ m`. -/
theorem Lift.coe_map_apply_sub_one_pow (f : A ⟶ B) (ρ : Lift ρbar A) (g : G) (m : ℕ) :
    ((ρ.map f g : Matrix n n B.obj.left) - 1) ^ m =
      (((ρ g : Matrix n n A.obj.left) - 1) ^ m).map f.hom.left.hom := by
  have h : (ρ.map f g : Matrix n n B.obj.left) =
      (f.hom.left.hom : A.obj.left →+* B.obj.left).mapMatrix (ρ g : Matrix n n A.obj.left) := by
    rw [Lift.map_apply]
    exact Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply _ i j (ρ g)
  rw [h, ← map_one (f.hom.left.hom : A.obj.left →+* B.obj.left).mapMatrix, ← map_sub, ← map_pow,
    RingHom.mapMatrix_apply, RingHom.coe_coe]

namespace DeformationProblem

variable (Λ) in
/-- The lifts `ρ` of `ρbar` with `(ρ g - 1) ^ m = 0`, for an element `g` at which `ρbar` satisfies
this equation. -/
def unipotentAt (g : G) (m : ℕ) (h : ((ρbar g : Matrix n n k) - 1) ^ m = 0) :
    DeformationProblem Λ ρbar where
  obj A := {ρ : Lift ρbar A | ((ρ g : Matrix n n A.obj.left) - 1) ^ m = 0}
  map f ρ hρ := (Lift.coe_map_apply_sub_one_pow f ρ g m).trans
    ((congrArg (Matrix.map · _) hρ).trans (Matrix.map_zero _ (map_zero _)))
  residue_mem' ρ := by
    have hρ : ((ρ g : Matrix n n (residue Λ k).obj.left) - 1) ^ m = 0 := by
      rw [← map_augmentation_residue (ρ g), ρ.map_augmentation_apply]
      exact h
    exact hρ
  mem_of_map_mem' {A B} f hf ρ hρ := by
    have hρ' : ((ρ.map f g : Matrix n n B.obj.left) - 1) ^ m = 0 := hρ
    rw [Lift.coe_map_apply_sub_one_pow] at hρ'
    exact Matrix.map_injective hf (hρ'.trans (Matrix.map_zero _ (map_zero _)).symm)
  mem_pullback' {A' A'' A} f g' hg' ρ h₁ h₂ := by
    have h₁' : ((ρ.map (pullbackFst f g' hg') g : Matrix n n A'.obj.left) - 1) ^ m = 0 := h₁
    have h₂' : ((ρ.map (pullbackSnd f g' hg') g : Matrix n n A''.obj.left) - 1) ^ m = 0 := h₂
    rw [Lift.coe_map_apply_sub_one_pow] at h₁' h₂'
    refine Matrix.ext fun i j ↦ pullback_ext f g' hg' ?_ ?_
    · exact (congrFun (congrFun h₁' i) j).trans (map_zero _).symm
    · exact (congrFun (congrFun h₂' i) j).trans (map_zero _).symm
  smul_mem' {A} a ρ hρ := by
    have hρ' : ((ρ g : Matrix n n A.obj.left) - 1) ^ m = 0 := hρ
    have h : ((a • ρ) g : Matrix n n A.obj.left) - 1 =
        ((a : GL n A.obj.left) : Matrix n n A.obj.left) *
          ((ρ g : Matrix n n A.obj.left) - 1) *
            (((a : GL n A.obj.left)⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left) := by
      rw [Lift.smul_apply, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    have ha : ((a • ρ) g - 1 : Matrix n n A.obj.left) ^ m = 0 := by
      rw [h, Units.conj_pow, hρ', mul_zero, zero_mul]
    exact ha

/-- A lift satisfies `unipotentAt g m h` exactly when `(ρ g - 1) ^ m = 0`. -/
@[simp]
theorem mem_unipotentAt_obj_iff {g : G} {m : ℕ} {h : ((ρbar g : Matrix n n k) - 1) ^ m = 0}
    {ρ : Lift ρbar A} :
    ρ ∈ (unipotentAt Λ g m h).obj A ↔ ((ρ g : Matrix n n A.obj.left) - 1) ^ m = 0 :=
  Iff.rfl

end DeformationProblem

end TauCeti.Deformation
