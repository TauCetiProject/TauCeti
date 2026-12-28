/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Problem.Complete

/-!
# The deformation problem of lifts that are unipotent at an element

Let `ρbar : G →* GL n k` be a residual representation and `g : G` an element with
`(ρbar g - 1) ^ m = 0`. The lifts `ρ` of `ρbar` with `(ρ g - 1) ^ m = 0` form a deformation problem.

For `g` a generator of tame inertia at a place away from the characteristic of `k`, and `n` and `m`
equal to two, this is the condition that inertia acts unipotently on a rank-two lift.

## Main definitions

* `TauCeti.Deformation.DeformationProblem.unipotentAt g m h`: the lifts `ρ` with
  `(ρ g - 1) ^ m = 0`.

## Main results

* `TauCeti.Deformation.DeformationProblem.comap_unipotentAt`: pulling back the lifts unipotent at
  `x` along `ι` gives the lifts unipotent at `ι x`.
* `TauCeti.Deformation.DeformationProblem.mem_unipotentAt_continuousLiftSubfunctor_obj_iff`: over a
  complete coefficient ring the problem is again the condition `(ρ g - 1) ^ m = 0`.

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

namespace DeformationProblem

private theorem map_apply_sub_one_pow_eq_zero (f : A ⟶ B) {ρ : Lift ρbar A} {g : G} {m : ℕ}
    (hρ : ((ρ g : Matrix n n A.obj.left) - 1) ^ m = 0) :
    ((Lift.map f ρ g : Matrix n n B.obj.left) - 1) ^ m = 0 := by
  rw [Lift.coe_map_apply_sub_one_pow, hρ, Matrix.map_zero _ (map_zero _)]

variable (Λ ρbar) in
/-- The functor of lifts `ρ` of `ρbar` with `(ρ g - 1) ^ m = 0`. -/
private def unipotentAtSubfunctor (g : G) (m : ℕ) : Subfunctor (liftFunctor Λ ρbar) where
  obj A := {ρ : Lift ρbar A | ((ρ g : Matrix n n A.obj.left) - 1) ^ m = 0}
  map f _ hρ := map_apply_sub_one_pow_eq_zero f hρ

private theorem mem_unipotentAtSubfunctor_obj_iff {g : G} {m : ℕ} {ρ : Lift ρbar A} :
    ρ ∈ (unipotentAtSubfunctor Λ ρbar g m).obj A ↔
      ((ρ g : Matrix n n A.obj.left) - 1) ^ m = 0 :=
  Iff.rfl

variable (Λ) in
/-- The lifts `ρ` of `ρbar` with `(ρ g - 1) ^ m = 0`, for an element `g` at which `ρbar` satisfies
this equation. -/
def unipotentAt (g : G) (m : ℕ) (h : ((ρbar g : Matrix n n k) - 1) ^ m = 0) :
    DeformationProblem Λ ρbar where
  toSubfunctor := unipotentAtSubfunctor Λ ρbar g m
  residue_mem' ρ := by
    rw [mem_unipotentAtSubfunctor_obj_iff, ← map_augmentation_residue (ρ g),
      ρ.map_augmentation_apply]
    -- The ring underlying `residue Λ k` is `k` by definition.
    exact h
  mem_of_map_mem' f hf ρ hρ := by
    rw [mem_unipotentAtSubfunctor_obj_iff, Lift.coe_map_apply_sub_one_pow] at hρ
    exact mem_unipotentAtSubfunctor_obj_iff.mpr
      (Matrix.map_injective hf (hρ.trans (Matrix.map_zero _ (map_zero _)).symm))
  mem_pullback' f g' hg' ρ h₁ h₂ := by
    rw [mem_unipotentAtSubfunctor_obj_iff, Lift.coe_map_apply_sub_one_pow, ← Matrix.ext_iff]
      at h₁ h₂
    refine mem_unipotentAtSubfunctor_obj_iff.mpr
      (Matrix.ext fun i j ↦ pullback_ext f g' hg' ?_ ?_)
    · simpa only [Matrix.map_apply, Matrix.zero_apply, map_zero] using h₁ i j
    · simpa only [Matrix.map_apply, Matrix.zero_apply, map_zero] using h₂ i j
  smul_mem' {A} a ρ hρ := by
    rw [mem_unipotentAtSubfunctor_obj_iff] at hρ ⊢
    have h : ((a • ρ) g : Matrix n n A.obj.left) - 1 =
        ((a : GL n A.obj.left) : Matrix n n A.obj.left) *
          ((ρ g : Matrix n n A.obj.left) - 1) *
            (((a : GL n A.obj.left)⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left) := by
      rw [Lift.smul_apply, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [h, Units.conj_pow, hρ, mul_zero, zero_mul]

/-- A lift satisfies `unipotentAt g m h` exactly when `(ρ g - 1) ^ m = 0`. -/
@[simp]
theorem mem_unipotentAt_obj_iff {g : G} {m : ℕ} {h : ((ρbar g : Matrix n n k) - 1) ^ m = 0}
    {ρ : Lift ρbar A} :
    ρ ∈ (unipotentAt Λ g m h).obj A ↔ ((ρ g : Matrix n n A.obj.left) - 1) ^ m = 0 :=
  mem_unipotentAtSubfunctor_obj_iff

/-- Pulling back the lifts unipotent at `x` along `ι` gives the lifts unipotent at `ι x`. -/
@[simp]
theorem comap_unipotentAt {H : Type*} [Monoid H] [TopologicalSpace H] (ι : H →ₜ* G) (x : H)
    (m : ℕ) (h : ((ρbar (ι x) : Matrix n n k) - 1) ^ m = 0) :
    (unipotentAt Λ (ρbar := ρbar.comp (ι : H →* G)) x m h).comap ι = unipotentAt Λ (ι x) m h :=
  ext fun _ _ ↦ by simp

/-- A continuous lift to a complete coefficient ring satisfies `unipotentAt g m h` exactly when
`(ρ g - 1) ^ m = 0`. -/
@[simp high]
theorem mem_unipotentAt_continuousLiftSubfunctor_obj_iff {C : CompleteLocalAlg Λ k} {g : G} {m : ℕ}
    {h : ((ρbar g : Matrix n n k) - 1) ^ m = 0} {ρ : ContinuousLift ρbar C} :
    ρ ∈ (unipotentAt Λ g m h).continuousLiftSubfunctor.obj C ↔
      ((ρ g : Matrix n n C.obj.left) - 1) ^ m = 0 := by
  have key (l : ℕ) (f : C.obj.left →ₐ[Λ] (C.truncation l).obj.left)
      (hf : ∀ x, f x = Ideal.Quotient.mk (IsLocalRing.maximalIdeal C.obj.left ^ (l + 1)) x) :
      ((ρ.truncation l g : Matrix n n (C.truncation l).obj.left) - 1) ^ m =
        (((ρ g : Matrix n n C.obj.left) - 1) ^ m).map f := by
    rw [ρ.coe_truncation_apply l g f hf, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply,
      map_pow, map_sub, map_one]
  simp only [mem_continuousLiftSubfunctor_obj_iff, mem_unipotentAt_obj_iff]
  refine ⟨fun hρ ↦ ?_, fun hρ l ↦ ?_⟩
  · ext i j
    refine CompleteLocalAlg.eq_of_forall_algHom_truncation_eq fun l f hf ↦ ?_
    simpa using (congrFun₂ (key l f hf) i j).symm.trans (congrFun₂ (hρ l) i j)
  · obtain ⟨f, hf⟩ := C.exists_algHom_truncation_apply_eq_mk l
    rw [key l f hf, hρ]
    -- The carrier of the truncation is the quotient ring by definition.
    exact Matrix.map_zero _ (map_zero _)

end DeformationProblem

end TauCeti.Deformation
