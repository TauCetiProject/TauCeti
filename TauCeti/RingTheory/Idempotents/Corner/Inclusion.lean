/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# The inclusion of a corner in the algebra or in a larger corner

Let `e` be an idempotent of a nonunital algebra `A`. The inclusion of the corner `eAe` in `A` is a
homomorphism of nonunital algebras. If `f` is an idempotent with `e f = e = f e`, then `eAe` is
contained in `fAf`, and this inclusion is one too. They are not unital in general: the unit of `eAe`
goes to `e`.

If `A` is unital and `1 = ∑ xᵢ e yᵢ`, there is a homomorphism `a ↦ (e yᵢ a xⱼ e)ᵢⱼ` in the other
direction, from `A` to matrices over `eAe`. Its composites with the inclusion, in either order, have
the form `a ↦ (uᵢ a vⱼ)ᵢⱼ` with `∑ vᵢ uᵢ = 1`.

## Main definitions

* `IsIdempotentElem.cornerSubtype`: the homomorphism `eAe → A`.
* `IsIdempotentElem.cornerInclusion`: the homomorphism `eAe → fAf`.
* `IsIdempotentElem.fullCornerMatrixHom`: the homomorphism from `A` to matrices over `eAe`, for
  `1 = ∑ xᵢ e yᵢ`.
-/

public section

namespace IsIdempotentElem

section Inclusion

variable (R : Type*) {A : Type*} [Semiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {e f g : A} (he : IsIdempotentElem e)
  (hf : IsIdempotentElem f) (hg : IsIdempotentElem g)

/-- **The inclusion `eAe → A`** of the corner of an idempotent, as a homomorphism of nonunital
algebras. As a linear map it is `IsIdempotentElem.cornerValLinearMap`. -/
def cornerSubtype : he.Corner →ₙₐ[R] A where
  __ := he.cornerValLinearMap (R := R)
  map_zero' := map_zero (he.cornerValLinearMap (R := R))
  map_mul' x y := by simp

@[simp]
theorem cornerSubtype_apply (x : he.Corner) : he.cornerSubtype R x = x.val :=
  he.cornerValLinearMap_apply x

theorem cornerSubtype_injective : Function.Injective (he.cornerSubtype R) := fun x y h ↦
  Subtype.ext <| by simpa using h

/-- **The inclusion `eAe → fAf`** for idempotents with `e f = e = f e`, as a homomorphism of
nonunital algebras. -/
def cornerInclusion (hef : e * f = e) (hfe : f * e = e) : he.Corner →ₙₐ[R] hf.Corner where
  toFun x := ⟨x.val, (Subsemigroup.mem_corner_iff hf).2
    ⟨by rw [← he.mul_corner_val x, ← mul_assoc, hfe],
      by rw [← he.corner_val_mul x, mul_assoc, hef]⟩⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem val_cornerInclusion_apply (hef : e * f = e) (hfe : f * e = e) (x : he.Corner) :
    (he.cornerInclusion R hf hef hfe x).val = x.val :=
  (rfl)

@[simp]
theorem cornerSubtype_comp_cornerInclusion (hef : e * f = e) (hfe : f * e = e) :
    (hf.cornerSubtype R).comp (he.cornerInclusion R hf hef hfe) = he.cornerSubtype R :=
  NonUnitalAlgHom.ext fun x ↦ by simp

theorem cornerInclusion_injective (hef : e * f = e) (hfe : f * e = e) :
    Function.Injective (he.cornerInclusion R hf hef hfe) := fun x y h ↦
  Subtype.ext <| by simpa using congrArg Subtype.val h

@[simp]
theorem cornerInclusion_self : he.cornerInclusion R he he.eq he.eq = .id R he.Corner :=
  NonUnitalAlgHom.ext fun x ↦ Subtype.ext <| by simp

/-- Inclusions of corners compose. -/
@[simp]
theorem cornerInclusion_cornerInclusion (hef : e * f = e) (hfe : f * e = e) (hfg : f * g = f)
    (hgf : g * f = f) (x : he.Corner) :
    hf.cornerInclusion R hg hfg hgf (he.cornerInclusion R hf hef hfe x) =
      he.cornerInclusion R hg (by rw [← hef, mul_assoc, hfg]) (by rw [← hfe, ← mul_assoc, hgf]) x :=
  Subtype.ext <| by simp

end Inclusion

section FullCorner

variable {R : Type*} {A ι : Type*} [Semiring R] [Semiring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] {e : A} (he : IsIdempotentElem e) [Fintype ι] {x y : ι → A}

variable (R) in
/-- **The homomorphism from an algebra to matrices over a full corner.** For `1 = ∑ xᵢ e yᵢ`, it is
the homomorphism of nonunital algebras `a ↦ (e yᵢ a xⱼ e)ᵢⱼ` from `A` to matrices over `eAe`. -/
def fullCornerMatrixHom (h : ∑ i, x i * e * y i = 1) : A →ₙₐ[R] Matrix ι ι he.Corner where
  toFun a := .of fun i j ↦ he.compress (y i * a * x j)
  map_smul' r a := by ext; simp [mul_smul_comm, smul_mul_assoc]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add, add_mul]
  map_mul' a b := by
    ext i k
    have key : y i * (a * b) * x k = ∑ j, y i * a * x j * e * (y j * b * x k) := by
      calc _ = y i * a * (∑ j, x j * e * y j) * b * x k := by rw [h, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    refine Subtype.ext ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Corner.val_sum, Corner.val_mul, val_compress, key,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc, he.mul_self_mul]

@[simp]
theorem fullCornerMatrixHom_apply_apply (h : ∑ i, x i * e * y i = 1) (a : A) (i j : ι) :
    he.fullCornerMatrixHom R h a i j = he.compress (y i * a * x j) :=
  (rfl)

/-- The homomorphism to matrices over `eAe` followed by the inclusion of `eAe` in `A` has the
entries `uᵢ a vⱼ`, with `uᵢ = e yᵢ` and `vⱼ = xⱼ e`. -/
theorem val_fullCornerMatrixHom_apply_apply (h : ∑ i, x i * e * y i = 1) (a : A) (i j : ι) :
    (he.fullCornerMatrixHom R h a i j).val = e * y i * a * (x j * e) := by
  simp [mul_assoc]

/-- The inclusion of `eAe` in `A` followed by the homomorphism to matrices over `eAe` has the
entries `uᵢ a vⱼ`, with `uᵢ = e yᵢ e` and `vⱼ = e xⱼ e` in `eAe`. -/
theorem fullCornerMatrixHom_val_apply_apply (h : ∑ i, x i * e * y i = 1) (a : he.Corner) (i j : ι) :
    he.fullCornerMatrixHom R h a.val i j = he.compress (y i) * a * he.compress (x j) := by
  have h₁ (z : A) : e * (a.val * z) = a.val * z := by rw [← mul_assoc, he.mul_corner_val]
  have h₂ (z : A) : a.val * (e * z) = a.val * z := by rw [← mul_assoc, he.corner_val_mul]
  exact Subtype.ext <| by simp [mul_assoc, h₁, h₂]

/-- The elements `e xᵢ e` and `e yᵢ e` of `eAe` satisfy `∑ (e xᵢ e) (e yᵢ e) = 1`. -/
theorem sum_compress_mul_compress (h : ∑ i, x i * e * y i = 1) :
    ∑ i, he.compress (x i) * he.compress (y i) = 1 := by
  have key := congr(e * $h * e)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_one, he.eq] at key
  exact Subtype.ext <| by
    simpa only [Corner.val_sum, Corner.val_mul, val_compress, Corner.val_one, mul_assoc,
      he.mul_self_mul] using key

end FullCorner

end IsIdempotentElem
