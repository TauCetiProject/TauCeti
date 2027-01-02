/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# The inclusion of a corner in the algebra or in a larger corner

Let `e` be an idempotent of a nonunital algebra `A`. The inclusion of the corner `eAe` in `A` is a
homomorphism of nonunital algebras. If `f` is an idempotent with `e f = e = f e`, then `eAe` is
contained in `fAf`, and this inclusion is one too. They are not unital in general: the unit of `eAe`
goes to `e`.

## Main definitions

* `IsIdempotentElem.cornerSubtype`: the homomorphism `eAe → A`.
* `IsIdempotentElem.cornerInclusion`: the homomorphism `eAe → fAf`.
-/

public section

namespace IsIdempotentElem

variable (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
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

end IsIdempotentElem
