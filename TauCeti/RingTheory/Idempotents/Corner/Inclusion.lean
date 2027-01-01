/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# The inclusion of a corner in a larger one

Let `e` and `f` be idempotents of a nonunital algebra `A` with `e f = e = f e`. Then the corner
`eAe` is contained in `fAf`. The inclusion is a homomorphism of nonunital algebras. It is not
unital: it sends the unit of `eAe` to `e`, which is an idempotent of `fAf`.

## Main definitions

* `IsIdempotentElem.cornerInclusion`: the homomorphism `eAe → fAf`.
-/

public section

namespace IsIdempotentElem

variable (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {e f g : A} (he : IsIdempotentElem e)
  (hf : IsIdempotentElem f) (hg : IsIdempotentElem g)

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
