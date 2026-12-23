/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Cutting an algebra map by a commuting idempotent

If an idempotent commutes with the image of an algebra map, multiplication by it restricts
the map to a unital map into its corner (`IsIdempotentElem.algHomMul`), or between corners
(`IsIdempotentElem.cornerAlgHomMul`). This constructs scalar actions on modules cut out
by a second, commuting block projection.
-/

public section

namespace IsIdempotentElem

section NonUnital

variable {A B F : Type*} [NonUnitalNonAssocSemiring A] [NonUnitalSemiring B]
  [FunLike F A B] [NonUnitalRingHomClass F A B] {q : B}
  (hq : IsIdempotentElem q) (f : F) (hc : ∀ a, Commute (f a) q)

/-- Multiplication by a commuting idempotent preserves a nonunital ring map's operations. -/
def nonUnitalRingHomMul : A →ₙ+* B where
  toFun a := f a * q
  map_mul' a b := by rw [(hc b).symm.mul_mul_mul_comm, ← map_mul, hq.eq]
  map_zero' := by simp
  map_add' a b := by rw [map_add, add_mul]

/-- The nonunital cut map multiplies the original image by the idempotent. -/
@[simp]
theorem nonUnitalRingHomMul_apply (a : A) : hq.nonUnitalRingHomMul f hc a = f a * q := (rfl)

end NonUnital

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B] {e : A} {q : B}
  (he : IsIdempotentElem e) (hq : IsIdempotentElem q)
  (f : A →ₐ[R] B) (hc : ∀ a, Commute (f a) q)

/-- Restrict an algebra map to a source corner, and cut its image by an idempotent commuting
with the entire image. The target unit is `f e * q`. -/
def cornerAlgHomMul : he.Corner →ₐ[R] ((he.map f).mul_of_commute (hc e) hq).Corner where
  __ := he.cornerMap ((he.map f).mul_of_commute (hc e) hq) (hq.nonUnitalRingHomMul f hc)
    (hq.nonUnitalRingHomMul_apply f hc e)
  commutes' r := Subtype.ext <|
    (he.val_cornerMap ((he.map f).mul_of_commute (hc e) hq) (hq.nonUnitalRingHomMul f hc)
      (hq.nonUnitalRingHomMul_apply f hc e) (algebraMap R he.Corner r)).trans (by
        rw [Corner.val_algebraMap, Corner.val_algebraMap, nonUnitalRingHomMul_apply,
          map_smul, smul_mul_assoc])

/-- The corner map is the original map followed by multiplication by the second idempotent. -/
@[simp]
theorem val_cornerAlgHomMul_apply (x : he.Corner) :
    (he.cornerAlgHomMul hq f hc x).val = f x.val * q :=
  he.val_cornerMap _ _ _ x

section

variable {q : B} (hq : IsIdempotentElem q) (f : A →ₐ[R] B) (hc : ∀ a, Commute (f a) q)

/-- Cut an algebra map by an idempotent commuting with its entire image: the unital map
`a ↦ f a * q` into the corner `qBq`, whose unit is `q`. -/
def algHomMul : A →ₐ[R] hq.Corner where
  toFun a := ⟨f a * q, (Subsemigroup.mem_corner_iff hq).mpr
    ⟨by rw [← mul_assoc, ← (hc a).eq, mul_assoc, hq.eq], by rw [mul_assoc, hq.eq]⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext ((hq.nonUnitalRingHomMul f hc).map_mul a b)
  map_zero' := Subtype.ext ((hq.nonUnitalRingHomMul f hc).map_zero)
  map_add' a b := Subtype.ext ((hq.nonUnitalRingHomMul f hc).map_add a b)
  commutes' r := Subtype.ext (by simp [Algebra.smul_def])

/-- The cut map is the original map followed by multiplication by the idempotent. -/
@[simp]
theorem val_algHomMul_apply (a : A) : (hq.algHomMul f hc a).val = f a * q := (rfl)

end

end IsIdempotentElem
