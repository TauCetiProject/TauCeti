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
the map to a unital map between corners. This constructs scalar actions on modules cut out
by a second, commuting block projection.
-/

public section

namespace IsIdempotentElem

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B] {e : A} {q : B}
  (he : IsIdempotentElem e) (hq : IsIdempotentElem q)
  (f : A →ₐ[R] B) (hc : ∀ a, Commute (f a) q)

/-- Restrict an algebra map to a source corner, and cut its image by an idempotent commuting
with the entire image. The target unit is `f e * q`. -/
def cornerAlgHomMul : he.Corner →ₐ[R] ((he.map f).mul_of_commute (hc e) hq).Corner where
  toFun x := ⟨f x.val * q,
    (Subsemigroup.mem_corner_iff ((he.map f).mul_of_commute (hc e) hq)).mpr ⟨by
    rw [(hc x.val).symm.mul_mul_mul_comm, ← map_mul, he.mul_corner_val, hq.eq], by
    rw [(hc e).symm.mul_mul_mul_comm, ← map_mul, he.corner_val_mul, hq.eq]⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    -- The structure field contains raw subtypes, before the corner coercion lemmas apply.
    change f (x.val * y.val) * q = (f x.val * q) * (f y.val * q)
    rw [(hc y.val).symm.mul_mul_mul_comm, ← map_mul, hq.eq])
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    -- The structure field contains raw subtypes, before the corner coercion lemmas apply.
    change f (x.val + y.val) * q = f x.val * q + f y.val * q
    rw [map_add, add_mul])
  commutes' r := Subtype.ext (by simp)

/-- The corner map is the original map followed by multiplication by the second idempotent. -/
@[simp]
theorem val_cornerAlgHomMul_apply (x : he.Corner) :
    (he.cornerAlgHomMul hq f hc x).val = f x.val * q := (rfl)

end IsIdempotentElem
