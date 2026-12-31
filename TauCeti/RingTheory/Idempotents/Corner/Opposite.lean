/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.Algebra.Group.Idempotent
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Corners in the opposite ring

For an idempotent `e` of an `R`-algebra `A`, `op e` is an idempotent of `Aᵐᵒᵖ`, and the corner of
`Aᵐᵒᵖ` at `op e` is the opposite of the corner of `A` at `e`.

## Main definitions

* `IsIdempotentElem.cornerOpAlgEquiv`: the corner of `Aᵐᵒᵖ` at `op e` is `(eAe)ᵐᵒᵖ`, as
  `R`-algebras.
* `IsIdempotentElem.cornerAlgEquivToOpposite`: an algebra anti-automorphism fixing an idempotent
  restricts to its corner.

## Main results

* `IsIdempotentElem.isLocalRing_corner_op`: a local corner remains local in the opposite semiring.
* `IsIdempotentElem.isNoetherianRing_corner_mulOpposite`: the corner of a right Noetherian
  semiring at any idempotent is right Noetherian.
-/

public section

universe u v

open MulOpposite

namespace IsIdempotentElem

variable (R : Type v) [CommSemiring R] {A : Type u} [Semiring A] [Algebra R A] {e : A}

/-- **The corner of the opposite ring.** For an idempotent `e` of an `R`-algebra `A`, the corner of
`Aᵐᵒᵖ` at `op e` is the opposite of the corner of `A` at `e`, by `c ↦ op (unop c)`. -/
def cornerOpAlgEquiv (he : IsIdempotentElem e) (he' : IsIdempotentElem (op e)) :
    he'.Corner ≃ₐ[R] he.Cornerᵐᵒᵖ where
  toFun c := op ⟨unop c.val, (Subsemigroup.mem_corner_iff he).2
    ⟨congrArg unop (he'.corner_val_mul c), congrArg unop (he'.mul_corner_val c)⟩⟩
  invFun c := ⟨op (unop c).val, (Subsemigroup.mem_corner_iff he').2
    ⟨congrArg op (he.corner_val_mul (unop c)), congrArg op (he.mul_corner_val (unop c))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `IsIdempotentElem.cornerOpAlgEquiv` keeps the underlying element. -/
@[simp]
theorem val_unop_cornerOpAlgEquiv_apply (he : IsIdempotentElem e) (he' : IsIdempotentElem (op e))
    (c : he'.Corner) : (unop (cornerOpAlgEquiv R he he' c)).val = unop c.val :=
  (rfl)

/-- The inverse of `IsIdempotentElem.cornerOpAlgEquiv` keeps the underlying element. -/
@[simp]
theorem val_cornerOpAlgEquiv_symm_apply (he : IsIdempotentElem e) (he' : IsIdempotentElem (op e))
    (c : he.Cornerᵐᵒᵖ) : ((cornerOpAlgEquiv R he he').symm c).val = op (unop c).val :=
  (rfl)

section Restriction

variable {R} (he : IsIdempotentElem e) (f : A ≃ₐ[R] Aᵐᵒᵖ) (h : f e = op e)

/-- An algebra anti-automorphism fixing an idempotent restricts to its corner. -/
def cornerAlgEquivToOpposite : he.Corner ≃ₐ[R] he.Cornerᵐᵒᵖ :=
  (he.cornerAlgEquiv he.op f h).trans (he.cornerOpAlgEquiv R he.op)

/-- The underlying value of a corner element after restriction is its ambient image. -/
@[simp]
theorem val_unop_cornerAlgEquivToOpposite_apply (x : he.Corner) :
    (unop (he.cornerAlgEquivToOpposite f h x)).val = unop (f x.val) := by
  rw [cornerAlgEquivToOpposite, AlgEquiv.trans_apply, val_unop_cornerOpAlgEquiv_apply,
    val_cornerAlgEquiv_apply]

/-- The inverse of the restricted anti-automorphism acts by its ambient inverse. -/
@[simp]
theorem val_cornerAlgEquivToOpposite_symm_apply (x : he.Cornerᵐᵒᵖ) :
    ((he.cornerAlgEquivToOpposite f h).symm x).val = f.symm (op (unop x).val) := by
  rw [cornerAlgEquivToOpposite, AlgEquiv.symm_trans_apply,
    val_cornerAlgEquiv_symm_apply, val_cornerOpAlgEquiv_symm_apply]

/-- An involutive algebra anti-automorphism remains involutive on the corner. -/
theorem cornerAlgEquivToOpposite_unop_cornerAlgEquivToOpposite (hf : ∀ x, f (unop (f x)) = op x)
    (x : he.Corner) :
    he.cornerAlgEquivToOpposite f h (unop (he.cornerAlgEquivToOpposite f h x)) = op x := by
  apply unop_injective
  apply Subtype.ext
  simp [hf]

/-- Compression commutes with an algebra anti-automorphism fixing the idempotent. -/
@[simp]
theorem cornerAlgEquivToOpposite_compress (x : A) :
    he.cornerAlgEquivToOpposite f h (he.compress x) = op (he.compress (unop (f x))) := by
  apply unop_injective
  apply Subtype.ext
  simp [val_compress, h, mul_assoc]

end Restriction

/-- A local corner remains local in the opposite semiring. -/
theorem isLocalRing_corner_op (he : IsIdempotentElem e) [IsLocalRing he.Corner] :
    IsLocalRing he.op.Corner :=
  (he.cornerOpAlgEquiv ℕ he.op).symm.toRingEquiv.isLocalRing

/-- The corner of a right Noetherian semiring at any idempotent is right Noetherian. -/
theorem isNoetherianRing_corner_mulOpposite {A : Type*} [Semiring A] {e : A}
    (he : IsIdempotentElem e) [IsNoetherianRing Aᵐᵒᵖ] :
    IsNoetherianRing he.Cornerᵐᵒᵖ := by
  have hop : IsIdempotentElem (op e) := congrArg op he.eq
  have := hop.isNoetherianRing_corner
  exact isNoetherianRing_of_ringEquiv _ (he.cornerOpAlgEquiv ℕ hop).toRingEquiv

end IsIdempotentElem
