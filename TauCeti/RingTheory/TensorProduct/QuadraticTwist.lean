/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Ring.Int.Units

/-!
# Quadratic twists of the action on a scalar extension

Let `w` be an involution of an `F`-algebra `A`, and `δ` a sign character of the automorphisms
of an `F`-algebra `M`. The twisted action on `A ⊗[F] M` applies `g` to the coefficients in `M`
and, when `δ g = -1`, also applies `w` to `A`. This gives the descent action for a quadratic
twist when `M/F` is Galois. Maps intertwining the involutions remain equivariant after twisting,
as needed for quotient maps between cyclic covers with a reflection.
-/

public section

open TensorProduct Algebra.TensorProduct

namespace AlgEquiv

variable {F A M : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
  [Semiring M] [Algebra F M] (w : A ≃ₐ[F] A) (hw : w * w = 1)
  (δ : (M ≃ₐ[F] M) →* ℤˣ)

/-- The action on a scalar extension twisted by the involution `w` along the character `δ`. -/
noncomputable def quadraticTwistAction : (M ≃ₐ[F] M) →* (A ⊗[F] M ≃ₐ[F] A ⊗[F] M) where
  toFun g := Algebra.TensorProduct.congr (if δ g = 1 then 1 else w) g
  map_one' := by
    simp only [map_one, ↓reduceIte]
    exact congr_refl
  map_mul' g h := by
    have hmul : (if δ (g * h) = 1 then 1 else w) =
        (if δ g = 1 then 1 else w) * (if δ h = 1 then 1 else w) := by
      rw [map_mul]
      rcases Int.units_eq_one_or (δ g) with hg | hg <;>
        rcases Int.units_eq_one_or (δ h) with hh | hh <;> simp [hg, hh, hw]
    rw [hmul]
    exact Algebra.TensorProduct.congr_trans _ _ h g

/-- The two factors of the twisted automorphism: the involution cocycle and the original
coefficient automorphism. -/
theorem quadraticTwistAction_apply (g : M ≃ₐ[F] M) :
    w.quadraticTwistAction hw δ g = Algebra.TensorProduct.congr (if δ g = 1 then 1 else w) g :=
  (rfl)

/-- On a pure tensor the sign controls the first factor, while `g` acts on the second. -/
@[simp]
theorem quadraticTwistAction_tmul (g : M ≃ₐ[F] M) (x : A) (c : M) :
    w.quadraticTwistAction hw δ g (x ⊗ₜ[F] c) = (if δ g = 1 then x else w x) ⊗ₜ[F] g c := by
  by_cases h : δ g = 1 <;> simp [quadraticTwistAction_apply, h, congr_apply]

/-- The original involution commutes with the twisted action after scalar extension. -/
theorem commute_quadraticTwistAction (g : M ≃ₐ[F] M) :
    Commute (w.quadraticTwistAction hw δ g) (Algebra.TensorProduct.congr w (1 : M ≃ₐ[F] M)) := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine Algebra.TensorProduct.ext' fun x c ↦ ?_
  simp [AlgEquiv.mul_apply, congr_apply, apply_ite]

/-- A map intertwining two involutions intertwines their twists by the same character. -/
theorem quadraticTwistAction_map {B : Type*} [Semiring B] [Algebra F B]
    (v : B ≃ₐ[F] B) (hv : v * v = 1) (f : A →ₐ[F] B) (hf : ∀ x, f (w x) = v (f x))
    (g : M ≃ₐ[F] M) (z : A ⊗[F] M) :
    v.quadraticTwistAction hv δ g (Algebra.TensorProduct.map f (AlgHom.id F M) z) =
      Algebra.TensorProduct.map f (AlgHom.id F M) (w.quadraticTwistAction hw δ g z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x c => simp [apply_ite, hf]

end AlgEquiv
