/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Algebra.Bilinear

/-!
# Multiplication on the enveloping algebra of a commutative algebra

An `S`-bimodule on which `R` acts centrally is a module over the enveloping algebra `S ⊗[R] Sᵐᵒᵖ`
of the `R`-algebra `S`. For the bimodule `S` itself this action is Mathlib's
`AlgHom.mulLeftRight R S`, and acting on `1 : S` is the multiplication map `a ⊗ₜ op b ↦ a * b`.
When `S` is commutative, the multiplication map is a homomorphism of `R`-algebras,
`Algebra.TensorProduct.lmulOp`, whose underlying linear map is `TauCeti.LinearMap.mulUnop' R S`
(`Algebra.TensorProduct.lmulOp_toLinearMap`). It corresponds to Mathlib's
`Algebra.TensorProduct.lmul'` under the identification of `S` with `Sᵐᵒᵖ`, and restricts to the
identity on the left factor and to `unop` on the right factor
(`Algebra.TensorProduct.lmulOp_comp_includeLeft`, `Algebra.TensorProduct.lmulOp_comp_includeRight`).
-/

public section

open MulOpposite TensorProduct

namespace Algebra.TensorProduct

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- For a commutative `R`-algebra `S`, **multiplication as an algebra homomorphism** from the
enveloping algebra: `a ⊗ₜ op b ↦ a * b`. -/
noncomputable def lmulOp : S ⊗[R] Sᵐᵒᵖ →ₐ[R] S :=
  (lmul' R).comp (congr AlgEquiv.refl (AlgEquiv.toOpposite R S).symm).toAlgHom

variable {R S}

@[simp]
theorem lmulOp_apply_tmul (a : S) (b : Sᵐᵒᵖ) : lmulOp R S (a ⊗ₜ b) = a * b.unop := by
  simp [lmulOp]

/-- The underlying linear map of `lmulOp R S` is `TauCeti.LinearMap.mulUnop' R S`. -/
theorem lmulOp_toLinearMap : (lmulOp R S).toLinearMap = TauCeti.LinearMap.mulUnop' R S :=
  _root_.TensorProduct.ext' fun _ _ ↦ by simp

/-- The multiplication map is the identity on the left factor `S`. -/
@[simp]
theorem lmulOp_comp_includeLeft : (lmulOp R S).comp includeLeft = AlgHom.id R S :=
  AlgHom.ext fun _ ↦ by simp

/-- The multiplication map is `unop` on the right factor `Sᵐᵒᵖ`. -/
@[simp]
theorem lmulOp_comp_includeRight :
    (lmulOp R S).comp includeRight = ((AlgEquiv.toOpposite R S).symm : Sᵐᵒᵖ →ₐ[R] S) :=
  AlgHom.ext fun _ ↦ by simp

/-- Under the identification of `S` with `Sᵐᵒᵖ`, the multiplication map of the enveloping algebra
is the multiplication map `S ⊗[R] S → S`. -/
theorem lmulOp_congr_refl_toOpposite (x : S ⊗[R] S) :
    lmulOp R S (congr (AlgEquiv.refl : S ≃ₐ[R] S) (AlgEquiv.toOpposite R S) x) = lmul' R x := by
  induction x with
  | tmul a b => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The multiplication map is the action of the enveloping algebra on `1 : S`. -/
theorem lmulOp_apply_eq_mulLeftRight (x : S ⊗[R] Sᵐᵒᵖ) :
    lmulOp R S x = AlgHom.mulLeftRight R S x 1 := by
  induction x with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The multiplication map of the enveloping algebra is surjective. -/
theorem lmulOp_surjective : Function.Surjective (lmulOp R S) :=
  fun a ↦ ⟨a ⊗ₜ 1, by simp⟩

end Algebra.TensorProduct
