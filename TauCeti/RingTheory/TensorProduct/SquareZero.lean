/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.TensorProduct.Mul

/-!
# Tensor products of square-zero linear maps with commuting linear maps

Let `B` and `H` be non-unital non-associative `R`-algebras, let `f : M →ₗ[R] B` be a linear map
all of whose values square to zero, and let `g : N →ₗ[R] H` be a linear map whose values commute
with each other. Then `TensorProduct.map f g : M ⊗[R] N → B ⊗[R] H` again has square-zero values.
Expanding `f (m + m') * f (m + m') = 0` shows that the values of `f` anticommute:
`f m * f m' + f m' * f m = 0`. This alone makes the values of `TensorProduct.map f g` anticommute,
since for pure tensors
`(f m ⊗ g n) * (f m' ⊗ g n') + (f m' ⊗ g n') * (f m ⊗ g n)
  = (f m * f m' + f m' * f m) ⊗ (g n * g n') = 0`.
This step uses `g n' * g n = g n * g n'`, which is why the values of `g` are assumed to commute.
The cross terms in the square of a sum therefore vanish. Neither unitality, associativity nor
additive inverses are needed in `B` or `H`.

If `H` is commutative, `g` can be the identity of `H`, and the result is about `f.rTensor H`.

In the unital associative case `[CommSemiring H] [Algebra R H]`, with `B = ExteriorAlgebra R M'`,
this supplies the hypothesis of `ExteriorAlgebra.lift`. A linear map `u : M →ₗ[R] M' ⊗[R] H`
followed by `(ExteriorAlgebra.ι R).rTensor H` therefore extends to an algebra homomorphism
`ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M' ⊗[R] H`. The coaction of the exterior algebra
of a comodule over a commutative bialgebra is built this way.

## Main results

* `TensorProduct.map_mul_add_mul_swap_eq_zero`: if the values of `f` anticommute, meaning that
  `a * b + b * a = 0` for any two of them, and the values of `g` commute, then the values of
  `TensorProduct.map f g` anticommute.
* `TensorProduct.map_mul_self_eq_zero`: if the values of `f` square to zero and the values of `g`
  commute, then the values of `TensorProduct.map f g` square to zero.
* `TauCeti.rTensor_mul_self_eq_zero`: square-zero values persist after tensoring on the right
  with a commutative non-unital non-associative algebra.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R M N B H : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
  [NonUnitalNonAssocSemiring B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
  [NonUnitalNonAssocSemiring H] [Module R H] [SMulCommClass R H H] [IsScalarTower R H H]
  {f : M →ₗ[R] B} {g : N →ₗ[R] H}

/-- If any two values `a, b` of `f` satisfy `a * b + b * a = 0` and the values of `g` commute, then
any two values `a, b` of `TensorProduct.map f g` satisfy `a * b + b * a = 0`. -/
theorem map_mul_add_mul_swap_eq_zero (hf : ∀ m m', f m * f m' + f m' * f m = 0)
    (hg : ∀ n n', Commute (g n) (g n')) (x y : M ⊗[R] N) :
    map f g x * map f g y + map f g y * map f g x = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, add_mul, mul_add, add_add_add_comm, h₁, h₂, add_zero]
  | tmul m n =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, mul_add, add_mul, add_add_add_comm, h₁, h₂, add_zero]
    | tmul m' n' =>
      rw [map_tmul, map_tmul]
      exact Algebra.TensorProduct.tmul_anticommute_of_left (hf m m') (hg n n')

/-- If every value of `f` squares to zero and the values of `g` commute, then every value of
`TensorProduct.map f g` squares to zero. -/
theorem map_mul_self_eq_zero (hf : ∀ m, f m * f m = 0) (hg : ∀ n n', Commute (g n) (g n'))
    (x : M ⊗[R] N) : map f g x * map f g x = 0 := by
  have hanti (m m' : M) : f m * f m' + f m' * f m = 0 := by
    simpa [add_mul, mul_add, hf, add_comm] using hf (m + m')
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [hf]
  | add x y hx hy =>
    simp [add_mul, mul_add, hx, hy, map_mul_add_mul_swap_eq_zero hanti hg]

end TensorProduct

namespace TauCeti

variable {R M B H : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [NonUnitalNonAssocSemiring B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
  [NonUnitalNonAssocCommSemiring H] [Module R H] [SMulCommClass R H H] [IsScalarTower R H H]

/-- If every value of `f` squares to zero, so does every value of `f.rTensor H`, for `H` a
commutative non-unital non-associative `R`-algebra. -/
theorem rTensor_mul_self_eq_zero {f : M →ₗ[R] B} (hf : ∀ m, f m * f m = 0) (x : M ⊗[R] H) :
    f.rTensor H x * f.rTensor H x = 0 := by
  rw [LinearMap.rTensor_def]
  exact TensorProduct.map_mul_self_eq_zero hf (fun _ _ ↦ Commute.all _ _) x

end TauCeti
