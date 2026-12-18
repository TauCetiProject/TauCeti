/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Products of pure tensors

In the tensor product `A ⊗[R] B` of commutative `R`-algebras, a finite product of pure tensors
is the pure tensor of the products: `∏ i ∈ s, a i ⊗ₜ b i = (∏ i ∈ s, a i) ⊗ₜ ∏ i ∈ s, b i`.
This is the multiplicative counterpart of `TensorProduct.sum_tmul` and `TensorProduct.tmul_sum`,
and extends `Algebra.TensorProduct.tmul_pow` from powers to products. For ordered list products
neither factor needs to be commutative, and an ordered product of finite sums of pure tensors
expands over all choices of summands (`TauCeti.list_prod_ofFn_sum_tmul`). Likewise,
multiplying two adjacent entries of a tuple of pure tensors (`Fin.contractNth`) multiplies the
adjacent entries of both factor tuples.
Commuting the factors turns the action of `a : A` on `A ⊗[R] B` into multiplication by `1 ⊗ₜ a`
(`Algebra.TensorProduct.comm_smul_left`).

For families `e` of `A` and `f` of `B` the family `e t ⊗ₜ f u` is orthogonal when both are
(`Algebra.TensorProduct.tmul_mul_tmul_eq_zero_of_ne`) and sums to `1` when both do
(`Algebra.TensorProduct.sum_tmul_eq_one`).

Multiplying `a ⊗ₜ b` by `k : ℕ` scales the right factor (`Algebra.TensorProduct.natCast_mul_tmul`),
so `k * (a ⊗ₜ k⁻¹) = a ⊗ₜ 1` when `(k : B) ≠ 0` in a division semiring `B`
(`Algebra.TensorProduct.natCast_mul_tmul_natCast_inv`; in particular for `k = n !` when `B` has
characteristic zero, `Algebra.TensorProduct.factorial_mul_tmul_factorial_inv`). Consequently, if
`(p : A) = 0` while `(p : B) ≠ 0`, then `A ⊗[R] B` is a subsingleton
(`Algebra.TensorProduct.subsingleton_of_natCast_eq_zero`).

For any `A ⊗[R] B`-algebra `Q` forming scalar towers with both `A` and `B`,
`TauCeti.algebraMap_tensorProduct_tmul` expands `algebraMap (A ⊗[R] B) Q (a ⊗ₜ b)` as the product
`algebraMap A Q a * algebraMap B Q b`.
-/

public section

open TensorProduct

/-- The ordered product of pure tensors is the pure tensor of the ordered products.
Neither algebra is required to be commutative. -/
@[simp]
theorem List.prod_map_tmul {R A B ι : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (l : List ι) (a : ι → A) (b : ι → B) :
    (l.map fun i ↦ a i ⊗ₜ[R] b i).prod = (l.map a).prod ⊗ₜ[R] (l.map b).prod := by
  induction l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons i l ih => simp only [List.map_cons, List.prod_cons, ih,
      Algebra.TensorProduct.tmul_mul_tmul]

/-- Multiplying two adjacent entries of a tuple of pure tensors multiplies the adjacent entries of
both factor tuples. Neither algebra is required to be commutative. -/
@[simp]
theorem Algebra.TensorProduct.contractNth_tmul {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] {n : ℕ} (j : Fin (n + 1)) (a : Fin (n + 1) → A)
    (b : Fin (n + 1) → B) (i : Fin n) :
    Fin.contractNth j (· * ·) (fun k ↦ a k ⊗ₜ[R] b k) i =
      Fin.contractNth j (· * ·) a i ⊗ₜ[R] Fin.contractNth j (· * ·) b i := by
  simp only [Fin.contractNth]
  split_ifs <;> simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Commuting the factors of `A ⊗[R] B` turns the scalar action of `a : A` on the left factor
into multiplication by `1 ⊗ₜ a`. Neither algebra is required to be commutative. -/
theorem Algebra.TensorProduct.comm_smul_left {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] (a : A) (y : A ⊗[R] B) :
    Algebra.TensorProduct.comm R A B (a • y) =
      (1 ⊗ₜ[R] a) * Algebra.TensorProduct.comm R A B y := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [smul_add, map_add, mul_add, hy, hy']
  | tmul x b => simp [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul]

namespace Algebra.TensorProduct

section Idempotents

variable {R A B T U : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] {e : T → A} {f : U → B}

/-- Orthogonal families `e` of `A` and `f` of `B` give the orthogonal family `e t ⊗ₜ f u` of
`A ⊗[R] B`. -/
theorem tmul_mul_tmul_eq_zero_of_ne (he : ∀ s t, s ≠ t → e s * e t = 0)
    (hf : ∀ u v, u ≠ v → f u * f v = 0) (p q : T × U) (hpq : p ≠ q) :
    (e p.1 ⊗ₜ[R] f p.2) * (e q.1 ⊗ₜ[R] f q.2) = 0 := by
  rw [tmul_mul_tmul]
  by_cases h : p.1 = q.1
  · rw [hf _ _ fun h' => hpq (Prod.ext h h'), TensorProduct.tmul_zero]
  · rw [he _ _ h, TensorProduct.zero_tmul]

/-- If the families `e` of `A` and `f` of `B` sum to `1`, so does the family `e t ⊗ₜ f u` of
`A ⊗[R] B`. -/
theorem sum_tmul_eq_one [Fintype T] [Fintype U] (he : ∑ t, e t = 1) (hf : ∑ u, f u = 1) :
    ∑ p : T × U, e p.1 ⊗ₜ[R] f p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, he, hf, one_def]

end Idempotents

end Algebra.TensorProduct

namespace Algebra.TensorProduct

variable {R A B ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B]
  [Algebra R B]

/-- A finite product of pure tensors is the pure tensor of the products. -/
@[simp]
theorem prod_tmul (s : Finset ι) (a : ι → A) (b : ι → B) :
    ∏ i ∈ s, a i ⊗ₜ[R] b i = (∏ i ∈ s, a i) ⊗ₜ[R] ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_def]
  | insert i s hi ih => simp [Finset.prod_insert hi, ih]

/-- Multiplying a pure tensor `a ⊗ₜ[R] b` by a natural number `k` multiplies the right factor
by `k`. -/
theorem natCast_mul_tmul {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (k : ℕ) (a : A) (b : B) :
    (k : A ⊗[R] B) * (a ⊗ₜ[R] b) = a ⊗ₜ[R] ((k : B) * b) := by
  rw [← nsmul_eq_mul, ← TensorProduct.tmul_smul, nsmul_eq_mul]

/-- Multiplying a pure tensor `a ⊗ₜ[R] (k : B)⁻¹` by `k` yields `a ⊗ₜ[R] 1` when `(k : B)` is
nonzero in a division semiring `B`. -/
theorem natCast_mul_tmul_natCast_inv {R A B : Type*} [CommSemiring R] [Semiring A]
    [DivisionSemiring B] [Algebra R A] [Algebra R B] {k : ℕ} (hk : (k : B) ≠ 0) (a : A) :
    (k : A ⊗[R] B) * (a ⊗ₜ[R] (k : B)⁻¹) = a ⊗ₜ[R] (1 : B) := by
  rw [natCast_mul_tmul, mul_inv_cancel₀ hk]

/-- Multiplying a pure tensor `a ⊗ₜ[R] (n ! : B)⁻¹` by `n !` yields `a ⊗ₜ[R] 1` in any
characteristic-zero division semiring `B`. -/
theorem factorial_mul_tmul_factorial_inv {R A B : Type*} [CommSemiring R] [Semiring A]
    [DivisionSemiring B] [CharZero B] [Algebra R A] [Algebra R B] (a : A) (n : ℕ) :
    (n.factorial : A ⊗[R] B) * (a ⊗ₜ[R] (n.factorial : B)⁻¹) = a ⊗ₜ[R] (1 : B) :=
  natCast_mul_tmul_natCast_inv (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) a

/-- If `p : ℕ` maps to `0` in `A` and is nonzero in a division semiring `B`, then `A ⊗[R] B` is a
subsingleton. -/
theorem subsingleton_of_natCast_eq_zero {R A B : Type*} [CommSemiring R] [Semiring A]
    [DivisionSemiring B] [Algebra R A] [Algebra R B] {p : ℕ} (hp : (p : B) ≠ 0) (h0 : (p : A) = 0) :
    Subsingleton (A ⊗[R] B) :=
  subsingleton_of_zero_eq_one <| by
    simpa [Algebra.TensorProduct.natCast_def, h0, one_def] using
      natCast_mul_tmul_natCast_inv (R := R) (B := B) hp (1 : A)

end Algebra.TensorProduct

namespace TauCeti

/-- The ordered product of a `Fin n`-indexed family of pure tensors is the pure tensor of the
ordered products. Neither algebra is required to be commutative. -/
@[simp]
theorem list_prod_ofFn_tmul {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (List.ofFn fun t ↦ a t ⊗ₜ[R] b t).prod = (List.ofFn a).prod ⊗ₜ[R] (List.ofFn b).prod := by
  simpa only [← List.ofFn_eq_map] using List.prod_map_tmul (R := R) (List.finRange n) a b

/-- An ordered product of finite sums of pure tensors expands, by multilinearity, as the sum over
all choices `p` of one summand per factor of the pure tensor of the two ordered products. Neither
algebra is required to be commutative. -/
theorem list_prod_ofFn_sum_tmul {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] {n : ℕ} {κ : Fin n → Type*} (s : ∀ j, Finset (κ j))
    (a : ∀ j, κ j → A) (b : ∀ j, κ j → B) :
    (List.ofFn fun j ↦ ∑ p ∈ s j, a j p ⊗ₜ[R] b j p).prod =
      ∑ p ∈ Fintype.piFinset s,
        (List.ofFn fun j ↦ a j (p j)).prod ⊗ₜ[R] (List.ofFn fun j ↦ b j (p j)).prod := by
  rw [← MultilinearMap.mkPiAlgebraFin_apply (R := R), MultilinearMap.map_sum_finset]
  simp only [MultilinearMap.mkPiAlgebraFin_apply, list_prod_ofFn_tmul]

section RightAlgebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- In any `A ⊗[R] B`-algebra `Q` compatible with both factors, `algebraMap` sends a pure tensor
`a ⊗ₜ b` to `algebraMap A Q a * algebraMap B Q b`. -/
theorem algebraMap_tensorProduct_tmul {R A B Q : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Semiring Q] [Algebra R A] [Algebra R B] [Algebra (A ⊗[R] B) Q]
    [Algebra A Q] [Algebra B Q] [IsScalarTower A (A ⊗[R] B) Q] [IsScalarTower B (A ⊗[R] B) Q]
    (a : A) (b : B) :
    algebraMap (A ⊗[R] B) Q (a ⊗ₜ[R] b) = algebraMap A Q a * algebraMap B Q b := by
  have hab : a ⊗ₜ[R] b = algebraMap A (A ⊗[R] B) a * algebraMap B (A ⊗[R] B) b := by
    simp [Algebra.TensorProduct.right_algebraMap_apply]
  rw [hab, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

end RightAlgebra

end TauCeti
