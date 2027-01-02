/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Products of pure tensors

In the tensor product `A ⊗[R] B` of commutative `R`-algebras, a finite product of pure tensors
is the pure tensor of the products: `∏ i ∈ s, a i ⊗ₜ b i = (∏ i ∈ s, a i) ⊗ₜ ∏ i ∈ s, b i`.
This is the multiplicative counterpart of `TensorProduct.sum_tmul` and `TensorProduct.tmul_sum`,
and extends `Algebra.TensorProduct.tmul_pow` from powers to products. For ordered list products
neither factor needs to be commutative. Likewise, multiplying two adjacent entries of a tuple of
pure tensors (`Fin.contractNth`) multiplies the adjacent entries of both factor tuples.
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
Conversely, a commutative algebra `F'` over `F` and `k'`, compatibly over `k`, is an algebra over
`F ⊗[k] k'` by multiplication (`TauCeti.compositumTensorProductAlgebra`), with these two scalar
towers.

The algebra `A ⊗[R] B` is the tensor product of `A` and `B` through the products
`(a ⊗ 1) * (1 ⊗ b)`, in the sense of Mathlib's `IsTensorProduct`
(`TauCeti.Algebra.TensorProduct.isTensorProduct_mul_includeLeft_includeRight`).

The ring homomorphism `a ↦ a ⊗ₜ 1` has three forms in Mathlib. The lemmas
`TauCeti.Algebra.TensorProduct.toRingHom_includeLeft` and
`TauCeti.Algebra.TensorProduct.algebraMap_eq_includeLeftRingHom` rewrite the underlying ring
homomorphism of `includeLeft` and the structure map of `A ⊗[R] B` over `A` to
`includeLeftRingHom`. If `R → A` is surjective, a map which is an `R`-algebra homomorphism on the
tensors `1 ⊗ b` fixes the image of this structure map
(`Algebra.TensorProduct.apply_algebraMap_of_one_tmul`). A map from `A ⊗[R] B` to `C ⊗[S] D` which
is given on the tensors `a ⊗ 1` by a map `A → C` over `σ : R → S` lies over `σ`
(`Algebra.TensorProduct.apply_algebraMap_of_tmul_one`).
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

/-- Let `R → A` be surjective. A map `A ⊗[R] B → A ⊗[R] C` which is given by an `R`-algebra
homomorphism `f` on the tensors `1 ⊗ b` fixes the coefficients in `A`. -/
theorem apply_algebraMap_of_one_tmul {R A B C F : Type*} [CommSemiring R] [CommSemiring A]
    [Semiring B] [Semiring C] [Algebra R A] [Algebra R B] [Algebra R C] [FunLike F B C]
    [AlgHomClass F R B C] (hA : Function.Surjective (algebraMap R A)) {e : A ⊗[R] B → A ⊗[R] C}
    {f : F} (he : ∀ b, e ((1 : A) ⊗ₜ[R] b) = 1 ⊗ₜ[R] f b) (a : A) :
    e (algebraMap A (A ⊗[R] B) a) = algebraMap A (A ⊗[R] C) a := by
  obtain ⟨r, rfl⟩ := hA a
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, algebraMap_apply',
    algebraMap_apply', he, AlgHomClass.commutes]

/-- Let `φ : A → C` be a map over a map `σ : R → S` of the ground rings. A map
`A ⊗[R] B → C ⊗[S] D` which is given by `φ` on the tensors `a ⊗ 1` also lies over `σ`. -/
theorem apply_algebraMap_of_tmul_one {R S A B C D : Type*} [CommSemiring R] [CommSemiring S]
    [Semiring A] [Semiring B] [Semiring C] [Semiring D] [Algebra R A] [Algebra R B] [Algebra S C]
    [Algebra S D] {σ : R → S} {φ : A → C} {e : A ⊗[R] B → C ⊗[S] D}
    (hφ : ∀ r, φ (algebraMap R A r) = algebraMap S C (σ r)) (he : ∀ a, e (a ⊗ₜ 1) = φ a ⊗ₜ 1)
    (r : R) : e (algebraMap R (A ⊗[R] B) r) = algebraMap S (C ⊗[S] D) (σ r) := by
  rw [algebraMap_apply, he, hφ, algebraMap_apply]

end Algebra.TensorProduct

namespace TauCeti

/-- The ordered product of a `Fin n`-indexed family of pure tensors is the pure tensor of the
ordered products. Neither algebra is required to be commutative. -/
@[simp]
theorem list_prod_ofFn_tmul {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (List.ofFn fun t ↦ a t ⊗ₜ[R] b t).prod = (List.ofFn a).prod ⊗ₜ[R] (List.ofFn b).prod := by
  simpa only [← List.ofFn_eq_map] using List.prod_map_tmul (R := R) (List.finRange n) a b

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

section Compositum

variable {k F k' F' : Type*} [CommSemiring k] [CommSemiring F] [CommSemiring k'] [CommSemiring F']
  [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra F F'] [Algebra k' F']
  [IsScalarTower k F F'] [IsScalarTower k k' F']

variable (k F k' F') in
/-- A commutative algebra `F'` over `F` and `k'`, compatibly over `k`, as an algebra over
`F ⊗[k] k'` by multiplication `a ⊗ c ↦ a * c`. The main case is a field `F'` which contains fields
`F` and `k'` over `k`. -/
noncomputable abbrev compositumTensorProductAlgebra : Algebra (F ⊗[k] k') F' :=
  (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F F')
    (IsScalarTower.toAlgHom k k' F')).toRingHom.toAlgebra

/-- `TauCeti.compositumTensorProductAlgebra` sends `a ⊗ c` to the product of the images of `a`
and `c` in `F'`. -/
@[simp]
theorem algebraMap_compositumTensorProductAlgebra_tmul (a : F) (c : k') :
    letI := compositumTensorProductAlgebra k F k' F'
    algebraMap (F ⊗[k] k') F' (a ⊗ₜ c) = algebraMap F F' a * algebraMap k' F' c := by
  simp [RingHom.algebraMap_toAlgebra]

/-- Left scalar tower for `TauCeti.compositumTensorProductAlgebra`. -/
theorem isScalarTower_left_compositumTensorProductAlgebra :
    letI := compositumTensorProductAlgebra k F k' F'
    IsScalarTower F (F ⊗[k] k') F' :=
  letI := compositumTensorProductAlgebra k F k' F'
  .of_algebraMap_eq fun _ ↦ by simp [Algebra.TensorProduct.algebraMap_apply]

/-- Right scalar tower for `TauCeti.compositumTensorProductAlgebra`. -/
theorem isScalarTower_right_compositumTensorProductAlgebra :
    letI := compositumTensorProductAlgebra k F k' F'
    IsScalarTower k' (F ⊗[k] k') F' :=
  letI := compositumTensorProductAlgebra k F k' F'
  .of_algebraMap_eq fun _ ↦ by simp [Algebra.TensorProduct.right_algebraMap_apply]

end Compositum

end RightAlgebra

end TauCeti

namespace TauCeti.Algebra.TensorProduct

/-- The tensor product `A ⊗[R] B` of two `R`-algebras is the tensor product of `A` and `B`
through the products `(a ⊗ 1) * (1 ⊗ b)`. -/
theorem isTensorProduct_mul_includeLeft_includeRight (R A B : Type*) [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] :
    IsTensorProduct ((LinearMap.mul R (A ⊗[R] B)).compl₁₂
      (_root_.Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toLinearMap
      (_root_.Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toLinearMap) :=
  .of_equiv (.refl R _) fun a b ↦ by simp

/-- The ring homomorphism underlying the algebra homomorphism `includeLeft` is
`includeLeftRingHom`. -/
theorem toRingHom_includeLeft {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] [Algebra S A] [SMulCommClass R S A] :
    ((_root_.Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[R] B) : A →+* A ⊗[R] B) =
      _root_.Algebra.TensorProduct.includeLeftRingHom :=
  RingHom.ext fun a ↦ by
    rw [RingHom.coe_coe, _root_.Algebra.TensorProduct.includeLeft_apply,
      _root_.Algebra.TensorProduct.includeLeftRingHom_apply]

/-- The structure map of `A ⊗[R] B` as an `A`-algebra is `includeLeftRingHom`. -/
theorem algebraMap_eq_includeLeftRingHom {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [Semiring B] [Algebra R A] [Algebra R B] :
    algebraMap A (A ⊗[R] B) = _root_.Algebra.TensorProduct.includeLeftRingHom := by
  rw [_root_.Algebra.TensorProduct.algebraMap_def, _root_.Algebra.algebraMap_self, RingHom.comp_id]

end TauCeti.Algebra.TensorProduct
