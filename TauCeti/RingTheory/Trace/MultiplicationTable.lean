/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Trace.Basic
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Multiplication tables and weighted Hermite matrices

Let `A` be a commutative algebra over a commutative ring `K` with a finite basis `b`. For
`h : A`, the weighted Hermite matrix `weightedHermiteMatrix b h` is the matrix of the bilinear
form `(x, y) ↦ Tr_{A/K} (x h y)` in the basis `b`. Its `(i, j)` entry is
`Tr_{A/K} (h b_i b_j)`.

A multiplication table over `Fin n` records the coordinates of the unit and the structure
constants `c[i, j, k]`, the coordinates of the products `b_i b_j`. This file proves that
products, multiplication matrices and weighted Hermite matrices can be computed from the table
alone.

## Main definitions

* `TauCeti.weightedHermiteMatrix b h`: the matrix `traceMatrix K b * leftMulMatrix b h`.
* `TauCeti.MultiplicationTable K n`: a unit vector and structure constants indexed by `Fin n`.
* `TauCeti.MultiplicationTable.Represents t b`: the table `t` gives the coordinates in `b` of
  the unit and of the products of two basis vectors.
* `TauCeti.MultiplicationTable.mulCoords`, `TauCeti.MultiplicationTable.leftMulMatrix` and
  `TauCeti.MultiplicationTable.hermiteMatrix`: the coordinate product, the multiplication
  matrix and the weighted Hermite matrix computed from the table.

## Main statements

* `TauCeti.weightedHermiteMatrix_apply`: the entries are `Tr_{A/K} (h * b i * b j)`.
* `TauCeti.weightedHermiteMatrix_eq_toMatrix`: the weighted Hermite matrix is the matrix of
  `(traceForm K A).compl₂ (lmul K A h)`.
* `TauCeti.weightedHermiteMatrix_mul_basis_toMatrix`: the change-of-basis law `Pᵀ H P`.
* `TauCeti.weightedHermiteMatrix_baseChange`: after extension of scalars to `T`, the weighted
  Hermite matrix of `1 ⊗ h` in the extended basis is the image of that of `h` under
  `K → T`.
* `TauCeti.MultiplicationTable.mulCoords_eq_repr_mul`: on a represented table the coordinate
  product is the multiplication of `A`.
* `TauCeti.MultiplicationTable.iterate_mulCoords_unit`: iterated coordinate multiplication on
  the unit vector gives the coordinates of the powers.
* `TauCeti.MultiplicationTable.leftMulMatrix_eq`: the table multiplication matrix is
  `Algebra.leftMulMatrix b h`, so its trace is `Algebra.trace K A h`.
* `TauCeti.MultiplicationTable.hermiteMatrix_eq_weightedHermiteMatrix`: the table formula
  gives the weighted Hermite matrix.

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006. §4.6, pp. 150-152, for the weighted Hermite matrix, and
  Algorithms 12.4-12.5, pp. 453-454, for the computation from a multiplication table.
-/

public section

open Matrix

namespace TauCeti

section WeightedHermiteMatrix

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι] [DecidableEq ι]

/-- The Hermite matrix of the trace pairing weighted by an element `h` of a finite algebra:
the matrix `traceMatrix K b * leftMulMatrix b h` in the basis `b`. -/
noncomputable def weightedHermiteMatrix (b : Module.Basis ι K A) (h : A) : Matrix ι ι K :=
  Algebra.traceMatrix K b * Algebra.leftMulMatrix b h

/-- The defining product of the weighted Hermite matrix. -/
theorem weightedHermiteMatrix_def (b : Module.Basis ι K A) (h : A) :
    weightedHermiteMatrix b h = Algebra.traceMatrix K b * Algebra.leftMulMatrix b h :=
  (rfl)

/-- Each entry is the trace of multiplication by the weight and the two basis elements. -/
@[simp]
theorem weightedHermiteMatrix_apply (b : Module.Basis ι K A) (h : A) (i j : ι) :
    weightedHermiteMatrix b h i j = Algebra.trace K A (h * b i * b j) := by
  have entry := congrFun (Algebra.traceMatrix_of_basis_mulVec b (h * b j)) i
  rw [mul_right_comm h (b j) (b i)] at entry
  simpa [weightedHermiteMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Algebra.leftMulMatrix_eq_repr_mul] using entry

/-- The weighted Hermite matrix is the matrix in `b` of the trace form twisted by `h`. -/
theorem weightedHermiteMatrix_eq_toMatrix (b : Module.Basis ι K A) (h : A) :
    weightedHermiteMatrix b h =
      LinearMap.BilinForm.toMatrix b ((Algebra.traceForm K A).compl₂ (Algebra.lmul K A h)) := by
  ext i j
  simp [mul_left_comm, mul_assoc]

/-- The weighted Hermite matrix is symmetric. -/
theorem weightedHermiteMatrix_isSymm (b : Module.Basis ι K A) (h : A) :
    (weightedHermiteMatrix b h).IsSymm :=
  IsSymm.ext fun i j => by
    rw [weightedHermiteMatrix_apply, weightedHermiteMatrix_apply, mul_right_comm]

/-- At the weight `0` the weighted Hermite matrix is zero. -/
@[simp]
theorem weightedHermiteMatrix_zero (b : Module.Basis ι K A) : weightedHermiteMatrix b 0 = 0 := by
  rw [weightedHermiteMatrix_def, map_zero, Matrix.mul_zero]

/-- At the weight `1` the weighted Hermite matrix is the trace matrix. -/
@[simp]
theorem weightedHermiteMatrix_one (b : Module.Basis ι K A) :
    weightedHermiteMatrix b 1 = Algebra.traceMatrix K b := by
  rw [weightedHermiteMatrix_def, map_one, Matrix.mul_one]

/-- The weighted Hermite matrix is additive in the weight. -/
theorem weightedHermiteMatrix_add (b : Module.Basis ι K A) (h₁ h₂ : A) :
    weightedHermiteMatrix b (h₁ + h₂) =
      weightedHermiteMatrix b h₁ + weightedHermiteMatrix b h₂ := by
  rw [weightedHermiteMatrix_def, map_add, Matrix.mul_add, weightedHermiteMatrix_def,
    weightedHermiteMatrix_def]

/-- The weighted Hermite matrix commutes with scalar multiplication of the weight. -/
theorem weightedHermiteMatrix_smul (b : Module.Basis ι K A) (c : K) (h : A) :
    weightedHermiteMatrix b (c • h) = c • weightedHermiteMatrix b h := by
  rw [weightedHermiteMatrix_def, map_smul, Matrix.mul_smul, weightedHermiteMatrix_def]

/-- The change-of-basis law: if the columns of `P = b.toMatrix c` are the vectors of `c` in the
coordinates of `b`, then the weighted Hermite matrix in `c` is `Pᵀ H P`, with `H` the weighted
Hermite matrix in `b`. -/
theorem weightedHermiteMatrix_mul_basis_toMatrix {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (b : Module.Basis ι K A) (c : Module.Basis ι' K A) (h : A) :
    (b.toMatrix c)ᵀ * weightedHermiteMatrix b h * b.toMatrix c = weightedHermiteMatrix c h := by
  rw [weightedHermiteMatrix_eq_toMatrix, weightedHermiteMatrix_eq_toMatrix,
    LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]

open scoped TensorProduct in
/-- Extension of scalars: for a commutative `K`-algebra `T`, the weighted Hermite matrix of
`1 ⊗ h` in the extended basis `1 ⊗ b` of `T ⊗[K] A` over `T` is the weighted Hermite matrix of `h`
in `b` with its entries mapped by `algebraMap K T`. -/
theorem weightedHermiteMatrix_baseChange (T : Type*) [CommRing T] [Algebra K T]
    (b : Module.Basis ι K A) (h : A) :
    weightedHermiteMatrix (Algebra.TensorProduct.basis T b) ((1 : T) ⊗ₜ[K] h) =
      (weightedHermiteMatrix b h).map (algebraMap K T) := by
  have := Module.Free.of_basis b
  ext i j
  simp [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul]

end WeightedHermiteMatrix

/-- Coordinates of the unit and of the products of basis vectors indexed by `Fin n`. -/
@[ext]
structure MultiplicationTable (K : Type*) (n : ℕ) where
  /-- The coordinates of the unit. -/
  unit : Fin n → K
  /-- The structure constants: `product i j k` is the `k`-th coordinate of `b i * b j`. -/
  product : Fin n → Fin n → Fin n → K

namespace MultiplicationTable

variable {K A : Type*} {n : ℕ}

/-- A table represents a basis when its unit vector and its structure constants are the
coordinates of the unit and of the products of two basis vectors. -/
def Represents [Semiring K] [Semiring A] [Module K A]
    (t : MultiplicationTable K n) (b : Module.Basis (Fin n) K A) : Prop :=
  (∀ k, t.unit k = b.repr 1 k) ∧ ∀ i j k, t.product i j k = b.repr (b i * b j) k

section Represents

variable [Semiring K] [Semiring A] [Module K A] {t : MultiplicationTable K n}
  {b : Module.Basis (Fin n) K A}

/-- The defining conditions of a represented table. -/
theorem represents_iff :
    t.Represents b ↔
      (∀ k, t.unit k = b.repr 1 k) ∧ ∀ i j k, t.product i j k = b.repr (b i * b j) k :=
  (Iff.rfl)

/-- On a represented table the unit vector is the coordinate vector of `1`. -/
theorem Represents.unit_eq (ht : t.Represents b) : t.unit = b.repr 1 :=
  funext (represents_iff.1 ht).1

/-- On a represented table the structure constants are the coordinates of the products of two
basis vectors. -/
theorem Represents.product_eq (ht : t.Represents b) (i j k : Fin n) :
    t.product i j k = b.repr (b i * b j) k :=
  (represents_iff.1 ht).2 i j k

/-- Two tables that represent the same basis are equal. -/
theorem Represents.eq {t₁ t₂ : MultiplicationTable K n} (h₁ : t₁.Represents b)
    (h₂ : t₂.Represents b) : t₁ = t₂ :=
  MultiplicationTable.ext (h₁.unit_eq.trans h₂.unit_eq.symm)
    (funext fun i => funext fun j => funext fun k =>
      (h₁.product_eq i j k).trans (h₂.product_eq i j k).symm)

end Represents

/-- The product of two coordinate vectors by bilinear expansion in the table. -/
def mulCoords [NonUnitalNonAssocSemiring K] (t : MultiplicationTable K n)
    (v w : Fin n → K) (k : Fin n) : K :=
  ∑ i, ∑ j, v i * w j * t.product i j k

/-- The `k`-th entry of the coordinate product. -/
theorem mulCoords_apply [NonUnitalNonAssocSemiring K] (t : MultiplicationTable K n)
    (v w : Fin n → K) (k : Fin n) : t.mulCoords v w k = ∑ i, ∑ j, v i * w j * t.product i j k :=
  (rfl)

/-- Coordinates for a product of powers, computed from the test vectors and the table.
Powers start at the unit vector and factors are multiplied in index order. -/
def prodPowCoords [NonUnitalNonAssocSemiring K] {s : ℕ} (t : MultiplicationTable K n)
    (v : Fin s → Fin n → K) (e : Fin s → ℕ) : Fin n → K :=
  Fin.foldr s (fun j => t.mulCoords ((t.mulCoords (v j))^[e j] t.unit)) t.unit

/-- The empty product has the unit vector as its coordinates. -/
@[simp]
theorem prodPowCoords_fin_zero [NonUnitalNonAssocSemiring K] (t : MultiplicationTable K n)
    (v : Fin 0 → Fin n → K) (e : Fin 0 → ℕ) :
    t.prodPowCoords v e = t.unit := by
  rw [prodPowCoords, Fin.foldr_zero]

/-- Split off the first powered vector in a nonempty product. -/
theorem prodPowCoords_fin_succ [NonUnitalNonAssocSemiring K] {s : ℕ} (t : MultiplicationTable K n)
    (v : Fin (s + 1) → Fin n → K) (e : Fin (s + 1) → ℕ) :
    t.prodPowCoords v e = t.mulCoords ((t.mulCoords (v 0))^[e 0] t.unit)
      (t.prodPowCoords (fun j => v j.succ) (fun j => e j.succ)) := by
  rw [prodPowCoords, Fin.foldr_succ, prodPowCoords]

/-- The `j`-th column is the coordinate product of the weight with the `j`-th basis vector. -/
def leftMulMatrix [NonUnitalNonAssocSemiring K] (t : MultiplicationTable K n) (v : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun k j => ∑ i, v i * t.product i j k

/-- The `(k, j)` entry of the table multiplication matrix. -/
theorem leftMulMatrix_apply [NonUnitalNonAssocSemiring K] (t : MultiplicationTable K n)
    (v : Fin n → K) (k j : Fin n) : t.leftMulMatrix v k j = ∑ i, v i * t.product i j k :=
  (rfl)

/-- The weighted Hermite matrix expressed as a contraction of the multiplication table. -/
def hermiteMatrix [NonUnitalNonAssocSemiring K] (t : MultiplicationTable K n) (v : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  let traceBasis (k : Fin n) := ∑ j, t.product k j j
  let unitGram (i j : Fin n) := ∑ k, t.product i j k * traceBasis k
  let weightedTrace (k : Fin n) := ∑ i, v i * unitGram i k
  Matrix.of fun i j => ∑ k, t.product i j k * weightedTrace k

/-- The `(i, j)` entry of the table formula, with the three contractions written out. -/
theorem hermiteMatrix_apply [NonUnitalNonAssocSemiring K] (t : MultiplicationTable K n)
    (v : Fin n → K) (i j : Fin n) :
    t.hermiteMatrix v i j = ∑ k, t.product i j k *
      ∑ l, v l * ∑ m, t.product l k m * ∑ r, t.product m r r :=
  (rfl)

/-- At the zero coordinate vector the table's Hermite matrix is zero. -/
@[simp]
theorem hermiteMatrix_zero [NonUnitalNonAssocSemiring K] (t : MultiplicationTable K n) :
    t.hermiteMatrix 0 = 0 :=
  Matrix.ext fun i j => by simp [hermiteMatrix_apply]

section Algebra

variable [CommSemiring K] [Semiring A] [Algebra K A]

/-- On a represented table, coordinate multiplication is multiplication in the algebra. -/
theorem mulCoords_eq_repr_mul (t : MultiplicationTable K n) (b : Module.Basis (Fin n) K A)
    (ht : t.Represents b) (x y : A) (k : Fin n) :
    t.mulCoords (fun i => b.repr x i) (fun j => b.repr y j) k = b.repr (x * y) k := by
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    _root_.smul_apply, smul_eq_mul, mulCoords_apply, ht.product_eq]

/-- On a represented table, iterating the coordinate multiplication by `x` on the unit vector
gives the coordinates of the powers of `x`. -/
theorem iterate_mulCoords_unit (t : MultiplicationTable K n) (b : Module.Basis (Fin n) K A)
    (ht : t.Represents b) (x : A) (m : ℕ) :
    (t.mulCoords fun i => b.repr x i)^[m] t.unit = fun k => b.repr (x ^ m) k := by
  induction m with
  | zero => rw [Function.iterate_zero_apply, pow_zero, ht.unit_eq]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    exact funext (t.mulCoords_eq_repr_mul b ht x (x ^ m))

/-- A represented table computes products of powers from the coordinates of the factors. -/
theorem prodPowCoords_eq_repr {B : Type*} [CommSemiring B] [Algebra K B] {s : ℕ}
    (t : MultiplicationTable K n) (b : Module.Basis (Fin n) K B)
    (ht : t.Represents b) (q : Fin s → B) (e : Fin s → ℕ) :
    t.prodPowCoords (fun j k => b.repr (q j) k) e =
      fun k => b.repr (∏ j, q j ^ e j) k := by
  induction s with
  | zero => simp [ht.unit_eq]
  | succ s ih =>
    rw [prodPowCoords_fin_succ, t.iterate_mulCoords_unit b ht, ih, Fin.prod_univ_succ]
    exact funext (t.mulCoords_eq_repr_mul b ht _ _)

/-- The multiplication matrix from structure constants represents the left multiplication map. -/
theorem leftMulMatrix_eq (t : MultiplicationTable K n) (b : Module.Basis (Fin n) K A)
    (ht : t.Represents b) (h : A) :
    t.leftMulMatrix (fun i => b.repr h i) = Algebra.leftMulMatrix b h := by
  ext k j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  conv_rhs => rw [← b.sum_repr h, Finset.sum_mul]
  simp only [leftMulMatrix_apply, smul_mul_assoc, map_sum, map_smul, FunLike.coe_sum,
    Finset.sum_apply, _root_.smul_apply, smul_eq_mul, ht.product_eq]

end Algebra

section Trace

variable [CommRing K] [CommRing A] [Algebra K A]

/-- On a represented table, the trace of the multiplication matrix of `h` is the trace of `h`. -/
theorem trace_leftMulMatrix (t : MultiplicationTable K n) (b : Module.Basis (Fin n) K A)
    (ht : t.Represents b) (h : A) :
    (t.leftMulMatrix fun i => b.repr h i).trace = Algebra.trace K A h := by
  rw [t.leftMulMatrix_eq b ht, Algebra.trace_eq_matrix_trace b]

/-- The table contraction is the matrix of the weighted trace pairing in the represented basis. -/
theorem hermiteMatrix_eq_weightedHermiteMatrix (t : MultiplicationTable K n)
    (b : Module.Basis (Fin n) K A) (ht : t.Represents b) (h : A) :
    t.hermiteMatrix (fun k => b.repr h k) = weightedHermiteMatrix b h := by
  have traceBasis (m : Fin n) : ∑ r, t.product m r r = Algebra.trace K A (b m) := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    simp only [diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ht.product_eq]
  have unitGram (i j : Fin n) :
      ∑ k, t.product i j k * Algebra.trace K A (b k) = Algebra.trace K A (b i * b j) := by
    simp only [ht.product_eq]
    exact b.sum_repr_mul_apply (Algebra.trace K A) (b i * b j)
  have weightedTrace (k : Fin n) :
      ∑ i, b.repr h i * Algebra.trace K A (b i * b k) = Algebra.trace K A (h * b k) :=
    b.sum_repr_mul_apply ((Algebra.trace K A).comp (LinearMap.mulRight K (b k))) h
  ext i j
  simp only [hermiteMatrix_apply, traceBasis, unitGram, weightedTrace,
    weightedHermiteMatrix_apply, mul_assoc]
  simp only [ht.product_eq]
  exact b.sum_repr_mul_apply ((Algebra.trace K A).comp (LinearMap.mulLeft K h)) (b i * b j)

end Trace

end MultiplicationTable

end TauCeti
