/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derivations applied entrywise to matrices

A derivation `D` of a commutative algebra `A` acts on matrices over `A` entry by entry, through
`Matrix.map`. This entrywise action satisfies the Leibniz rule for matrix multiplication,
`(M * N).map D = M.map D * N + M * N.map D`, because each entry of a product is a sum of products of
entries.

Consequently, if rectangular matrices `M` and `N` satisfy the linear intertwining (Sylvester)
differential equations `M.map D = M * Q - S * M` and `N.map D = N * P - Q * N`, then their product
`M * N` satisfies `(M * N).map D = (M * N) * P - S * (M * N)`
(`Derivation.map_matrix_mul_of_map_eq_mul_sub_mul`), giving an `R`-submodule
`Derivation.sylvesterSubmodule` of intertwining matrices and an `R`-subalgebra
`Derivation.sylvesterEndSubalgebra` of horizontal endomorphisms. Specializing to `M = N` with
`P = Q = S = -B` shows that if `D` acts on a square matrix `M` as the commutator with `B`, then it
acts on every power `M ^ m` as the commutator with `B` and kills every trace `(M ^ m).trace`.

On the general linear group `GL n A` over a commutative semiring `A`, the Leibniz rule for matrix
products shows that the right logarithmic derivative `D.matrixRightLogDeriv g = g.map D * g⁻¹`
satisfies the nonabelian 1-cocycle law
`D.matrixRightLogDeriv (h * g) = D.matrixRightLogDeriv h + h * D.matrixRightLogDeriv g * h⁻¹`
(`Derivation.matrixRightLogDeriv_mul`). Over a commutative ring `A`, differentiating `g⁻¹ * g = 1`
expresses `(g⁻¹).map D` as `-g⁻¹ * g.map D * g⁻¹` (`Derivation.map_matrix_inv`), feeding
`Derivation.matrixRightLogDeriv_inv` and `Derivation.matrixGauge_inv`. Twisting conjugation by the
right logarithmic derivative defines the left gauge action
`D.matrixGauge g M = g * M * g⁻¹ - g.map D * g⁻¹` of `GL n A` on connection matrices `D + M`, with
stabilizer subgroup `Derivation.matrixGaugeStabilizer`, characterized by the linear differential
equation `g.map D = g * M - N * g` (`Derivation.matrixGauge_eq_iff`) and compatible with base change
along ring homomorphisms intertwining two derivations (`Derivation.map_matrixGauge`).

The matrices `Derivation.iteratedConnectionMatrix`, defined by `Γ_0 = 1` and
`Γ_{k + 1} = Γ_k.map D + Γ * Γ_k`, record the powers of the connection operator `D + Γ` on the
standard basis vectors: the `j`-th column of `Γ_k` is the image of the `j`-th standard basis vector
under `(D + Γ) ^ k` (`Derivation.iterate_apply_single_one_eq_col`). In general `Γ_k` is not the
matrix of `(D + Γ) ^ k`, since `D + Γ` need not be `A`-linear. For a single off-diagonal entry
`a`, `Γ_{k + 1}` is the single entry `D^[k] a`
(`Derivation.iteratedConnectionMatrix_single_succ`).

Finally, let `S` be an `A`-algebra with a basis `b`, and let `D'` be a derivation of `S` extending
`D`, in the sense that `D' (algebraMap A S a) = algebraMap A S (D a)`. Then `D'` acts on
coordinates in `b` as `D` plus the connection matrix `Γ` whose columns are the coordinates of the
`D' (b q)`, and `D` applied entrywise to the matrix of multiplication by `s` gives the matrix of
multiplication by `D' s` plus the commutator of the matrix of `s` with `Γ`.

## Main definitions

* `Derivation.matrixRightLogDeriv`: the right logarithmic derivative `g.map D * g⁻¹` for
  `g : GL n A`.
* `Derivation.sylvesterSubmodule`: the `R`-submodule of rectangular matrices `M : Matrix m n A`
  solving `M.map D = M * P - Q * M`.
* `Derivation.sylvesterEndSubalgebra`: the `R`-subalgebra of square matrices `M : Matrix n n A`
  solving `M.map D = M * P - P * M`.
* `Derivation.matrixGauge`: the left gauge action `g * M * g⁻¹ - g.map D * g⁻¹` of `GL n A` on
  connection matrices `Matrix n n A`.
* `Derivation.matrixGaugeStabilizer`: the stabilizer subgroup of `M` under `Derivation.matrixGauge`.
* `Derivation.matrixAdConnection`: the adjoint connection `x.map D + (M * x - x * M)` of `D + M`.
* `Derivation.matrixLieDerivation`: a derivation applied entrywise, as a derivation of the Lie
  algebra of square matrices.
* `Derivation.iteratedConnectionMatrix`: the matrix whose columns are the images of the standard
  basis vectors under the `k`-th power of `D + Γ`.

## Main results

* `Derivation.map_matrix_mul`: the Leibniz rule for the entrywise action on matrix products.
* `Derivation.map_sum_sum_mul_mul`: the derivative of a quadratic form with constant coefficients.
* `Derivation.map_matrix_mul_of_map_eq_mul_sub_mul`: composition of Sylvester-intertwining
  matrices.
* `Derivation.map_matrix_pow_of_map_eq_mul_sub_mul`: if `D` acts on `M` as the commutator with `B`,
  it acts on each power of `M` as the commutator with `B`.
* `Derivation.trace_pow_eq_zero_of_map_eq_mul_sub_mul`: under the same hypothesis, `D` kills the
  traces of the powers of `M`.
* `Derivation.map_matrix_inv`: entrywise derivative of the inverse of `g : GL n A`.
* `Derivation.matrixRightLogDeriv_mul`: the 1-cocycle law for the right logarithmic derivative.
* `Derivation.matrixGauge_one`, `Derivation.matrixGauge_mul`, `Derivation.matrixGauge_inv`,
  `Derivation.matrixGauge_eq_iff`, `Derivation.map_matrixGauge`: group action, frame dictionary,
  Sylvester differential equation characterization, and functoriality of `Derivation.matrixGauge`.
* `Derivation.matrixGauge_of_val_eq_one_sub_smul`: the infinitesimal gauge action is given by the
  adjoint connection.
* `Derivation.matrixAdConnection_smul`, `Derivation.matrixAdConnection_mul`: the Leibniz rules for
  the adjoint connection.
* `Derivation.trace_matrixAdConnection`: the trace of the adjoint connection.
* `Derivation.trace_matrixGauge`: the trace of a gauge transform.
* `Derivation.matrixGauge_smul_map`: the gauge action is compatible with a change of variables.
* `Derivation.iterate_apply_single_one_eq_col`: the columns of `Derivation.iteratedConnectionMatrix`
  are the iterates of `D + Γ` on the standard basis vectors.
* `Derivation.basis_repr_apply`: the coordinates of `D' x` in a basis, for a derivation `D'`
  extending `D`.
* `Derivation.map_leftMulMatrix`: the entrywise derivative of the matrix of multiplication.
-/

public section

namespace Derivation

variable {R A : Type*} [CommSemiring R]

/-- A derivation applied entrywise to the identity matrix vanishes. -/
@[simp]
theorem map_matrix_one {M n : Type*} [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] [DecidableEq n] (D : Derivation R A M) :
    (1 : Matrix n n A).map D = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

section CommSemiring

variable [CommSemiring A] [Algebra R A] (D : Derivation R A A)

/-- **The Leibniz rule for matrices**: a derivation applied entrywise to a product of matrices is
`M.map D * N + M * N.map D`. -/
theorem map_matrix_mul {l m n : Type*} [Fintype m] (M : Matrix l m A) (N : Matrix m n A) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

section RightLogDeriv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Right logarithmic derivative** `(Dg) g⁻¹` of an invertible matrix `g : GL n A` along a
derivation `D` over a commutative semiring `A`. -/
def matrixRightLogDeriv (g : Matrix.GeneralLinearGroup n A) : Matrix n n A :=
  (g : Matrix n n A).map D * (↑g⁻¹ : Matrix n n A)

theorem matrixRightLogDeriv_def (g : Matrix.GeneralLinearGroup n A) :
    D.matrixRightLogDeriv g = (g : Matrix n n A).map D * (↑g⁻¹ : Matrix n n A) :=
  (rfl)

@[simp]
theorem matrixRightLogDeriv_mul_coe (g : Matrix.GeneralLinearGroup n A) :
    D.matrixRightLogDeriv g * (g : Matrix n n A) = (g : Matrix n n A).map D := by
  simp [matrixRightLogDeriv_def]

@[simp]
theorem matrixRightLogDeriv_one :
    D.matrixRightLogDeriv (1 : Matrix.GeneralLinearGroup n A) = 0 := by
  simp [matrixRightLogDeriv_def]

/-- **Nonabelian 1-cocycle law for the right logarithmic derivative**:
`(D(h g)) (h g)⁻¹ = (Dh) h⁻¹ + h ((Dg) g⁻¹) h⁻¹`. -/
theorem matrixRightLogDeriv_mul (h g : Matrix.GeneralLinearGroup n A) :
    D.matrixRightLogDeriv (h * g) =
      D.matrixRightLogDeriv h + (h : Matrix n n A) * D.matrixRightLogDeriv g *
        (↑h⁻¹ : Matrix n n A) := by
  simp [matrixRightLogDeriv_def, map_matrix_mul, add_mul, Matrix.mul_assoc]

@[simp]
theorem matrixRightLogDeriv_scalar (u : Aˣ) :
    D.matrixRightLogDeriv (Matrix.GeneralLinearGroup.scalar n u) =
      Matrix.scalar n (D u * ↑u⁻¹) := by
  rw [matrixRightLogDeriv_def, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.GeneralLinearGroup.coe_scalar]
  have hsc : (Matrix.scalar n (u : A)).map D = Matrix.scalar n (D u) := by
    simp [Matrix.scalar_apply]
  rw [hsc, ← map_mul]

/-- The trace pairing of the right logarithmic derivative `(Dg) g⁻¹` with a conjugate `g M g⁻¹` is
the trace pairing of the left logarithmic derivative `g⁻¹ (Dg)` with `M`. -/
theorem trace_matrixRightLogDeriv_mul_conj (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    (D.matrixRightLogDeriv g * ((g : Matrix n n A) * M * (↑g⁻¹ : Matrix n n A))).trace =
      ((↑g⁻¹ : Matrix n n A) * (g : Matrix n n A).map D * M).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matrixRightLogDeriv_mul_coe, Matrix.trace_mul_cycle]

end RightLogDeriv

section IteratedConnectionMatrix

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `Γ_k` whose `j`-th column is the image of the `j`-th standard basis vector under
the `k`-th power of the connection operator `D + Γ` on column vectors
(`Derivation.iterate_apply_single_one_eq_col`), defined by `Γ_0 = 1` and
`Γ_{k + 1} = Γ_k.map D + Γ * Γ_k`. In general `Γ_k` is not the matrix of `(D + Γ) ^ k`, since
`D + Γ` need not be `A`-linear. -/
def iteratedConnectionMatrix (D : Derivation R A A) (Γ : Matrix n n A) : ℕ → Matrix n n A
  | 0 => 1
  | k + 1 => (D.iteratedConnectionMatrix Γ k).map D + Γ * D.iteratedConnectionMatrix Γ k

@[simp]
theorem iteratedConnectionMatrix_zero (Γ : Matrix n n A) : D.iteratedConnectionMatrix Γ 0 = 1 :=
  (rfl)

theorem iteratedConnectionMatrix_succ (Γ : Matrix n n A) (k : ℕ) :
    D.iteratedConnectionMatrix Γ (k + 1) =
      (D.iteratedConnectionMatrix Γ k).map D + Γ * D.iteratedConnectionMatrix Γ k :=
  (rfl)

@[simp]
theorem iteratedConnectionMatrix_one (Γ : Matrix n n A) : D.iteratedConnectionMatrix Γ 1 = Γ := by
  simp [iteratedConnectionMatrix_succ]

/-- Without connection matrix, the iterates of `D` kill the standard basis vectors. -/
@[simp]
theorem iteratedConnectionMatrix_zero_succ (k : ℕ) :
    D.iteratedConnectionMatrix (0 : Matrix n n A) (k + 1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedConnectionMatrix_succ, ih]; simp

/-- For a connection matrix with a single off-diagonal entry `a` at `(i, j)`, the iterate
`Γ_{k + 1}` has the single entry `D^[k] a` there. For instance, for `D = d/dx` on `𝔽_p[x]` and
`a = x ^ (p - 1)`, Wilson's theorem `(p - 1)! = -1` gives `Γ_p = Matrix.single i j (-1)`. -/
theorem iteratedConnectionMatrix_single_succ {i j : n} (hij : i ≠ j) (a : A) (k : ℕ) :
    D.iteratedConnectionMatrix (Matrix.single i j a) (k + 1) = Matrix.single i j (D^[k] a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedConnectionMatrix_succ, ih]
    simp [hij.symm, Function.iterate_succ_apply']

/-- If `f` acts on column vectors as the connection operator `D + Γ`, then the `k`-th iterate of
`f` sends the `j`-th standard basis vector to the `j`-th column of
`D.iteratedConnectionMatrix Γ k`. -/
theorem iterate_apply_single_one_eq_col {Γ : Matrix n n A} {f : (n → A) → n → A}
    (hf : ∀ v, f v = (fun i ↦ D (v i)) + Γ *ᵥ v) (k : ℕ) (j : n) :
    f^[k] (Pi.single j 1) = (D.iteratedConnectionMatrix Γ k).col j := by
  induction k with
  | zero =>
    ext i
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hf, iteratedConnectionMatrix_succ]
    ext i
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]

end IteratedConnectionMatrix

end CommSemiring

variable [CommRing A] [Algebra R A] (D : Derivation R A A)
  {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The derivative of a quadratic form `∑ i, ∑ j, M i j * (v i * v j)` whose coefficients `M i j`
are killed by `D`. The second sum vanishes for symmetric `M`. -/
theorem map_sum_sum_mul_mul {M : Matrix n n A} (hM : ∀ i j, D (M i j) = 0)
    (v : n → A) :
    D (∑ i, ∑ j, M i j * (v i * v j)) =
      2 * ∑ j, v j * ∑ i, M j i * D (v i) +
        ∑ i, ∑ j, M i j * (v j * D (v i) - v i * D (v j)) := by
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [leibniz, hM, smul_eq_mul]
  ring

/-- If a derivation acts on a square matrix `M` as the commutator with `B`, then it acts on every
power of `M` as the commutator with `B`. -/
theorem map_matrix_pow_of_map_eq_mul_sub_mul {M B : Matrix n n A} (h : M.map D = B * M - M * B)
    (m : ℕ) : (M ^ m).map D = B * M ^ m - M ^ m * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, map_matrix_mul, ih, h]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel

/-- If a derivation acts on a square matrix `M` as the commutator with `B`, then it kills the
trace of every power of `M`. -/
theorem trace_pow_eq_zero_of_map_eq_mul_sub_mul {M B : Matrix n n A}
    (h : M.map D = B * M - M * B) (m : ℕ) : D (M ^ m).trace = 0 := by
  rw [AddMonoidHom.map_trace, map_matrix_pow_of_map_eq_mul_sub_mul D h, Matrix.trace_sub,
    Matrix.trace_mul_comm, sub_self]

section Gauge

/-- **Entrywise derivative of an invertible matrix.** Differentiating `g⁻¹ * g = 1` yields
`(g⁻¹).map D = -g⁻¹ * g.map D * g⁻¹`. -/
theorem map_matrix_inv (g : Matrix.GeneralLinearGroup n A) :
    (↑g⁻¹ : Matrix n n A).map D = -(↑g⁻¹ : Matrix n n A) * (g : Matrix n n A).map D *
      (↑g⁻¹ : Matrix n n A) := by
  have h : ((↑g⁻¹ : Matrix n n A) * (g : Matrix n n A)).map D = 0 := by simp
  rw [map_matrix_mul] at h
  calc
    (↑g⁻¹ : Matrix n n A).map D =
        (↑g⁻¹ : Matrix n n A).map D * (g : Matrix n n A) * (↑g⁻¹ : Matrix n n A) := by
      simp [Matrix.mul_assoc]
    _ = -((↑g⁻¹ : Matrix n n A) * (g : Matrix n n A).map D) * (↑g⁻¹ : Matrix n n A) := by
      rw [add_eq_zero_iff_eq_neg.mp h]
    _ = -(↑g⁻¹ : Matrix n n A) * (g : Matrix n n A).map D * (↑g⁻¹ : Matrix n n A) := by simp

theorem matrixRightLogDeriv_inv (g : Matrix.GeneralLinearGroup n A) :
    D.matrixRightLogDeriv g⁻¹ = -(↑g⁻¹ : Matrix n n A) * (g : Matrix n n A).map D := by
  rw [matrixRightLogDeriv_def, map_matrix_inv, inv_inv, Matrix.mul_assoc]
  simp

/-- **Left gauge action on connection matrices along a derivation.** For `g : GL n A` and a
connection matrix `M : Matrix n n A` representing the connection operator `D + M`, changing frame
by `g` produces `g * M * g⁻¹ - g.map D * g⁻¹`. -/
def matrixGauge (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) : Matrix n n A :=
  (g : Matrix n n A) * M * (↑g⁻¹ : Matrix n n A) -
    (g : Matrix n n A).map D * (↑g⁻¹ : Matrix n n A)

theorem matrixGauge_def (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    D.matrixGauge g M =
      (g : Matrix n n A) * M * (↑g⁻¹ : Matrix n n A) -
        (g : Matrix n n A).map D * (↑g⁻¹ : Matrix n n A) :=
  (rfl)

theorem matrixGauge_eq_conj_sub_matrixRightLogDeriv (g : Matrix.GeneralLinearGroup n A)
    (M : Matrix n n A) :
    D.matrixGauge g M = (g : Matrix n n A) * M * (↑g⁻¹ : Matrix n n A) - D.matrixRightLogDeriv g :=
  (rfl)

/-- The gauge transformation by `g` changes the trace of a connection matrix by the trace of the
right logarithmic derivative of `g`. -/
theorem trace_matrixGauge (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    (D.matrixGauge g M).trace = M.trace - (D.matrixRightLogDeriv g).trace := by
  rw [matrixGauge_eq_conj_sub_matrixRightLogDeriv, Matrix.trace_sub, Matrix.trace_units_conj]

/-- The gauge action depends only on the derivation as a map, not on its ring of scalars. -/
@[simp]
theorem matrixGauge_restrictScalars (S : Type*) [CommSemiring S] [Algebra S A]
    [LinearMap.CompatibleSMul A A S R] (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    (D.restrictScalars S).matrixGauge g M = D.matrixGauge g M := by
  rw [matrixGauge_def, coe_restrictScalars, matrixGauge_def]

@[simp]
theorem matrixGauge_zero (g : Matrix.GeneralLinearGroup n A) :
    D.matrixGauge g 0 = -D.matrixRightLogDeriv g := by
  simp [matrixGauge_eq_conj_sub_matrixRightLogDeriv]

/-- The identity matrix acts trivially under `Derivation.matrixGauge`. -/
@[simp]
theorem matrixGauge_one (M : Matrix n n A) :
    D.matrixGauge (1 : Matrix.GeneralLinearGroup n A) M = M := by
  simp [matrixGauge_def]

/-- A scalar matrix acts under `Derivation.matrixGauge` by subtracting the logarithmic derivative of
the scalar. -/
@[simp]
theorem matrixGauge_scalar (u : Aˣ) (M : Matrix n n A) :
    D.matrixGauge (Matrix.GeneralLinearGroup.scalar n u) M =
      M - Matrix.scalar n (D u * ↑u⁻¹) := by
  have hM : (Matrix.GeneralLinearGroup.scalar n u : Matrix n n A) * M =
      M * (Matrix.GeneralLinearGroup.scalar n u : Matrix n n A) := by
    rw [Matrix.GeneralLinearGroup.coe_scalar]
    exact (Matrix.scalar_commute _ (Commute.all _) M).eq
  rw [matrixGauge_eq_conj_sub_matrixRightLogDeriv, matrixRightLogDeriv_scalar, hM,
    Units.mul_inv_cancel_right]

/-- **Left group action law for `Derivation.matrixGauge`**:
`D.matrixGauge (h * g) M = D.matrixGauge h (D.matrixGauge g M)`. -/
theorem matrixGauge_mul (h g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    D.matrixGauge (h * g) M = D.matrixGauge h (D.matrixGauge g M) := by
  simp only [matrixGauge_eq_conj_sub_matrixRightLogDeriv, matrixRightLogDeriv_mul, Units.val_mul,
    mul_inv_rev, mul_sub, sub_mul, Matrix.mul_assoc]
  abel

@[simp]
theorem matrixGauge_inv_matrixGauge (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    D.matrixGauge g⁻¹ (D.matrixGauge g M) = M := by
  rw [← matrixGauge_mul, inv_mul_cancel, matrixGauge_one]

@[simp]
theorem matrixGauge_matrixGauge_inv (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    D.matrixGauge g (D.matrixGauge g⁻¹ M) = M := by
  rw [← matrixGauge_mul, mul_inv_cancel, matrixGauge_one]

/-- **Frame dictionary**: rewriting in terms of `g⁻¹` converts `g⁻¹ M g + g⁻¹ (Dg)` into the left
gauge action of `g⁻¹` on `M`. -/
theorem matrixGauge_inv (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    D.matrixGauge g⁻¹ M =
      (↑g⁻¹ : Matrix n n A) * M * (g : Matrix n n A) +
        (↑g⁻¹ : Matrix n n A) * (g : Matrix n n A).map D := by
  rw [matrixGauge_eq_conj_sub_matrixRightLogDeriv, inv_inv, matrixRightLogDeriv_inv, neg_mul,
    sub_neg_eq_add]

theorem matrixGauge_inv_eq_iff {g : Matrix.GeneralLinearGroup n A} {M N : Matrix n n A} :
    D.matrixGauge g⁻¹ N = M ↔ D.matrixGauge g M = N :=
  ⟨fun h ↦ by rw [← h, matrixGauge_matrixGauge_inv],
    fun h ↦ by rw [← h, matrixGauge_inv_matrixGauge]⟩

/-- **Linear differential equation characterization of a gauge transformation**: `g` gauges `M` to
`N` if and only if `g` satisfies the Sylvester differential equation `g.map D = g * M - N * g`. -/
theorem matrixGauge_eq_iff {g : Matrix.GeneralLinearGroup n A} {M N : Matrix n n A} :
    D.matrixGauge g M = N ↔
      (g : Matrix n n A).map D = (g : Matrix n n A) * M - N * (g : Matrix n n A) := by
  constructor
  · intro h
    have hmul := congrArg (· * (g : Matrix n n A)) h
    simp only [matrixGauge_def, sub_mul, Matrix.mul_assoc, Units.inv_mul, mul_one] at hmul
    rw [sub_eq_iff_eq_add] at hmul
    rw [hmul]
    abel
  · intro h
    rw [matrixGauge_def, h, sub_mul]
    simp [Matrix.mul_assoc]

/-- **The adjoint connection of a connection matrix.** The operator
`x ↦ x.map D + (M * x - x * M)` induced by `D + M` on square matrices. It is the infinitesimal
form of the gauge action (`Derivation.matrixGauge_of_val_eq_one_sub_smul`), and the matrix form of
the adjoint connection `Derivation.adConnection` on tangent vectors, for the general linear group
(`TauCeti.GeneralLinear.tangentMatrix_adConnection`). -/
def matrixAdConnection (M : Matrix n n A) : Matrix n n A →ₗ[R] Matrix n n A :=
  (D : A →ₗ[R] A).mapMatrix + (LinearMap.mulLeft R M - LinearMap.mulRight R M)

theorem matrixAdConnection_apply (M x : Matrix n n A) :
    D.matrixAdConnection M x = x.map D + (M * x - x * M) :=
  (rfl)

/-- For the zero connection matrix, the adjoint connection is the entrywise derivative. -/
@[simp]
theorem matrixAdConnection_zero_apply (x : Matrix n n A) :
    D.matrixAdConnection 0 x = x.map D := by
  simp [matrixAdConnection_apply]

/-- **The Leibniz rule** for the adjoint connection and scalar multiplication. -/
theorem matrixAdConnection_smul (M : Matrix n n A) (a : A) (x : Matrix n n A) :
    D.matrixAdConnection M (a • x) = D a • x + a • D.matrixAdConnection M x := by
  ext i j
  simp only [matrixAdConnection_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, leibniz, smul_eq_mul]
  ring

/-- **The Leibniz rule** for the adjoint connection and matrix multiplication. -/
theorem matrixAdConnection_mul (M x y : Matrix n n A) :
    D.matrixAdConnection M (x * y) =
      D.matrixAdConnection M x * y + x * D.matrixAdConnection M y := by
  simp only [matrixAdConnection_apply, map_matrix_mul, add_mul, mul_add, sub_mul, mul_sub,
    Matrix.mul_assoc]
  abel

/-- The trace of the adjoint connection is the derivative of the trace. -/
@[simp]
theorem trace_matrixAdConnection (M x : Matrix n n A) :
    (D.matrixAdConnection M x).trace = D x.trace := by
  rw [matrixAdConnection_apply, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm M x,
    sub_self, add_zero, AddMonoidHom.map_trace]

/-- **The infinitesimal gauge action on connection matrices.** For a constant `e` with
`e ^ 2 = 0`, the gauge transformation by `1 - e x` moves `D + M` by `e` times the adjoint connection
of `x`. -/
theorem matrixGauge_of_val_eq_one_sub_smul {e : A} (he : e ^ 2 = 0) (hD : D e = 0)
    {M x : Matrix n n A} {g : Matrix.GeneralLinearGroup n A}
    (hg : (g : Matrix n n A) = 1 - e • x) :
    D.matrixGauge g M = M + e • D.matrixAdConnection M x := by
  have h1 : (e • x).map D = e • x.map D := by
    ext i j
    simp [hD]
  rw [matrixGauge_eq_iff, hg, matrixAdConnection_apply, Matrix.map_sub D (_root_.map_sub D),
    D.map_matrix_one, h1]
  -- the terms with a factor `e ^ 2` vanish
  simp only [mul_sub, add_mul, sub_mul, mul_one, one_mul, smul_add, smul_sub,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, he, zero_smul]
  abel

/-- **Change of variables in the gauge action.** Let `φ : A →+* B` satisfy the chain rule
`D' (φ a) = v * φ (D a)` for a fixed `v`. Pulling the connection `D + M` back to `D' + v φ(M)`
intertwines the gauge transformation by `g` with that by `φ(g)`. -/
theorem matrixGauge_smul_map {R' B : Type*} [CommSemiring R'] [CommRing B] [Algebra R' B]
    (D' : Derivation R' B B) {φ : A →+* B} {v : B} (hφ : ∀ a, D' (φ a) = v * φ (D a))
    (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    D'.matrixGauge (g.map φ) (v • M.map φ) = v • (D.matrixGauge g M).map φ := by
  have hmap : ((g.map φ : Matrix.GeneralLinearGroup n B) : Matrix n n B).map D' =
      v • ((g : Matrix n n A).map D).map φ := by
    ext i j
    simp [hφ]
  have hinv : (↑g⁻¹ : Matrix n n A).map φ = (↑(g.map φ)⁻¹ : Matrix n n B) := by
    rw [← (Matrix.GeneralLinearGroup.map φ).map_inv, Matrix.GeneralLinearGroup.val_map_apply]
  rw [matrixGauge_def, matrixGauge_def, Matrix.map_sub _ (map_sub φ), Matrix.map_mul,
    Matrix.map_mul, Matrix.map_mul, hmap, hinv, Matrix.GeneralLinearGroup.val_map_apply]
  simp [smul_sub]

/-- **Functoriality of `Derivation.matrixGauge`** along any ring homomorphism intertwining two
derivations. -/
theorem map_matrixGauge {R' B : Type*} [CommSemiring R'] [CommRing B] [Algebra R' B]
    (D' : Derivation R' B B) {φ : A →+* B} (hφ : ∀ a, φ (D a) = D' (φ a))
    (g : Matrix.GeneralLinearGroup n A) (M : Matrix n n A) :
    (D.matrixGauge g M).map φ = D'.matrixGauge (g.map φ) (M.map φ) := by
  simpa using (D.matrixGauge_smul_map D' (v := 1) (fun a ↦ by rw [one_mul, hφ]) g M).symm

/-- **Stabilizer subgroup** of a connection matrix `M` under `Derivation.matrixGauge`. -/
def matrixGaugeStabilizer (M : Matrix n n A) : Subgroup (Matrix.GeneralLinearGroup n A) where
  carrier := {g | D.matrixGauge g M = M}
  mul_mem' {h g} hh hg := by rw [Set.mem_ofPred_eq, matrixGauge_mul, hg, hh]
  one_mem' := D.matrixGauge_one M
  inv_mem' {g} hg := D.matrixGauge_inv_eq_iff.mpr hg

@[simp]
theorem mem_matrixGaugeStabilizer_iff {M : Matrix n n A} {g : Matrix.GeneralLinearGroup n A} :
    g ∈ D.matrixGaugeStabilizer M ↔ D.matrixGauge g M = M :=
  Iff.rfl

end Gauge

section LieDerivation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
  {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- A derivation `D` of a commutative algebra `A`, applied entrywise, as a derivation of the Lie
algebra of `n × n` matrices over `A`. -/
def matrixLieDerivation : LieDerivation R (Matrix n n A) (Matrix n n A) where
  toLinearMap := (D : A →ₗ[R] A).mapMatrix
  leibniz' M N := by
    simp only [Ring.lie_def, LinearMap.mapMatrix_apply, Derivation.coeFn_coe]
    rw [Matrix.map_sub _ (map_sub D), D.map_matrix_mul, D.map_matrix_mul]
    abel

/-- `D.matrixLieDerivation n` applies `D` to every entry. -/
@[simp]
theorem matrixLieDerivation_apply (M : Matrix n n A) :
    D.matrixLieDerivation n M = M.map D :=
  (rfl)

end LieDerivation

section Basis

variable {R' S : Type*} [CommSemiring R'] [CommRing S] [Algebra A S] [Algebra R' S]
  (D' : Derivation R' S S) (hD : ∀ a, D' (algebraMap A S a) = algebraMap A S (D a))

include hD

/-- In a basis `b`, the coordinates of `D' x` are the derivatives of the coordinates of `x` plus
the connection term `∑ r, b.repr x r * b.repr (D' (b r)) p`. -/
theorem basis_repr_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι A S) (x : S) (p : ι) :
    b.repr (D' x) p = D (b.repr x p) + ∑ r, b.repr x r * b.repr (D' (b r)) p := by
  classical
  have hsmul (c : A) (y : S) : D' (c • y) = c • D' y + D c • y := by
    rw [Algebra.smul_def, leibniz, hD, smul_eq_mul, smul_eq_mul, mul_comm y, ← Algebra.smul_def,
      ← Algebra.smul_def]
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, map_sum, sum_apply]
  simp only [hsmul, map_add, LinearEquiv.map_smul, Module.Basis.repr_self, add_apply,
    smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [add_comm]

/-- In a basis `b`, the entrywise derivative of the matrix of multiplication by `s` is the matrix
of multiplication by `D' s` plus the commutator of that matrix with the connection matrix of
`D'` in `b`. -/
theorem map_leftMulMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A S) (s : S) :
    (Algebra.leftMulMatrix b s).map D = Algebra.leftMulMatrix b (D' s) +
      (Algebra.leftMulMatrix b s * (Matrix.of fun p q => b.repr (D' (b q)) p) -
        (Matrix.of fun p q => b.repr (D' (b q)) p) * Algebra.leftMulMatrix b s) := by
  ext p q
  have h := basis_repr_apply D D' hD b (s * b q) p
  rw [leibniz, smul_eq_mul, smul_eq_mul, mul_comm (b q), map_add, add_apply,
    ← Algebra.leftMulMatrix_mulVec_repr] at h
  simp only [← Algebra.leftMulMatrix_eq_repr_mul, Matrix.mulVec, dotProduct] at h
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.of_apply]
  simp only [mul_comm (Algebra.leftMulMatrix b s _ q)] at h
  linear_combination -h

end Basis

end Derivation
