/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.Algebra.OreExtension.Derivation
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
public import TauCeti.RingTheory.Derivation.Matrix
import Mathlib.Algebra.BigOperators.Fin

/-!
# Eliminating a first-order system to a scalar differential equation

Let `B` be a commutative ring with a derivation `D`, and let `A` be a unit upper Hessenberg matrix
of order `m + 1` over `B`: it has ones on the subdiagonal and zeros below it. In the linear system
`y' + A y = 0` for a column vector `y = (y₀, …, yₘ)`, the equation of index `i + 1` reads

`yᵢ + yᵢ₊₁' + ∑_{j > i} Aᵢ₊₁,ⱼ yⱼ = 0`,

so the equations of positive index express all coordinates through the last one, `yᵢ = Pᵢ yₘ` for
differential operators `Pᵢ` of degree `m - i`. The equation of index `0` then becomes a scalar
differential equation `L yₘ = 0` with `L` monic of degree `m + 1`, after multiplication by `(-1)ᵐ`.

The operators live in the ring `D.OperatorRing` of differential operators `∑ bᵢ Xⁱ` over `B`, in
which `X b = b X + b'`. The systems are considered for vectors with entries in any left module `M`
over this ring. For `M = B` the variable `X` acts by `D`, and for `M = D.OperatorRing` the vector
`(P₀, …, Pₘ)` is itself the universal solution of the equations of positive index.

## Main definitions

* `Derivation.matrixConnection D A`: the connection operator `y ↦ y' + A y`.
* `Derivation.eliminationVector D A`: the operators `(P₀, …, Pₘ)`, with `Pₘ = 1`.
* `Derivation.scalarOperator D A`: the scalar operator `L`.
* `Derivation.OperatorRing.map`: the functoriality of the ring of differential operators.

## Main results

* `Derivation.matrixConnection_matrixGauge`: the gauge transform of `A` by `g` corresponds to
  conjugating the connection operator by `g`.
* `Derivation.forall_matrixConnection_succ_eq_zero_iff`: the equations of positive index are
  equivalent to `yᵢ = Pᵢ yₘ`.
* `Derivation.matrixConnection_eq_zero_iff`: the solutions of the system are the vectors
  `(P₀ f, …, Pₘ f)` with `L f = 0`.
* `Derivation.coeff_eliminationVector`, `Derivation.coeff_scalarOperator`: the degrees and the
  leading coefficients of `Pᵢ` and `L`.
* `Derivation.coeff_scalarOperator_eq_trace`: the subleading coefficient of `L` is the trace of `A`.
* `Derivation.scalarOperator_fin_two`: the operator `L` for matrices of order two.
* `Derivation.map_scalarOperator`: `L` is natural in the coefficient algebra.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.2.5, equations (4.2-13) and (4.2-14).
-/

public noncomputable section

open TauCeti TauCeti.OreExtension
open scoped Matrix.Module

namespace Derivation

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- The signs of the ring of differential operators are constants. -/
theorem OperatorRing.C_neg_one_pow (k : ℕ) : (C ((-1) ^ k) : D.OperatorRing) = (-1) ^ k := by
  rw [← CRingHom_eq_C, map_pow, map_neg, map_one]

/-- Regarding matrices over `B` as matrices of differential operators is multiplicative. -/
theorem OperatorRing.map_C_mul {l m n : Type*} [Fintype m] (N : Matrix l m B) (N' : Matrix m n B) :
    (N * N').map (C : B → D.OperatorRing) = N.map C * N'.map C := by
  ext1 i j
  simp [Matrix.mul_apply, map_sum]

section Connection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module D.OperatorRing M]

/-- The connection operator `D + A` on vectors with entries in a left module `M` over the
differential operators, where `D` acts through `X`: the `i`-th entry of the image of `y` is
`X • yᵢ + ∑ⱼ Aᵢⱼ • yⱼ`. For `M = B` this is the operator `y ↦ y' + A y`
(`Derivation.matrixConnection_eq`). -/
def matrixConnection (A : Matrix ι ι B) : (ι → M) →+ (ι → M) where
  toFun y := (X : D.OperatorRing) • y + A.map (C : B → D.OperatorRing) • y
  map_zero' := by simp
  map_add' y z := by simp only [smul_add]; abel

theorem matrixConnection_def (A : Matrix ι ι B) (y : ι → M) :
    D.matrixConnection A y = (X : D.OperatorRing) • y + A.map (C : B → D.OperatorRing) • y :=
  (rfl)

theorem matrixConnection_apply (A : Matrix ι ι B) (y : ι → M) (i : ι) :
    D.matrixConnection A y i =
      (X : D.OperatorRing) • y i + ∑ j, (C (A i j) : D.OperatorRing) • y j := by
  simp [matrixConnection_def]

/-- On vectors with entries in `B`, the connection operator is `y ↦ y' + A y`. -/
theorem matrixConnection_eq (A : Matrix ι ι B) (y : ι → B) :
    D.matrixConnection A y = D ∘ y + A.mulVec y := by
  ext i
  simp [matrixConnection_apply, Matrix.mulVec, dotProduct]

/-- The connection operator commutes with maps of modules over the differential operators. -/
theorem matrixConnection_comp {M' : Type*} [AddCommGroup M'] [Module D.OperatorRing M']
    (f : M →ₗ[D.OperatorRing] M') (A : Matrix ι ι B) (y : ι → M) :
    D.matrixConnection A (f ∘ y) = f ∘ D.matrixConnection A y := by
  ext i
  simp [matrixConnection_apply]

/-- **Gauge equivariance**: the connection operator of the gauge transform `g A g⁻¹ - (Dg) g⁻¹`
is the conjugate `g (D + A) g⁻¹`. -/
theorem matrixConnection_matrixGauge (g : Matrix.GeneralLinearGroup ι B) (A : Matrix ι ι B)
    (y : ι → M) :
    D.matrixConnection (D.matrixGauge g A) ((g : Matrix ι ι B).map (C : B → D.OperatorRing) • y) =
      (g : Matrix ι ι B).map (C : B → D.OperatorRing) • D.matrixConnection A y := by
  have hX : (X : D.OperatorRing) • (g : Matrix ι ι B).map (C : B → D.OperatorRing) • y =
      (g : Matrix ι ι B).map (C : B → D.OperatorRing) • (X : D.OperatorRing) • y +
        ((g : Matrix ι ι B).map D).map (C : B → D.OperatorRing) • y := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Matrix.Module.smul_apply, Finset.smul_sum,
      Matrix.map_apply, ← Finset.sum_add_distrib, ← mul_smul, OperatorRing.X_mul_C, add_smul]
  have hA : D.matrixGauge g A * (g : Matrix ι ι B) =
      (g : Matrix ι ι B) * A - (g : Matrix ι ι B).map D := by
    rw [D.matrixGauge_eq_iff.1 rfl, sub_sub_cancel]
  rw [matrixConnection_def, hX, ← mul_smul, ← OperatorRing.map_C_mul, hA,
    Matrix.map_sub _ (map_sub C), OperatorRing.map_C_mul, sub_smul, mul_smul,
    matrixConnection_def, smul_add]
  abel

end Connection

/-! ### Elimination -/

section Elimination

variable {m : ℕ} {M : Type*} [AddCommGroup M] [Module D.OperatorRing M]

/-- For a unit upper Hessenberg matrix `A`, the coordinate `i + 1` of `(D + A) y` is `yᵢ` plus an
expression in the coordinates of `y` after the `i`-th. -/
theorem matrixConnection_apply_succ {A : Matrix (Fin (m + 2)) (Fin (m + 2)) B}
    (hA : A.IsUnitUpperHessenberg) (y : Fin (m + 2) → M) (i : Fin (m + 1)) :
    D.matrixConnection A y i.succ = (if i = 0 then y 0 else 0) +
      D.matrixConnection (A.submatrix Fin.succ Fin.succ) (Fin.tail y) i := by
  rw [matrixConnection_apply, matrixConnection_apply, Fin.sum_univ_succ, hA.apply_succ_zero]
  split_ifs <;> simp [Fin.tail, add_left_comm]

/-- The differential operators `P₀, …, Pₘ` which express the coordinates of a vector `y` through
the last one, `yᵢ = Pᵢ yₘ`, when all coordinates of `y' + A y` but the first vanish. Here `A` is a
unit upper Hessenberg matrix, and the `Pᵢ` are found from the last to the first
(`Derivation.forall_matrixConnection_succ_eq_zero_iff`). -/
def eliminationVector : {m : ℕ} → Matrix (Fin (m + 1)) (Fin (m + 1)) B →
    Fin (m + 1) → D.OperatorRing
  | 0, _ => 1
  | _ + 1, A =>
    Fin.cons (-D.matrixConnection (A.submatrix Fin.succ Fin.succ)
      (eliminationVector (A.submatrix Fin.succ Fin.succ)) 0)
      (eliminationVector (A.submatrix Fin.succ Fin.succ))

theorem eliminationVector_eq_cons (A : Matrix (Fin (m + 2)) (Fin (m + 2)) B) :
    D.eliminationVector A = Fin.cons (-D.matrixConnection (A.submatrix Fin.succ Fin.succ)
      (D.eliminationVector (A.submatrix Fin.succ Fin.succ)) 0)
      (D.eliminationVector (A.submatrix Fin.succ Fin.succ)) :=
  (rfl)

@[simp]
theorem eliminationVector_last (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    D.eliminationVector A (Fin.last m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [eliminationVector_eq_cons, ← Fin.succ_last, Fin.cons_succ, ih]

/-- **The scalar differential operator of a system.** For a unit upper Hessenberg matrix `A` of
order `m + 1`, eliminating all coordinates of `y` but the last from the system `y' + A y = 0` leaves
the equation `L yₘ = 0` (`Derivation.matrixConnection_eq_zero_iff`). The sign `(-1)ᵐ` makes `L`
monic. -/
def scalarOperator (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) : D.OperatorRing :=
  (-1) ^ m * D.matrixConnection A (D.eliminationVector A) 0

theorem scalarOperator_def (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    D.scalarOperator A = (-1) ^ m * D.matrixConnection A (D.eliminationVector A) 0 :=
  (rfl)

theorem matrixConnection_eliminationVector_succ {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) (i : Fin m) :
    D.matrixConnection A (D.eliminationVector A) i.succ = 0 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [D.matrixConnection_apply_succ hA, eliminationVector_eq_cons, Fin.tail_cons, Fin.cons_zero]
    cases i using Fin.cases with
    | zero => simp
    | succ i => rw [ite_eq_right i.succ_ne_zero, ih hA.submatrix_succ, add_zero]

/-- The connection operator maps the elimination vector to `((-1)ᵐ L, 0, …, 0)`. -/
theorem matrixConnection_eliminationVector {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) :
    D.matrixConnection A (D.eliminationVector A) =
      Pi.single 0 ((-1) ^ m * D.scalarOperator A) := by
  ext1 i
  cases i using Fin.cases with
  | zero =>
    rw [Pi.single_eq_same, scalarOperator_def, ← mul_assoc, ← pow_add,
      (Even.add_self m).neg_one_pow, one_mul]
  | succ i => rw [D.matrixConnection_eliminationVector_succ hA, Pi.single_eq_of_ne i.succ_ne_zero]

/-- The connection operator on the vector of the `Pᵢ v`. -/
theorem matrixConnection_eliminationVector_smul {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) (v : M) :
    D.matrixConnection A (fun i ↦ D.eliminationVector A i • v) =
      Pi.single 0 ((-1 : D.OperatorRing) ^ m • D.scalarOperator A • v) := by
  have h := D.matrixConnection_comp (LinearMap.toSpanSingleton D.OperatorRing M v) A
    (D.eliminationVector A)
  rw [D.matrixConnection_eliminationVector hA] at h
  refine h.trans (funext fun i ↦ ?_)
  cases i using Fin.cases <;> simp [mul_smul]

/-- **Elimination.** For a unit upper Hessenberg matrix `A`, all coordinates of `y' + A y` but the
first vanish exactly when `yᵢ = Pᵢ yₘ` for all `i`. -/
theorem forall_matrixConnection_succ_eq_zero_iff {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) {y : Fin (m + 1) → M} :
    (∀ i : Fin m, D.matrixConnection A y i.succ = 0) ↔
      ∀ i, y i = D.eliminationVector A i • y (Fin.last m) := by
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · induction m with
    | zero =>
      intro i
      obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
      rw [eliminationVector_last, one_smul]
    | succ m ih =>
      simp only [D.matrixConnection_apply_succ hA] at h
      have ht := ih hA.submatrix_succ (y := Fin.tail y)
        fun i ↦ by simpa [i.succ_ne_zero] using h i.succ
      -- the first coordinate is determined by the second equation
      have h0 := h 0
      rw [ite_eq_left rfl, funext ht, add_eq_zero_iff_eq_neg,
        D.matrixConnection_eliminationVector_smul hA.submatrix_succ, Pi.single_eq_same] at h0
      intro i
      rw [eliminationVector_eq_cons]
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, h0, D.matrixConnection_eliminationVector hA.submatrix_succ,
          Pi.single_eq_same, neg_smul, mul_smul]
        -- the last entry of `Fin.tail y` is the last entry of `y`
        rfl
      | succ i => exact ht i
  · rw [funext h, D.matrixConnection_eliminationVector_smul hA,
      Pi.single_eq_of_ne i.succ_ne_zero]

/-- **The scalar equation of a system.** For a unit upper Hessenberg matrix `A`, the vector `y`
solves `y' + A y = 0` exactly when its last coordinate solves the scalar equation `L yₘ = 0` and the
others are `yᵢ = Pᵢ yₘ`. -/
theorem matrixConnection_eq_zero_iff {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) {y : Fin (m + 1) → M} :
    D.matrixConnection A y = 0 ↔ (∀ i, y i = D.eliminationVector A i • y (Fin.last m)) ∧
      D.scalarOperator A • y (Fin.last m) = 0 := by
  rw [← D.forall_matrixConnection_succ_eq_zero_iff hA, funext_iff, Fin.forall_fin_succ, and_comm]
  refine and_congr_right fun h ↦ ?_
  rw [funext ((D.forall_matrixConnection_succ_eq_zero_iff hA).1 h),
    D.matrixConnection_eliminationVector_smul hA, Pi.single_eq_same]
  have hu : IsUnit ((-1 : D.OperatorRing) ^ m) := isUnit_one.neg.pow m
  simp [hu.smul_eq_zero]

/-- A vector `P` of differential operators with last entry `1` for which all coordinates of
`(D + A) P` but the first vanish is the elimination vector. -/
theorem eq_eliminationVector {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) {P : Fin (m + 1) → D.OperatorRing} (hlast : P (Fin.last m) = 1)
    (hP : ∀ i : Fin m, D.matrixConnection A P i.succ = 0) : P = D.eliminationVector A :=
  funext fun i ↦ by
    rw [(D.forall_matrixConnection_succ_eq_zero_iff hA).1 hP i, hlast, smul_eq_mul, mul_one]

end Elimination

/-! ### Degrees -/

section Degree

variable {m : ℕ}

private theorem coeff_matrixConnection_zero {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    {P : Fin (m + 1) → D.OperatorRing}
    (hP : ∀ (i : Fin (m + 1)) (k : ℕ), m ≤ i + k →
      coeff (P i) k = if i + k = m then (-1) ^ k else 0) {k : ℕ} (hk : m ≤ k) :
    coeff (D.matrixConnection A P 0) (k + 1) = if k = m then (-1) ^ m else 0 := by
  have hsum : ∑ j, coeff (C (A 0 j) * P j) (k + 1) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [coeff_C_mul, hP j _ (by omega), ite_eq_right (by omega), mul_zero]
  simp only [matrixConnection_apply, smul_eq_mul, coeff_add, finsetSum_coeff, hsum, add_zero]
  rw [coeff_X_mul_succ, hP 0 k (by simpa), hP 0 (k + 1) (by simp; omega)]
  split_ifs <;> simp_all

/-- The operator `Pᵢ` has degree at most `m - i`, with coefficient `(-1)ᵐ⁻ⁱ` in that degree. -/
theorem coeff_eliminationVector (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) (i : Fin (m + 1))
    {k : ℕ} (hk : m ≤ i + k) :
    coeff (D.eliminationVector A i) k = if i + k = m then (-1) ^ k else 0 := by
  induction m generalizing k with
  | zero =>
    obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
    rw [eliminationVector_last, ← C_one, coeff_C]
    by_cases h : k = 0 <;> simp [h]
  | succ m ih =>
    rw [eliminationVector_eq_cons]
    cases i using Fin.cases with
    | zero =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
      rw [Fin.cons_zero, coeff_neg, D.coeff_matrixConnection_zero (fun i k hk ↦ ih _ i hk)
        (by simpa using hk)]
      by_cases h : k = m <;> simp [h, pow_succ]
    | succ i =>
      rw [Fin.cons_succ, ih _ i (by simp at hk; omega)]
      simp only [Fin.val_succ]
      congr 1
      exact propext (by omega)

/-- The scalar operator of a matrix of order `m + 1` is monic of degree `m + 1`. -/
theorem coeff_scalarOperator (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) {k : ℕ} (hk : m < k) :
    coeff (D.scalarOperator A) k = if k = m + 1 then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [scalarOperator_def, ← OperatorRing.C_neg_one_pow, coeff_C_mul,
    D.coeff_matrixConnection_zero (fun i k hk ↦ D.coeff_eliminationVector A i hk) (by omega)]
  by_cases h : k = m <;> simp [h, ← mul_pow]

/-- The scalar operator of a matrix of order `m + 1` has leading coefficient `1`. -/
@[simp]
theorem coeff_scalarOperator_succ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    coeff (D.scalarOperator A) (m + 1) = 1 := by
  rw [D.coeff_scalarOperator A m.lt_succ_self, ite_eq_left rfl]

theorem natDegree_scalarOperator_le (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    (D.scalarOperator A).natDegree ≤ m + 1 :=
  natDegree_le_iff.2 fun k hk ↦ by
    rw [D.coeff_scalarOperator A (by omega), ite_eq_right (by omega)]

private theorem coeff_matrixConnection_eq_trace (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    coeff (D.matrixConnection A (D.eliminationVector A) 0) m = (-1) ^ m * A.trace := by
  induction m with
  | zero =>
    rw [matrixConnection_apply, Fin.sum_univ_one, ← Fin.last_zero, eliminationVector_last]
    simp [Matrix.trace]
  | succ m ih =>
    have hsum : ∑ j, coeff (C (A 0 j) * D.eliminationVector A j) (m + 1) =
        A 0 0 * (-1) ^ (m + 1) := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun j _ hj ↦ ?_]
      · rw [coeff_C_mul, D.coeff_eliminationVector A 0 (by simp), ite_eq_left (by simp)]
      · have := Fin.val_ne_zero_iff.2 hj
        rw [coeff_C_mul, D.coeff_eliminationVector A j (by omega), ite_eq_right (by omega),
          mul_zero]
    -- the first entry of the elimination vector is given by the matrix of order `m + 1`
    have h0 : coeff (D.eliminationVector A 0) m =
        -((-1) ^ m * (A.submatrix Fin.succ Fin.succ).trace) := by
      rw [eliminationVector_eq_cons, Fin.cons_zero, coeff_neg, ih]
    rw [matrixConnection_apply]
    simp only [smul_eq_mul, coeff_add, finsetSum_coeff, hsum]
    rw [coeff_X_mul_succ, h0, D.coeff_eliminationVector A 0 (by simp), ite_eq_left (by simp),
      show A.trace = A 0 0 + (A.submatrix Fin.succ Fin.succ).trace from Fin.sum_univ_succ _]
    simp [pow_succ]
    ring

/-- The coefficient of the scalar operator after the leading one is the trace of the matrix. -/
theorem coeff_scalarOperator_eq_trace (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    coeff (D.scalarOperator A) m = A.trace := by
  rw [scalarOperator_def, ← OperatorRing.C_neg_one_pow, coeff_C_mul,
    coeff_matrixConnection_eq_trace, ← mul_assoc, ← mul_pow]
  simp

/-- The scalar operator of a system of order two: eliminating `y₁ = -(y₂' + d y₂)` from
`y₁' + a y₁ + b y₂ = 0` gives `y₂'' + (a + d) y₂' + (d' + a d - b) y₂ = 0`. For `d = -a` this is
`y₂'' = (b + a² + a') y₂`, without a first-order term. -/
theorem scalarOperator_fin_two (a b d : B) :
    D.scalarOperator !![a, b; 1, d] = X ^ 2 + C (a + d) * X + C (D d + a * d - b) := by
  have h1 : D.eliminationVector !![a, b; 1, d] 1 = 1 := D.eliminationVector_last _
  have h0 : D.eliminationVector !![a, b; 1, d] 0 = -(X + C d) := by
    have h : (!![a, b; 1, d].submatrix Fin.succ Fin.succ : Matrix (Fin 1) (Fin 1) B) 0 0 = d := by
      simp
    rw [eliminationVector_eq_cons, Fin.cons_zero, matrixConnection_apply, Fin.sum_univ_one, h,
      ← Fin.last_zero, eliminationVector_last, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [scalarOperator_def, matrixConnection_apply, Fin.sum_univ_two, h0, h1]
  simp only [smul_eq_mul, mul_neg, mul_add, OperatorRing.X_mul_C, map_add, map_sub, C_mul]
  simp [add_mul, sq]
  abel

end Degree

/-! ### Change of coefficients -/

section Map

variable {B' : Type*} [CommRing B'] [Algebra R B'] {D} {D' : Derivation R B' B'}
  (φ : B →ₐ[R] B') (hφ : ∀ b, φ (D b) = D' (φ b))

/-- An algebra homomorphism which commutes with the derivations induces a homomorphism of the rings
of differential operators, which fixes `X`. -/
def OperatorRing.map : D.OperatorRing →ₐ[R] D'.OperatorRing :=
  mapAlgHom φ (fun _ ↦ rfl) (by simpa using hφ)

@[simp]
theorem OperatorRing.map_C (b : B) : OperatorRing.map φ hφ (C b) = C (φ b) :=
  mapAlgHom_C ..

@[simp]
theorem OperatorRing.map_X : OperatorRing.map φ hφ X = X :=
  mapAlgHom_X ..

/-- The connection operator is natural in the coefficient algebra. -/
theorem map_matrixConnection {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι B)
    (y : ι → D.OperatorRing) (i : ι) :
    OperatorRing.map φ hφ (D.matrixConnection A y i) =
      D'.matrixConnection (A.map φ) (OperatorRing.map φ hφ ∘ y) i := by
  simp [matrixConnection_apply]

/-- The elimination vector is natural in the coefficient algebra. -/
theorem map_eliminationVector {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    OperatorRing.map φ hφ ∘ D.eliminationVector A = D'.eliminationVector (A.map φ) := by
  induction m with
  | zero =>
    ext1 i
    obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
    simp only [Function.comp_apply, eliminationVector_last, map_one]
  | succ m ih =>
    ext1 i
    rw [Function.comp_apply, eliminationVector_eq_cons, eliminationVector_eq_cons,
      Matrix.submatrix_map, ← ih]
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero, Fin.cons_zero, map_neg, map_matrixConnection]
    | succ i => rw [Fin.cons_succ, Fin.cons_succ, Function.comp_apply]

/-- **Naturality of the scalar operator** in the coefficient algebra. -/
@[simp]
theorem map_scalarOperator {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    OperatorRing.map φ hφ (D.scalarOperator A) = D'.scalarOperator (A.map φ) := by
  rw [scalarOperator_def, scalarOperator_def, map_mul, map_pow, map_neg, map_one,
    map_matrixConnection, map_eliminationVector]

end Map

end Derivation
