/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
public import TauCeti.RingTheory.Derivation.Matrix.Connection
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Ring.Parity

/-!
# Eliminating a first-order system to a scalar differential equation

Let `B` be a commutative ring with a derivation `D`, and let `A` be a unit upper Hessenberg matrix
of order `m + 1` over `B`: it has ones on the subdiagonal and zeros below it. In the linear system
`y' + A y = 0` for a column vector `y = (y₀, …, yₘ)`, the equation of index `i + 1` reads

`yᵢ + yᵢ₊₁' + ∑_{j > i} Aᵢ₊₁,ⱼ yⱼ = 0`,

so the equations of positive index express all coordinates through the last one, `yᵢ = Pᵢ yₘ` for
differential operators `Pᵢ` of degree at most `m - i`. The equation of index `0` then becomes a
scalar differential equation `L yₘ = 0` with `L` monic of degree `m + 1`, after multiplication by
`(-1)ᵐ`. Here monic of degree `m + 1` means that the coefficient of `Xᵐ⁺¹` is `1` and the higher
coefficients vanish; if `B` is nontrivial, the degree is then exactly `m + 1`.

The operators live in the ring `D.OperatorRing` of differential operators `∑ bᵢ Xⁱ` over `B`, in
which `X b = b X + b'`. The connection operator `y ↦ y' + A y` (`Derivation.matrixConnection`) is
considered for vectors with entries in any left module `M` over this ring. For `M = B` the variable
`X` acts by `D`, and for `M = D.OperatorRing` the vector `(P₀, …, Pₘ)` is itself the universal
solution of the equations of positive index.

## Main definitions

* `Derivation.eliminationVector D A`: the operators `(P₀, …, Pₘ)`, with `Pₘ = 1`.
* `Derivation.scalarOperator D A`: the scalar operator `L`.

## Main results

* `Derivation.forall_matrixConnection_succ_eq_zero_iff`: the equations of positive index are
  equivalent to `yᵢ = Pᵢ yₘ`.
* `Derivation.matrixConnection_eq_zero_iff`: the solutions of the system are the vectors
  `(P₀ f, …, Pₘ f)` with `L f = 0`.
* `Derivation.scalarOperator_congr`: `L` only depends on the entries on and above the diagonal.
* `Derivation.coeff_eliminationVector`, `Derivation.coeff_scalarOperator`,
  `Derivation.natDegree_scalarOperator`, `Derivation.leadingCoeff_scalarOperator`: high-degree
  coefficients of `Pᵢ` and `L`, and the degree and leading coefficient of `L`.
* `Derivation.coeff_scalarOperator_eq_trace`: the subleading coefficient of `L` is the trace of `A`.
* `Derivation.scalarOperator_fin_one`, `Derivation.scalarOperator_fin_two`: the operator `L` for
  matrices of order one and two.
* `Derivation.map_scalarOperator`: `L` is natural in the coefficient ring.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.2.5, equations (4.2-13) and (4.2-14).
-/

public noncomputable section

open TauCeti TauCeti.OreExtension
open scoped Matrix.Module

namespace Derivation

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] (D : Derivation R B B)

/-! ### Elimination -/

section Elimination

variable {m : ℕ} {M : Type*} [AddCommGroup M] [Module D.OperatorRing M]

/-- For a unit upper Hessenberg matrix `A`, the coordinate `i + 1` of `(D + A) y` is the coordinate
`i` of `(D + A') (y₁, …, yₘ)`, where `A'` is `A` without its first row and column, plus `y₀` if
`i = 0`. -/
theorem matrixConnection_apply_succ {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) (y : Fin (m + 1) → M) (i : Fin m) :
    D.matrixConnection A y i.succ = (if (i : ℕ) = 0 then y 0 else 0) +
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

/-- The elimination vector only depends on the entries of the matrix on and above the diagonal in
the rows after the first. -/
theorem eliminationVector_congr {A A' : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (h : ∀ i j, 0 < i → i ≤ j → A i j = A' i j) :
    D.eliminationVector A = D.eliminationVector A' := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h' (i j : Fin (m + 1)) (hij : i ≤ j) :
        A.submatrix Fin.succ Fin.succ i j = A'.submatrix Fin.succ Fin.succ i j :=
      h _ _ i.succ_pos (Fin.succ_le_succ_iff.2 hij)
    rw [eliminationVector_eq_cons, eliminationVector_eq_cons, ih fun i j _ ↦ h' i j,
      matrixConnection_apply, matrixConnection_apply]
    simp only [h' 0 _ (Fin.zero_le _)]

/-- The scalar operator only depends on the entries of the matrix on and above the diagonal. -/
theorem scalarOperator_congr {A A' : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (h : ∀ i j, i ≤ j → A i j = A' i j) : D.scalarOperator A = D.scalarOperator A' := by
  rw [scalarOperator_def, scalarOperator_def, D.eliminationVector_congr fun i j _ ↦ h i j,
    matrixConnection_apply,
    matrixConnection_apply]
  simp only [h 0 _ (Fin.zero_le _)]

theorem matrixConnection_eliminationVector_succ {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) (i : Fin m) :
    D.matrixConnection A (D.eliminationVector A) i.succ = 0 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [D.matrixConnection_apply_succ hA, eliminationVector_eq_cons, Fin.tail_cons, Fin.cons_zero]
    cases i using Fin.cases with
    | zero => simp
    | succ i => rw [ite_eq_right (by simp), ih hA.submatrix_succ, add_zero]

/-- For a unit upper Hessenberg matrix `A`, the connection operator maps the elimination vector to
`((-1)ᵐ L, 0, …, 0)`. -/
theorem matrixConnection_eliminationVector {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) :
    D.matrixConnection A (D.eliminationVector A) =
      Pi.single 0 ((-1) ^ m * D.scalarOperator A) := by
  ext1 i
  cases i using Fin.cases with
  | zero =>
    rw [Pi.single_eq_same, scalarOperator_def, neg_one_pow_mul_neg_one_pow_mul]
  | succ i => rw [D.matrixConnection_eliminationVector_succ hA, Pi.single_eq_of_ne i.succ_ne_zero]

/-- For a unit upper Hessenberg matrix `A`, the connection operator maps `(P₀ v, …, Pₘ v)` to
`((-1)ᵐ L v, 0, …, 0)`. -/
theorem matrixConnection_eliminationVector_smul {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B}
    (hA : A.IsUnitUpperHessenberg) (v : M) :
    D.matrixConnection A (fun i ↦ D.eliminationVector A i • v) =
      Pi.single 0 ((-1 : D.OperatorRing) ^ m • D.scalarOperator A • v) := by
  have h := D.matrixConnection_comp (LinearMap.toSpanSingleton D.OperatorRing M v) A
    (D.eliminationVector A)
  simp only [D.matrixConnection_eliminationVector hA, Function.comp_def,
    LinearMap.toSpanSingleton_apply] at h
  rw [h]
  ext1 i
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
      have hlast : Fin.tail y (Fin.last m) = y (Fin.last (m + 1)) := by simp [Fin.tail]
      rw [hlast] at ht
      -- the first coordinate is determined by the second equation
      have h0 := h 0
      rw [ite_eq_left (by simp), funext ht, add_eq_zero_iff_eq_neg,
        D.matrixConnection_eliminationVector_smul hA.submatrix_succ, Pi.single_eq_same] at h0
      intro i
      rw [eliminationVector_eq_cons]
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, h0, D.matrixConnection_eliminationVector hA.submatrix_succ,
          Pi.single_eq_same, neg_smul, mul_smul]
      | succ i => simpa only [Fin.cons_succ, Fin.tail] using ht i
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

/-- For a unit upper Hessenberg matrix `A`, a vector `P` of differential operators with last entry
`1` for which all coordinates of `(D + A) P` but the first vanish is the elimination vector. -/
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
  rw [coeff_X_mul_succ, hP 0 k (by simpa), hP 0 (k + 1) (by rw [Fin.val_zero]; omega)]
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
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rw [Fin.val_zero] at hk; omega⟩
      rw [Fin.cons_zero, coeff_neg, D.coeff_matrixConnection_zero (fun i k hk ↦ ih _ i hk)
        (by simpa using hk)]
      by_cases h : k = m <;> simp [h, pow_succ]
    | succ i =>
      rw [Fin.cons_succ, ih _ i (by rw [Fin.val_succ] at hk; omega)]
      have hik : (i.succ : ℕ) + k = m + 1 ↔ i + k = m := by rw [Fin.val_succ]; omega
      simp only [hik]

/-- The operator `Pᵢ` has degree at most `m - i`. -/
theorem coeff_eliminationVector_of_lt (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) {i : Fin (m + 1)}
    {k : ℕ} (hk : m < i + k) : coeff (D.eliminationVector A i) k = 0 := by
  rw [D.coeff_eliminationVector A i hk.le, ite_eq_right hk.ne']

/-- The coefficient of `Pᵢ` in degree `m - i` is `(-1)ᵐ⁻ⁱ`. -/
theorem coeff_eliminationVector_rev (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) (i : Fin (m + 1)) :
    coeff (D.eliminationVector A i) i.rev = (-1) ^ (i.rev : ℕ) := by
  have hi : (i : ℕ) + i.rev = m := by rw [add_comm, Fin.rev_add_cast]
  rw [D.coeff_eliminationVector A i hi.ge, ite_eq_left hi]

/-- The scalar operator of a matrix of order `m + 1` has degree at most `m + 1`, with coefficient
`1` in that degree. -/
theorem coeff_scalarOperator (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) {k : ℕ} (hk : m < k) :
    coeff (D.scalarOperator A) k = if k = m + 1 then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [scalarOperator_def, ← C_neg_one_pow, coeff_C_mul,
    D.coeff_matrixConnection_zero (fun i k hk ↦ D.coeff_eliminationVector A i hk) (by omega)]
  by_cases h : k = m <;> simp [h, neg_one_pow_mul_neg_one_pow]

/-- The coefficient of `Xᵐ⁺¹` in the scalar operator of a matrix of order `m + 1` is `1`. -/
@[simp]
theorem coeff_scalarOperator_succ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    coeff (D.scalarOperator A) (m + 1) = 1 := by
  rw [D.coeff_scalarOperator A m.lt_succ_self, ite_eq_left rfl]

theorem natDegree_scalarOperator_le (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    (D.scalarOperator A).natDegree ≤ m + 1 :=
  natDegree_le_iff.2 fun k hk ↦ by
    rw [D.coeff_scalarOperator A (by omega), ite_eq_right (by omega)]

/-- Over a nontrivial coefficient ring, the scalar operator of a matrix of order `m + 1` has
degree `m + 1`. -/
@[simp]
theorem natDegree_scalarOperator [Nontrivial B] (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    (D.scalarOperator A).natDegree = m + 1 :=
  (D.natDegree_scalarOperator_le A).antisymm
    (le_natDegree_of_ne_zero (by rw [D.coeff_scalarOperator_succ]; exact one_ne_zero))

/-- The scalar operator of any matrix of order `m + 1` is monic: its leading coefficient is `1`. -/
@[simp]
theorem leadingCoeff_scalarOperator (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    (D.scalarOperator A).leadingCoeff = 1 := by
  nontriviality B
  rw [leadingCoeff_def, D.natDegree_scalarOperator A, D.coeff_scalarOperator_succ]

/-- Over a nontrivial coefficient ring, the scalar operator of a matrix of order `m + 1` is
nonzero. -/
@[simp]
theorem scalarOperator_ne_zero [Nontrivial B] (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    D.scalarOperator A ≠ 0 := by
  intro h
  have h0 := D.leadingCoeff_scalarOperator A
  rw [h, leadingCoeff_zero] at h0
  exact zero_ne_one h0

private theorem coeff_matrixConnection_eq_trace (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    coeff (D.matrixConnection A (D.eliminationVector A) 0) m = (-1) ^ m * A.trace := by
  induction m with
  | zero =>
    rw [matrixConnection_apply, Fin.sum_univ_one, ← Fin.last_zero, eliminationVector_last]
    simp [Matrix.trace]
  | succ m ih =>
    have hlead : coeff (D.eliminationVector A 0) (m + 1) = (-1) ^ (m + 1) := by
      simpa using D.coeff_eliminationVector_rev A 0
    have hsum : ∑ j, coeff (C (A 0 j) * D.eliminationVector A j) (m + 1) =
        A 0 0 * (-1) ^ (m + 1) := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun j _ hj ↦ ?_]
      · rw [coeff_C_mul, hlead]
      · have := Fin.val_ne_zero_iff.2 hj
        rw [coeff_C_mul, D.coeff_eliminationVector_of_lt A (by omega), mul_zero]
    -- the first entry of the elimination vector is given by the matrix of order `m + 1`
    have h0 : coeff (D.eliminationVector A 0) m =
        -((-1) ^ m * (A.submatrix Fin.succ Fin.succ).trace) := by
      rw [eliminationVector_eq_cons, Fin.cons_zero, coeff_neg, ih]
    rw [matrixConnection_apply]
    simp only [smul_eq_mul, coeff_add, finsetSum_coeff, hsum]
    rw [coeff_X_mul_succ, h0, hlead, ← Matrix.trace_submatrix_succ A]
    have hD : D ((-1) ^ (m + 1)) = 0 := by simp
    rw [AlgHom.id_apply, D.toSigmaDerivation_apply, hD]
    ring

/-- The coefficient of the scalar operator after the leading one is the trace of the matrix. -/
@[simp]
theorem coeff_scalarOperator_eq_trace (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    coeff (D.scalarOperator A) m = A.trace := by
  rw [scalarOperator_def, ← C_neg_one_pow, coeff_C_mul, coeff_matrixConnection_eq_trace,
    neg_one_pow_mul_neg_one_pow_mul]

/-- The scalar operator of a system of order one: `y₀' + A 0 0 * y₀ = 0` gives `X + C (A 0 0)`. -/
theorem scalarOperator_fin_one (A : Matrix (Fin 1) (Fin 1) B) :
    D.scalarOperator A = X + C (A 0 0) := by
  rw [scalarOperator_def, matrixConnection_apply, Fin.sum_univ_one, ← Fin.last_zero,
    eliminationVector_last]
  simp [smul_eq_mul]

/-- The scalar operator of a system of order two: eliminating `y₀ = -(y₁' + d y₁)` from
`y₀' + a y₀ + b y₁ = 0` gives `y₁'' + (a + d) y₁' + (d' + a d - b) y₁ = 0`. For `d = -a` this is
`y₁'' = (b + a² + a') y₁`, without a first-order term. -/
theorem scalarOperator_fin_two (a b d : B) :
    D.scalarOperator !![a, b; 1, d] = X ^ 2 + C (a + d) * X + C (D d + a * d - b) := by
  have h1 : D.eliminationVector !![a, b; 1, d] 1 = 1 := D.eliminationVector_last _
  have h0 : D.eliminationVector !![a, b; 1, d] 0 = -(X + C d) := by
    have h : (!![a, b; 1, d].submatrix Fin.succ Fin.succ : Matrix (Fin 1) (Fin 1) B) 0 0 = d := by
      simp
    rw [eliminationVector_eq_cons, Fin.cons_zero, matrixConnection_apply, Fin.sum_univ_one, h,
      ← Fin.last_zero, eliminationVector_last, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [scalarOperator_def, matrixConnection_apply, Fin.sum_univ_two, h0, h1]
  simp only [smul_eq_mul, mul_neg, mul_add, OperatorRing.X_mul_C, map_add, map_sub, C_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  noncomm_ring

end Degree

/-! ### Change of coefficients -/

section Map

variable {R' B' : Type*} [CommSemiring R'] [CommRing B'] [Algebra R' B'] {D}
  {D' : Derivation R' B' B'} (φ : B →+* B') (hφ : ∀ b, φ (D b) = D' (φ b))

/-- The elimination vector is natural in the coefficient ring. -/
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

/-- **Naturality of the scalar operator** in the coefficient ring. -/
@[simp]
theorem map_scalarOperator {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    OperatorRing.map φ hφ (D.scalarOperator A) = D'.scalarOperator (A.map φ) := by
  rw [scalarOperator_def, scalarOperator_def, map_mul, map_pow, map_neg, map_one,
    map_matrixConnection, map_eliminationVector]

end Map

end Derivation
