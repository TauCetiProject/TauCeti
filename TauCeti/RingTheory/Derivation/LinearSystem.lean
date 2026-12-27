/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.LinearIndependent.FiniteSpan
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.RingTheory.Derivation.Matrix.Connection

/-!
# Linear differential systems and the scalar equations of their linear forms

Let `A` be a commutative ring with a derivation `δ`, for instance the polynomials in one variable
over a field. A square matrix `M` over `A` and an element `q` of `A` define the linear differential
system `q Y' = M Y`. Its solutions are taken in any differential ring `B` that receives a
homomorphism `φ : A → B` compatible with the derivations, and `Y` is a matrix, whose columns are the
individual solutions. The element `q` is a common denominator: over the fraction field of `A` the
system is `Y' = q⁻¹ M Y`.

Solutions of systems can be added and multiplied: the direct sum and the Kronecker product of two
solution matrices solve the direct sum and the tensor product of the two systems. A scalar equation
`∑ pⱼ y⁽ʲ⁾ = 0` is the system satisfied by the vector `(y, y', …, y⁽ⁿ⁻¹⁾)`. In the other
direction, if `A` is a domain and `q ≠ 0`, then every linear form in the solutions of a system
satisfies a scalar equation over `A` with nonzero leading coefficient. If the system has an
invertible matrix of solutions in a differential field containing `A`, then this scalar equation has
as many independent solutions there as its order (`Derivation.exists_equation_linearForm`). The
equation is the same for all the rings `B`. So a property such as "there are as many independent
solutions as the order among the meromorphic germs at a given point" passes from two equations to an
equation satisfied by the sum, or by the product, of two of their solutions.

For `A = R[X]`, `B = R⟦X⟧` and a single column this is the predicate `TauCeti.SolvesSystem`
(`TauCeti.solvesSystem_iff_isSystemSolution`).

When `q` is invertible, a solution is a vector killed by the connection operator
`Derivation.matrixConnection` of `-q⁻¹ M`. For a unit upper Hessenberg matrix the last coordinate
satisfies the monic equation given by `Derivation.scalarOperator`. The denominators here are needed
for arbitrary matrices and linear forms, and for rings `B`, such as rings of power series, in which
`φ q` is not invertible.

## Main definitions

* `Derivation.IsSystemSolution D φ q M Y`: the matrix `Y` over `B` solves `q Y' = M Y`.
* `Derivation.equationCompanion p`: the matrix of the system attached to a scalar equation, which is
  its companion matrix multiplied by the leading coefficient.

## Main results

* `Derivation.IsSystemSolution.add`, `Derivation.IsSystemSolution.mul_map_algebraMap`: solutions of
  one system over `B` are closed under linear combinations with coefficients in the ring `S` over
  which `D` is linear.
* `Derivation.IsSystemSolution.fromRows`, `Derivation.IsSystemSolution.fromBlocks`,
  `Derivation.IsSystemSolution.kronecker`: direct sums and tensor products of systems.
* `Derivation.isSystemSolution_equationCompanion`: the successive derivatives of solutions of a
  scalar equation solve its system.
* `Derivation.isSystemSolution_equationCompanion_iff`: every solution of that system is of this
  form, if the leading coefficient is not a zero divisor.
* `Derivation.exists_equation_linearForm`: the scalar equation of a linear form.

## References

* M. van der Put, M. F. Singer, *Galois Theory of Linear Differential Equations*, Grundlehren der
  mathematischen Wissenschaften 328, Springer, 2003, §1.2 and §2.1.
-/

public section

open Matrix
open scoped Kronecker

namespace Derivation

/-! ### Solutions of a linear system -/

section System

variable {A B S ι κ τ σ : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring S] [Algebra S B]
  [Fintype ι] [Fintype κ] {D : Derivation S B B} {φ : A →+* B} {q : A}

/-- The columns of the matrix `Y` over `B` are solutions of the linear differential system
`q Y' = M Y`, whose coefficients `q` and `M` over `A` act on `B` through `φ`. -/
def IsSystemSolution (D : Derivation S B B) (φ : A →+* B) (q : A) (M : Matrix ι ι A)
    (Y : Matrix ι τ B) : Prop :=
  φ q • Y.map D = M.map φ * Y

/-- Being a solution of a linear system, as an equation of matrices. -/
theorem isSystemSolution_def {M : Matrix ι ι A} {Y : Matrix ι τ B} :
    IsSystemSolution D φ q M Y ↔ φ q • Y.map D = M.map φ * Y :=
  Iff.rfl

/-- Being a solution of a linear system, entry by entry. -/
theorem isSystemSolution_iff {M : Matrix ι ι A} {Y : Matrix ι τ B} :
    IsSystemSolution D φ q M Y ↔ ∀ i t, φ q * D (Y i t) = ∑ j, φ (M i j) * Y j t := by
  simp [isSystemSolution_def, ← Matrix.ext_iff, Matrix.mul_apply]

/-- Multiplying both sides of a system by an element of `A` preserves its solutions. -/
theorem IsSystemSolution.mul_left {M : Matrix ι ι A} {Y : Matrix ι τ B}
    (hY : IsSystemSolution D φ q M Y) (r : A) : IsSystemSolution D φ (r * q) (r • M) Y := by
  rw [isSystemSolution_iff] at hY ⊢
  intro i t
  simp [mul_assoc, hY, Finset.mul_sum]

/-- Multiplying both sides of a system by an element of `A` preserves its solutions, with the new
factor of the denominator on the right. -/
theorem IsSystemSolution.mul_right {M : Matrix ι ι A} {Y : Matrix ι τ B}
    (hY : IsSystemSolution D φ q M Y) (r : A) : IsSystemSolution D φ (q * r) (r • M) Y := by
  rw [mul_comm q r]
  exact hY.mul_left r

/-- The zero matrix is a solution of every system. -/
@[simp]
theorem isSystemSolution_zero {M : Matrix ι ι A} :
    IsSystemSolution D φ q M (0 : Matrix ι τ B) := by
  simp [isSystemSolution_iff]

/-- The sum of two matrices of solutions of a system is a matrix of solutions. -/
theorem IsSystemSolution.add {M : Matrix ι ι A} {Y Z : Matrix ι τ B}
    (hY : IsSystemSolution D φ q M Y) (hZ : IsSystemSolution D φ q M Z) :
    IsSystemSolution D φ q M (Y + Z) := by
  rw [isSystemSolution_def] at hY hZ ⊢
  rw [Matrix.map_add _ (map_add D), smul_add, hY, hZ, Matrix.mul_add]

/-- Linear combinations of the columns of a matrix of solutions are solutions, if the coefficients
lie in the ring `S` over which `D` is linear. -/
theorem IsSystemSolution.mul_map_algebraMap [Fintype τ] {M : Matrix ι ι A} {Y : Matrix ι τ B}
    (hY : IsSystemSolution D φ q M Y) (C : Matrix τ σ S) :
    IsSystemSolution D φ q M (Y * C.map (algebraMap S B)) := by
  rw [isSystemSolution_def] at hY ⊢
  rw [← Matrix.mul_assoc, ← hY, Matrix.smul_mul]
  congr 1
  ext i t
  simp [Matrix.mul_apply, mul_comm (Y _ _), mul_comm (D _), ← Algebra.smul_def]

/-- Selecting, repeating or reindexing columns of a matrix of solutions gives a matrix of
solutions. -/
theorem IsSystemSolution.submatrix_right {M : Matrix ι ι A} {Y : Matrix ι τ B}
    (hY : IsSystemSolution D φ q M Y) (e : σ → τ) :
    IsSystemSolution D φ q M (Y.submatrix id e) :=
  isSystemSolution_iff.2 fun i s ↦ isSystemSolution_iff.1 hY i (e s)

variable {M : Matrix ι ι A} {N : Matrix κ κ A}

/-- Solutions of two systems, stacked, solve the direct sum of the systems. -/
theorem IsSystemSolution.fromRows {Y : Matrix ι τ B} {Z : Matrix κ τ B}
    (hY : IsSystemSolution D φ q M Y) (hZ : IsSystemSolution D φ q N Z) :
    IsSystemSolution D φ q (Matrix.fromBlocks M 0 0 N) (Matrix.fromRows Y Z) := by
  rw [isSystemSolution_iff] at hY hZ ⊢
  rintro (i | i) t <;> simp [hY, hZ]

/-- The direct sum of solutions of two systems solves the direct sum of the systems. -/
theorem IsSystemSolution.fromBlocks {Y : Matrix ι τ B} {Z : Matrix κ σ B}
    (hY : IsSystemSolution D φ q M Y) (hZ : IsSystemSolution D φ q N Z) :
    IsSystemSolution D φ q (Matrix.fromBlocks M 0 0 N) (Matrix.fromBlocks Y 0 0 Z) := by
  rw [isSystemSolution_iff] at hY hZ ⊢
  rintro (i | i) (t | t) <;> simp [hY, hZ]

/-- The Kronecker product of solutions of two systems solves the tensor product of the systems. -/
theorem IsSystemSolution.kronecker [DecidableEq ι] [DecidableEq κ] {Y : Matrix ι τ B}
    {Z : Matrix κ σ B} (hY : IsSystemSolution D φ q M Y) (hZ : IsSystemSolution D φ q N Z) :
    IsSystemSolution D φ q (M ⊗ₖ (1 : Matrix κ κ A) + (1 : Matrix ι ι A) ⊗ₖ N) (Y ⊗ₖ Z) := by
  rw [isSystemSolution_def] at hY hZ ⊢
  rw [Matrix.map_add _ (map_add φ), Matrix.map_kronecker _ _ φ, Matrix.map_kronecker _ _ φ,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hY, ← hZ,
    Matrix.one_mul, Matrix.one_mul]
  ext ⟨i, j⟩ ⟨t, s⟩
  simp only [Matrix.smul_apply, map_apply, kroneckerMap_apply, leibniz, smul_eq_mul,
    Matrix.add_apply]
  ring

end System

/-! ### The system of a scalar equation -/

section Equation

variable {A B S τ : Type*} [CommRing A] [CommRing B] [CommSemiring S] [Algebra S B] {n : ℕ}

/-- The matrix `M` of the system `pₙ Y' = M Y` satisfied by the vectors `(y, y', …, y⁽ⁿ⁻¹⁾)` for
the solutions `y` of the scalar equation `∑ j ≤ n, pⱼ y⁽ʲ⁾ = 0`. It is `pₙ` times the companion
matrix of the monic equation: `pₙ` on the superdiagonal and last row `-p₀, …, -pₙ₋₁`. -/
def equationCompanion (p : Fin (n + 1) → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ if i.val + 1 = n then -p j.castSucc
    else if j.val = i.val + 1 then p (Fin.last n) else 0

/-- The entries of the matrix of a scalar equation. -/
theorem equationCompanion_apply (p : Fin (n + 1) → A) (i j : Fin n) :
    equationCompanion p i j = if i.val + 1 = n then -p j.castSucc
      else if j.val = i.val + 1 then p (Fin.last n) else 0 :=
  (rfl)

/-- The rows of the system of a scalar equation: all but the last pick out the next coordinate. -/
private theorem sum_map_equationCompanion_mul (φ : A →+* B) (p : Fin (n + 1) → A) (i : Fin n)
    (y : Fin n → B) : ∑ j, φ (equationCompanion p i j) * y j =
      if h : i.val + 1 < n then φ (p (Fin.last n)) * y ⟨i.val + 1, h⟩
      else -∑ j : Fin n, φ (p j.castSucc) * y j := by
  by_cases h : i.val + 1 < n
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp [equationCompanion_apply, h.ne]
    · intro j _ hj
      simp [equationCompanion_apply, h.ne, show j.val ≠ i.val + 1 from fun h ↦ hj (Fin.ext h)]
    · simp
  · simp [equationCompanion_apply, show i.val + 1 = n by omega]

variable {D : Derivation S B B} {φ : A →+* B} {p : Fin (n + 1) → A}

/-- The successive derivatives of solutions of a scalar equation solve its system. -/
theorem isSystemSolution_equationCompanion {y : τ → B}
    (hy : ∀ t, ∑ j, φ (p j) * D^[j] (y t) = 0) :
    IsSystemSolution D φ (p (Fin.last n)) (equationCompanion p)
      (Matrix.of fun (i : Fin n) t ↦ D^[i] (y t)) := by
  refine isSystemSolution_iff.2 fun i t ↦ ?_
  simp only [Matrix.of_apply, sum_map_equationCompanion_mul, ← Function.iterate_succ_apply']
  split_ifs with hi
  · simp only [Nat.succ_eq_add_one]
  · have h := hy t
    rw [Fin.sum_univ_castSucc] at h
    rw [show i.val.succ = n by omega]
    exact eq_neg_of_add_eq_zero_right h

/-- If the leading coefficient is not a zero divisor, then the solutions of the system of a scalar
equation of positive order are exactly the vectors `(y, y', …, y⁽ⁿ⁻¹⁾)` for the solutions `y` of the
equation. -/
theorem isSystemSolution_equationCompanion_iff [NeZero n] {Y : Matrix (Fin n) τ B}
    (hp : φ (p (Fin.last n)) ∈ nonZeroDivisors B) :
    IsSystemSolution D φ (p (Fin.last n)) (equationCompanion p) Y ↔
      (∀ i t, Y i t = D^[i] (Y 0 t)) ∧ ∀ t, ∑ j, φ (p j) * D^[j] (Y 0 t) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hY, h⟩ ↦ ?_⟩
  · simp only [isSystemSolution_iff, sum_map_equationCompanion_mul] at h
    have hY (i : ℕ) (hi : i < n) (t : τ) : Y ⟨i, hi⟩ t = D^[i] (Y 0 t) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hrow := h ⟨i, by omega⟩ t
        rw [dite_eq_left hi] at hrow
        rw [Function.iterate_succ_apply', ← ih (by omega)]
        exact ((mul_cancel_left_mem_nonZeroDivisors hp).1 hrow).symm
    refine ⟨fun i t ↦ hY i i.is_lt t, fun t ↦ ?_⟩
    have hn := NeZero.pos n
    have hlast := h ⟨n - 1, by omega⟩ t
    rw [dite_eq_right (by simp only; omega), hY, ← Function.iterate_succ_apply' (f := D),
      show (n - 1).succ = n by omega] at hlast
    rw [Fin.sum_univ_castSucc, Fin.val_last, hlast, ← sub_eq_add_neg, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.val_castSucc, ← hY j j.is_lt t]
  · convert isSystemSolution_equationCompanion h using 1
    exact Matrix.ext hY

end Equation

/-! ### The scalar equation of a linear form -/

section Elimination

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {δ : Derivation R A A}
  {ι : Type*} [Fintype ι] {B S : Type*} [CommRing B] [CommSemiring S] [Algebra S B]
  {D : Derivation S B B} {φ : A →+* B}

variable [DecidableEq ι]

/-- If `b f = c · y` for a solution `y` of `q y' = M y`, then `b (q b D)ᵏ f` is the linear form in
`y` whose coefficients are the `k`-th iterate at `c` of the connection operator of `q b δ` for the
transpose of the matrix `b M - q δ(b)` of the system of `b⁻¹ y`. -/
private theorem mul_iterate_eq (hD : ∀ a, D (φ a) = φ (δ a)) {q b : A} {M : Matrix ι ι A}
    {c : ι → A} {y : ι → B} (hy : ∀ i, φ q * D (y i) = ∑ j, φ (M i j) * y j) {f : B}
    (hf : φ b * f = ∑ i, φ (c i) * y i) (k : ℕ) :
    φ b * (φ (q * b) • D)^[k] f =
      ∑ i, φ ((((q * b) • δ).matrixConnection (b • M - (q * δ b) • 1)ᵀ)^[k] c i) * y i := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', matrixConnection_eq]
    set r := (((q * b) • δ).matrixConnection (b • M - (q * δ b) • 1)ᵀ)^[k] c
    generalize (φ (q * b) • D)^[k] f = x at ih ⊢
    have hd := congrArg (fun z ↦ φ q * D z) ih
    simp only [leibniz, map_sum, hD, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum] at hd
    have h1 : ∑ i, φ q * (φ (r i) * D (y i)) = ∑ i, (∑ j, φ (r j) * φ (M j i)) * y i := by
      simp only [mul_left_comm (φ q), hy, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    have h2 (i : ι) : ∑ j, r j * (b • M - (q * δ b) • (1 : Matrix ι ι A)) j i =
        b * ∑ j, r j * M j i - q * δ b * r i := by
      simp [mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, Finset.mul_sum, mul_left_comm,
        mul_comm (r i), mul_assoc]
    simp only [Pi.add_apply, Function.comp_apply, mulVec_transpose, vecMul, dotProduct, h2,
      smul_apply, smul_eq_mul, map_add, _root_.map_sub, map_mul, map_sum, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h3 : ∑ i, φ b * (∑ j, φ (r j) * φ (M j i)) * y i =
        φ b * ∑ i, (∑ j, φ (r j) * φ (M j i)) * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    have h4 : ∑ i, φ q * φ (δ b) * φ (r i) * y i = φ q * φ (δ b) * (φ b * x) := by
      rw [ih, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    have h5 : ∑ i, φ q * φ b * φ (δ (r i)) * y i = φ b * ∑ i, φ q * (y i * φ (δ (r i))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h3, h4, h5, ← h1]
    linear_combination φ b * hd

/-- If the first `m` row vectors of a linear form are linearly independent, then among the values
of the form at the columns of an invertible matrix of solutions, `m` are linearly independent over
any field `K` over which the derivation is linear. -/
private theorem exists_linearIndependent_values {E K : Type*} [Field E] [Field K] [Algebra K E]
    (θ : Derivation K E E) {φ : A →+* E} (hφ : Function.Injective φ) {m : ℕ} {r : Fin m → ι → A}
    (hr : LinearIndependent A r) {Y : Matrix ι ι E} (hY : IsUnit Y.det) {u : ι → E}
    (hu : ∀ (i : Fin m) t, θ^[i] (u t) = ∑ j, φ (r i j) * Y j t) :
    ∃ a : Fin m → ι, LinearIndependent K (u ∘ a) := by
  let := φ.toAlgebra
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).2 hφ
  -- The matrix of the values of the forms has independent rows, so its columns span.
  have hspan : Submodule.span E (Set.range fun t ↦ fun i : Fin m ↦ θ^[i] (u t)) = ⊤ := by
    have hrow : LinearIndependent E (Matrix.of fun i j ↦ φ (r i j)).row :=
      linearIndependent_algebraMap_comp_iff.2 hr
    have hrank : ((Matrix.of fun i j ↦ φ (r i j)) * Y).rank = m := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hY, hrow.rank_matrix, Fintype.card_fin]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hcol : (fun t ↦ fun i : Fin m ↦ θ^[i] (u t)) =
        ((Matrix.of fun i j ↦ φ (r i j)) * Y).col := by
      ext t i
      simp [Matrix.mul_apply, hu]
    rw [Module.finrank_fin_fun, hcol, Matrix.finrank_span_range_col, hrank]
  obtain ⟨κ, a, ha, hKspan, hli⟩ := exists_linearIndependent' K u
  have := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  -- The independent values already span, because taking derivatives is linear over `K`.
  let jet : E →ₗ[K] Fin m → E := LinearMap.pi fun i ↦ (θ : E →ₗ[K] E) ^ (i : ℕ)
  have hjet (x : E) : jet x = fun i : Fin m ↦ θ^[i] x := by
    ext i
    simp [jet, _root_.pow_apply_eq_iterate]
  have hspan' : Submodule.span E (Set.range fun k ↦ jet (u (a k))) = ⊤ := by
    rw [← top_le_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    have ht : u t ∈ Submodule.span K (Set.range (u ∘ a)) := by
      rw [hKspan]
      exact Submodule.subset_span ⟨t, rfl⟩
    have := Submodule.mem_map_of_mem (f := jet) ht
    rw [Submodule.map_span, ← Set.range_comp, hjet] at this
    exact Submodule.span_le_restrictScalars K E _ this
  have hcard : m ≤ Fintype.card κ := by
    have := finrank_range_le_card (R := E) fun k ↦ jet (u (a k))
    rwa [Set.finrank, hspan', finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (by simpa using hcard)
  exact ⟨a ∘ e, hli.comp e e.injective⟩

/-- A relation between the iterates of `c` under the connection operator gives an equation for
the linear form. -/
private theorem sum_coeff_mul_eq_zero (hD : ∀ a, D (φ a) = φ (δ a)) {q b : A}
    {M : Matrix ι ι A} {c : ι → A} (hφb : φ b ∈ nonZeroDivisors B) {y : ι → B}
    (hy : ∀ i, φ q * D (y i) = ∑ j, φ (M i j) * y j) {f : B}
    (hf : φ b * f = ∑ i, φ (c i) * y i) {m : ℕ} {a : Fin (m + 1) → A}
    (ha : ∑ i, a i • (((q * b) • δ).matrixConnection (b • M - (q * δ b) • 1)ᵀ)^[i] c = 0) :
    ∑ j, φ (smulIterSumCoeff δ (q * b) a j) * D^[j] f = 0 := by
  refine (mul_left_mem_nonZeroDivisors_eq_zero_iff hφb).1 ?_
  simp only [map_smulIterSumCoeff φ δ D fun y ↦ (hD y).symm]
  rw [sum_smulIterSumCoeff_mul, Finset.mul_sum]
  simp only [Function.comp_apply, mul_left_comm (φ b), mul_iterate_eq hD hy hf, Finset.mul_sum,
    ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := congrFun ha i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  rw [hi, map_zero, zero_mul]

end Elimination

section Main

universe uB uS uE uK

variable {R A : Type*} [CommSemiring R] [CommRing A] [IsDomain A] [Algebra R A]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The scalar equation of a linear form in the solutions of a system.** Let `q y' = M y` be a
linear differential system over a domain `A` with derivation `δ`, where `q ≠ 0`, and let `c` be a
row vector over `A` and `b` an element of `A`. There is a scalar equation `∑ j ≤ m, pⱼ f⁽ʲ⁾ = 0`
over `A`, with `pₘ ≠ 0`, such that

* in every differential ring over `A` in which `b` is not a zero divisor, it is satisfied by each
  `f` with `b f = c · y` for a solution `y` of the system;
* in every differential field containing `A` in which the system has an invertible matrix of
  solutions, it has `m` solutions that are linearly independent over any given field `K` over which
  the derivation is linear. -/
theorem exists_equation_linearForm (δ : Derivation R A A) {q : A} (hq : q ≠ 0)
    (b : A) (M : Matrix ι ι A) (c : ι → A) :
    ∃ (m : ℕ) (p : Fin (m + 1) → A), p (Fin.last m) ≠ 0 ∧
      (∀ (B : Type uB) (S : Type uS) [CommRing B] [CommSemiring S] [Algebra S B]
        (D : Derivation S B B) (φ : A →+* B), (∀ a, D (φ a) = φ (δ a)) →
        φ b ∈ nonZeroDivisors B → ∀ {y : Matrix ι Unit B}, IsSystemSolution D φ q M y →
        ∀ {f : B}, φ b * f = ∑ i, φ (c i) * y i () → ∑ j, φ (p j) * D^[j] f = 0) ∧
      ∀ (E : Type uE) (K : Type uK) [Field E] [Field K] [Algebra K E] (D : Derivation K E E)
        (φ : A →+* E), Function.Injective φ → (∀ a, D (φ a) = φ (δ a)) →
        ∀ {Y : Matrix ι ι E}, IsSystemSolution D φ q M Y → IsUnit Y.det →
        ∃ u : Fin m → E, LinearIndependent K u ∧ ∀ i, ∑ j, φ (p j) * D^[j] (u i) = 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · -- Zero is a zero divisor in every nontrivial ring, so the equation `f = 0` will do.
    refine ⟨0, 1, by simp, fun B S _ _ _ _ φ _ h0 _ _ _ _ ↦ ?_,
      fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0⟩⟩
    have := (subsingleton_or_nontrivial B).resolve_right fun _ ↦
      zero_notMem_nonZeroDivisors (map_zero φ ▸ h0)
    exact Subsingleton.elim _ _
  obtain ⟨m, a, ha, hrel, hli⟩ :=
    TauCeti.exists_sum_smul_eq_zero_and_linearIndependent (R := A)
      (v := fun k ↦ (((q * b) • δ).matrixConnection (b • M - (q * δ b) • 1)ᵀ)^[k] c)
      (Module.Finite.not_linearIndependent_of_infinite _)
  refine ⟨m, smulIterSumCoeff δ (q * b) a, ?_, fun B S _ _ _ D φ hD hφb y hy f hf ↦ ?_,
    fun E K _ _ _ D φ hφ hD Y hY hdet ↦ ?_⟩
  · rw [smulIterSumCoeff_last]
    exact mul_ne_zero ha (pow_ne_zero _ (mul_ne_zero hq hb))
  · exact sum_coeff_mul_eq_zero hD hφb (fun i ↦ isSystemSolution_iff.1 hy i ()) hf hrel
  · have hφb : φ b ≠ 0 := (map_ne_zero_iff φ hφ).2 hb
    have hu (t : ι) : φ b * ((φ b)⁻¹ * ∑ i, φ (c i) * Y i t) = ∑ i, φ (c i) * Y i t :=
      mul_inv_cancel_left₀ hφb _
    have hsol (t i : ι) := isSystemSolution_iff.1 hY i t
    obtain ⟨e, he⟩ := exists_linearIndependent_values (φ (q * b) • D) hφ hli
      (Y := (φ b)⁻¹ • Y) (by simpa [Matrix.det_smul, hφb] using hdet) fun i t ↦ by
        rw [← mul_right_inj' hφb, mul_iterate_eq hD (hsol t) (hu t), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm (φ b), mul_inv_cancel_left₀ hφb]
    exact ⟨_, he, fun i ↦ sum_coeff_mul_eq_zero hD (mem_nonZeroDivisors_of_ne_zero hφb)
      (hsol (e i)) (hu (e i)) hrel⟩

end Main

end Derivation
