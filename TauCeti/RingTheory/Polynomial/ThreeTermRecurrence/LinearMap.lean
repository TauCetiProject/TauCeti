/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence

/-!
# The Jacobi matrix of a tridiagonal linear map

Let `E` be a linear map and `v₀, v₁, v₂, …` vectors with
`E vⱼ = c_{j+1} v_{j+1} + bⱼ vⱼ + a_{j-1} v_{j-1}` (without the last term for `j = 0`). If
`c_n = 0`, then `E` maps the span of `v₀, …, v_{n-1}` into itself, and its matrix there is the
Jacobi matrix `J_n = TauCeti.jacobiMatrix a b c n`: column `j` of `J_n` lists the coordinates of
`E vⱼ`. This is how the eigenvalue problem of a second-order differential operator with a
three-term action on a basis of orthogonal polynomials (or of trigonometric functions) becomes the
eigenvalue problem of a tridiagonal matrix.

## Main results

* `TauCeti.sum_jacobiMatrix_apply_smul`: if `c_n = 0`, then
  `∑ᵢ (J_n)ᵢⱼ vᵢ = c_{j+1} v_{j+1} + bⱼ vⱼ + a_{j-1} v_{j-1}`.
* `TauCeti.map_sum_smul_eq_sum_jacobiMatrix_mulVec_smul`: if `E` acts on the `vⱼ` by this
  three-term rule and `c_n = 0`, then `E (∑ᵢ Aᵢ vᵢ) = ∑ᵢ (J_n A)ᵢ vᵢ`.
-/

public section

open Finset
open scoped Matrix

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M] (a b c : ℕ → R)

/-- **The columns of a Jacobi matrix**: if `c_n = 0`, then for every family `v` of vectors,
`∑ᵢ (J_n)ᵢⱼ vᵢ = c_{j+1} v_{j+1} + bⱼ vⱼ + a_{j-1} v_{j-1}`, without the last term for `j = 0`.
For `j = n - 1` the first term vanishes, since `c_n = 0`. -/
theorem sum_jacobiMatrix_apply_smul {n : ℕ} (v : ℕ → M) (hc : c n = 0) (j : Fin n) :
    ∑ i, jacobiMatrix a b c n i j • v i =
      c (j + 1) • v (j + 1) + b j • v j + if (j : ℕ) = 0 then 0 else a (j - 1) • v (j - 1) := by
  rw [sum_fin_eq_sum_range]
  -- Only the entries in rows `j - 1`, `j` and `j + 1` of column `j` survive.
  trans ∑ i ∈ range n,
    ((if i = (j : ℕ) then b j • v j else 0) + (if i + 1 = (j : ℕ) then a i • v i else 0) +
      (if i = (j : ℕ) + 1 then c ((j : ℕ) + 1) • v ((j : ℕ) + 1) else 0))
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (mem_range.1 hi)]
    obtain rfl | h | h | h : i = (j : ℕ) ∨ (j : ℕ) = i + 1 ∨ i = (j : ℕ) + 1 ∨
        (i + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < i) := by omega
    · rw [Fin.eta, jacobiMatrix_apply_self]
      simp
    · rw [jacobiMatrix_apply_superdiag _ _ _ h, ite_eq_right (by omega), ite_eq_left h.symm,
        ite_eq_right (by omega), zero_add, add_zero]
    · rw [jacobiMatrix_apply_subdiag _ _ _ h, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left h, zero_add, zero_add]
      simp only [h]
    · rw [jacobiMatrix_apply_eq_zero _ _ _ h, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), zero_smul, add_zero, add_zero]
  simp only [sum_add_distrib, sum_ite_eq', mem_range, j.isLt, ite_true]
  obtain ⟨j, hj⟩ := j
  -- The term `c_{j+1} v_{j+1}` is present for `j + 1 < n` and vanishes for `j + 1 = n`.
  have hc' : (if j + 1 < n then c (j + 1) • v (j + 1) else 0) = c (j + 1) • v (j + 1) := by
    split_ifs with h
    · rfl
    · rw [show j = n - 1 by omega, Nat.sub_add_cancel (by omega), hc, zero_smul]
  rcases j with _ | j
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, sum_const_zero,
      ite_true] at hc' ⊢
    rw [hc']
    abel
  · simp only [Nat.add_right_cancel_iff, sum_ite_eq', mem_range, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at hc' ⊢
    rw [ite_eq_left (by omega), hc']
    abel

/-- **The Jacobi matrix of a tridiagonal linear map**: if
`E vⱼ = c_{j+1} v_{j+1} + bⱼ vⱼ + a_{j-1} v_{j-1}` for all `j` (without the last term for `j = 0`)
and `c_n = 0`, then `E (∑ᵢ Aᵢ vᵢ) = ∑ᵢ (J_n A)ᵢ vᵢ` for every `A : Fin n → R`. -/
theorem map_sum_smul_eq_sum_jacobiMatrix_mulVec_smul {E : M →ₗ[R] M} {v : ℕ → M}
    (hE : ∀ j, E (v j) =
      c (j + 1) • v (j + 1) + b j • v j + if j = 0 then 0 else a (j - 1) • v (j - 1))
    {n : ℕ} (hc : c n = 0) (A : Fin n → R) :
    E (∑ i, A i • v i) = ∑ i, (jacobiMatrix a b c n *ᵥ A) i • v i := by
  simp only [map_sum, map_smul, hE, ← sum_jacobiMatrix_apply_smul a b c v hc, Matrix.mulVec,
    dotProduct, sum_smul, smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [mul_comm]

end TauCeti
