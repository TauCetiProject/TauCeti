/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import TauCeti.Data.Fin.Basic

/-!
# The Jacobi matrix of a tridiagonal linear map

Suppose a linear map `E` satisfies
`E vⱼ = c_{j+1} v_{j+1} + bⱼ vⱼ + a_{j-1} v_{j-1}` for `j < n` (omit the last term at zero).
If `c_n • v_n = 0`, the Jacobi matrix `J_n = TauCeti.jacobiMatrix a b c n` satisfies
`E (∑ᵢ Aᵢ vᵢ) = ∑ᵢ (J_n A)ᵢ vᵢ` for every coefficient vector. Thus the span is invariant.
When the first `n` vectors are linearly independent, they form a basis of this span, and
`J_n` represents the restriction of `E` in this basis.

## Main results

* `TauCeti.sum_jacobiMatrix_apply_smul`: if `c_n • v_n = 0`, then
  `∑ᵢ (J_n)ᵢⱼ vᵢ = c_{j+1} v_{j+1} + bⱼ vⱼ + a_{j-1} v_{j-1}`.
* `TauCeti.jacobiMatrix_represents`: if `E` acts on the `vⱼ` by this
  three-term rule and `c_n • v_n = 0`, then `J_n` represents `E` on `v₀, …, v_{n-1}`
  (`Matrix.Represents`), that is, `E (∑ᵢ Aᵢ vᵢ) = ∑ᵢ (J_n A)ᵢ vᵢ`.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R] (a b c : ℕ → R)

section

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- **The columns of a Jacobi matrix**: if `c_n • v_n = 0`, then for every family `v` of vectors,
`∑ᵢ (J_n)ᵢⱼ vᵢ = c_{j+1} v_{j+1} + bⱼ vⱼ + a_{j-1} v_{j-1}`, without the last term for `j = 0`.
For `j = n - 1` the first term vanishes, since `c_n • v_n = 0`. -/
theorem sum_jacobiMatrix_apply_smul {n : ℕ} (v : ℕ → M) (hc : c n • v n = 0) (j : Fin n) :
    ∑ i, jacobiMatrix a b c n i j • v i =
      c (j + 1) • v (j + 1) + b j • v j + if (j : ℕ) = 0 then 0 else a (j - 1) • v (j - 1) := by
  trans ∑ i : Fin n,
    ((if (j : ℕ) = i then b i • v i else 0) + (if (j : ℕ) = i + 1 then a i • v i else 0) +
      (if (i : ℕ) = j + 1 then c i • v i else 0))
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [jacobiMatrix_apply]
    split_ifs <;> first | omega | simp
  simp only [sum_add_distrib, sum_ite_eq_val, sum_ite_val_add _ _ 1, sum_ite_val_eq,
    dite_eq_left j.isLt]
  have hlast : (if _ : (j : ℕ) + 1 < n then c (j + 1) • v (j + 1) else 0) =
      c (j + 1) • v (j + 1) := by
    split
    · rfl
    · rw [show (j : ℕ) + 1 = n by omega, hc]
  rw [hlast]
  split_ifs <;> first | omega | abel

end

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- **The Jacobi matrix of a tridiagonal linear map**: if
`E vⱼ = c_{j+1} v_{j+1} + bⱼ vⱼ + a_{j-1} v_{j-1}` for `j < n` (without the last term for `j = 0`)
and `c_n • v_n = 0`, then `J_n` represents `E` on `v₀, …, v_{n-1}`, that is,
`E (∑ᵢ Aᵢ vᵢ) = ∑ᵢ (J_n A)ᵢ vᵢ` for every `A : Fin n → R`. -/
theorem jacobiMatrix_represents {E : M →ₗ[R] M} {v : ℕ → M}
    {n : ℕ} (hE : ∀ j < n, E (v j) =
      c (j + 1) • v (j + 1) + b j • v j + if j = 0 then 0 else a (j - 1) • v (j - 1))
    (hc : c n • v n = 0) :
    (jacobiMatrix a b c n).Represents (fun i : Fin n ↦ v i) E := by
  refine Matrix.represents_iff'.2 fun j ↦ ?_
  rw [sum_jacobiMatrix_apply_smul a b c v hc j, hE j j.isLt]

end TauCeti
