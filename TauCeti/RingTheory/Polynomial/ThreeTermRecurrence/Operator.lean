/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Tridiagonal operators on polynomials

A map `E` on `R[X]` that acts on coefficients by the three-term rule
`(E p)ᵢ = cᵢ pᵢ₋₁ + bᵢ pᵢ + aᵢ pᵢ₊₁` is represented, on the polynomials of degree at most `m`, by
the Jacobi matrix `J_{m+1} = TauCeti.jacobiMatrix a b c (m + 1)` as soon as `c_{m+1} = 0`. This
reduces the polynomial eigenvalue problems of second-order differential operators with a
tridiagonal action on monomials (as for Heun's and Lamé's equations) to the eigenvalues of a
Jacobi matrix.

## Main results

* `TauCeti.eval_charpoly_jacobiMatrix_eq_zero_iff_exists_polynomial`: if a map on polynomials
  acts on coefficients by the three-term rule of `J_{m+1}` and `c_{m+1} = 0`, the roots of the
  characteristic polynomial of `J_{m+1}` are exactly the `e` for which `E p = C e * p` has a
  nonzero solution with `natDegree ≤ m`.
-/

public section

open Polynomial
open scoped Matrix

namespace TauCeti

/-- **A tridiagonal operator on polynomials and its Jacobi matrix**: let `E` be a map on `R[X]`
that acts on coefficients by the three-term rule
`(E p)ᵢ = cᵢ pᵢ₋₁ + bᵢ pᵢ + aᵢ pᵢ₊₁` (with `p₋₁ = 0`). If `c_{m+1} = 0`, the roots of the
characteristic polynomial of `J_{m+1}` are exactly the `e` for which `E p = C e * p` has a nonzero
solution `p` with `natDegree ≤ m`. -/
theorem eval_charpoly_jacobiMatrix_eq_zero_iff_exists_polynomial {R : Type*} [CommRing R]
    [IsDomain R] {a b c : ℕ → R} {E : R[X] → R[X]}
    (hE₀ : ∀ p, (E p).coeff 0 = b 0 * p.coeff 0 + a 0 * p.coeff 1)
    (hE : ∀ p i, (E p).coeff (i + 1) =
      c (i + 1) * p.coeff i + b (i + 1) * p.coeff (i + 1) + a (i + 1) * p.coeff (i + 2))
    {m : ℕ} (hc : c (m + 1) = 0) (e : R) :
    (jacobiMatrix a b c (m + 1)).charpoly.eval e = 0 ↔
      ∃ p : R[X], p ≠ 0 ∧ p.natDegree ≤ m ∧ E p = C e * p := by
  -- `J_{m+1}` is the matrix of `E` on the coefficients of a polynomial of degree at most `m`.
  have hmulVec {p : R[X]} (hp : p.natDegree ≤ m) (i : Fin (m + 1)) :
      (jacobiMatrix a b c (m + 1) *ᵥ fun j ↦ p.coeff j) i = (E p).coeff i := by
    have hp' : p.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    obtain ⟨_ | j, hj⟩ := i
    · rw [jacobiMatrix_mulVec_apply_zero _ _ _ hp', hE₀]
    · rw [jacobiMatrix_mulVec_apply_succ _ _ _ hp', hE]
  -- Since `c_{m+1} = 0`, `E` preserves the polynomials of degree at most `m`.
  have hdegE {p : R[X]} (hp : p.natDegree ≤ m) : (E p).natDegree ≤ m := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi₁ : p.natDegree < i + 1 := by omega
    have hi₂ : p.natDegree < i + 2 := by omega
    rw [hE, coeff_eq_zero_of_natDegree_lt hi₁, coeff_eq_zero_of_natDegree_lt hi₂]
    obtain rfl | hi : i = m ∨ m < i := by omega
    · rw [hc]
      ring
    · have hi₀ : p.natDegree < i := by omega
      rw [coeff_eq_zero_of_natDegree_lt hi₀]
      ring
  rw [← IsRoot.def, Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul]
  -- The polynomials of degree at most `m` are their coefficient vectors, by `degreeLTEquiv`.
  have hmem {p : R[X]} (hp : p.natDegree ≤ m) : p ∈ degreeLT R (m + 1) :=
    mem_degreeLT_succ_iff_natDegree_le.2 hp
  -- Mathlib states no `apply` lemma for `degreeLTEquiv`: its coordinates are the coefficients by
  -- definition, so this is `rfl`, and the rest of the proof only uses it through this statement.
  have happly (q : degreeLT R (m + 1)) (j : Fin (m + 1)) :
      degreeLTEquiv R (m + 1) q j = (q : R[X]).coeff j := rfl
  constructor
  · rintro ⟨v, hv, hJv⟩
    set p : R[X] := ↑((degreeLTEquiv R (m + 1)).symm v)
    have hdeg : p.natDegree ≤ m :=
      mem_degreeLT_succ_iff_natDegree_le.1 ((degreeLTEquiv R (m + 1)).symm v).property
    have hcoeff : (fun j : Fin (m + 1) ↦ p.coeff j) = v := funext fun j ↦ by
      rw [← happly, LinearEquiv.apply_symm_apply]
    refine ⟨p, fun h0 ↦ hv (by rw [← hcoeff, h0]; exact funext fun _ ↦ coeff_zero _), hdeg, ?_⟩
    ext k
    rcases le_or_gt k m with hk | hk
    · have := congrFun hJv ⟨k, by omega⟩
      rw [← hcoeff, hmulVec hdeg] at this
      rw [coeff_C_mul, this, Pi.smul_apply, smul_eq_mul]
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk),
        coeff_eq_zero_of_natDegree_lt ((hdegE hdeg).trans_lt hk), mul_zero]
  · rintro ⟨p, hp0, hdeg, hEp⟩
    refine ⟨fun j ↦ p.coeff j, fun h0 ↦ hp0 ((degreeLTEquiv_eq_zero_iff_eq_zero (hmem hdeg)).1
      (funext fun j ↦ by rw [happly]; exact congrFun h0 j)), funext fun i ↦ ?_⟩
    rw [hmulVec hdeg, hEp, coeff_C_mul, Pi.smul_apply, smul_eq_mul]

end TauCeti
