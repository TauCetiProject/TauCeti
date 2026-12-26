/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Coeff.TaylorList
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial

/-!
# Taylor coefficients of factorial sums, computably

For polynomials `b_m` given by coefficient lists, this file computes the Taylor expansion at `z` of
the factorial sum `∑_{m < N} b_m P_m`, `P_m = (1 - q) ⋯ (1 - q ^ m)`, below a fixed degree `k`.
Expanding the sum is not practical, as `P_m` has degree `m (m + 1) / 2`. Instead the sum is read as
the nested product

`b_0 + (1 - q) (b_1 + (1 - q ^ 2) (b_2 + ⋯ + (1 - q ^ (N - 1)) b_{N - 1}))`,

and every step is carried out at `q = X + z` on lists of length `k`: multiplication by
`1 - q ^ (m + 1)` is `m + 1` truncated multiplications by `X + z` and a subtraction. The recursion
`TauCeti.factorialTaylorList` reduces in the kernel when the ring operations do, for instance over
`ℤ` or over a quadratic algebra over `ℤ`. Taylor coefficients of factorial series at a root of
`Φ_n` are those of such sums, so they are computed by it as well
(`TauCeti.CycloCompletion.trunc_taylorAt_factorialSeries_eq_map_ofCoeffList`).

## Main definitions

* `TauCeti.factorialTaylorList z k N b`: the first `k` Taylor coefficients at `z` of
  `∑_{m < N} b_m P_m`, where `b_m` is given by its constant-first list of coefficients.

## Main results

* `TauCeti.factorialTaylorList_eq_map_coeff`: `factorialTaylorList` computes these coefficients.
-/

public section

open Finset Polynomial
open TauCeti.Polynomial

namespace TauCeti

variable {A : Type*} [CommRing A]

/-- The first `k` Taylor coefficients at `z`, constant one first, of the factorial sum
`∑_{m < N} b_m P_m`, where `b_m` is given by its constant-first list of coefficients. It is
`@[expose]`d, since a consumer computing with it in another module reduces it in the kernel. -/
@[expose] def factorialTaylorList (z : A) (k N : ℕ) (b : ℕ → List A) : List A :=
  (List.range N).foldr
    (fun m l ↦ List.zipWith (· + ·) (taylorList z k (b m))
      (List.zipWith (· - ·) l ((mulXAddCList z)^[m + 1] l)))
    (List.replicate k 0)

/-- The nested form of a factorial sum: `P_j` times the nested product starting at `j` is the part
`∑_{j ≤ m < j + n} b_m P_m` of the sum. -/
private theorem factorialPoly_mul_foldr_range' (b : ℕ → A[X]) (n j : ℕ) :
    factorialPoly A j *
        (List.range' j n).foldr (fun m g ↦ b m + (1 - X ^ (m + 1)) * g) 0 =
      ∑ m ∈ range n, b (j + m) * factorialPoly A (j + m) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.foldr_cons, mul_add, ← mul_assoc, ← factorialPoly_succ, ih,
      sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1, mul_comm (factorialPoly A j)]
    ring

/-- **`factorialTaylorList` computes Taylor coefficients.** It lists the first `k` coefficients of
the Taylor expansion at `z` of `∑_{m < N} b_m P_m`. -/
theorem factorialTaylorList_eq_map_coeff (z : A) (k N : ℕ) (b : ℕ → List A) :
    factorialTaylorList z k N b = (List.range k).map
      (taylor z (∑ m ∈ range N, ofCoeffList (b m) * factorialPoly A m)).coeff := by
  have h := factorialPoly_mul_foldr_range' (fun m ↦ ofCoeffList (b m)) N 0
  simp only [factorialPoly_zero, one_mul, zero_add, ← List.range_eq_range'] at h
  rw [← h, factorialTaylorList]
  -- Both sides are folds over the same list, of coefficient lists and of polynomials.
  induction List.range N with
  | nil => exact List.ext_getElem (by simp) (by simp)
  | cons m L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, taylorList_eq_map_coeff,
      iterate_mulXAddCList_map_coeff]
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp [taylor_mul, sub_mul]

/-- `factorialTaylorList z k N b` has length `k`. -/
@[simp]
theorem length_factorialTaylorList (z : A) (k N : ℕ) (b : ℕ → List A) :
    (factorialTaylorList z k N b).length = k := by
  simp [factorialTaylorList_eq_map_coeff]

end TauCeti
