/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Cochain
import Mathlib.Algebra.BigOperators.Fin

/-!
# The alternating sum of the Hochschild faces of positive index

Let `M` be a type with a multiplication. The zeroth Hochschild face (`TauCeti.hochschildFace`) of a
tuple `(y, u, …)` of elements of `M` multiplies `y` and `u`. The other faces treat `y` as a
coefficient: they do not change the entry `u`, apart from the first one, and commute with the
multiplication of `y` by an element of `M` from the right, if the multiplication is associative.

The alternating sum of the faces other than the zeroth one is therefore an operator on functions
`F y R` of an element `y` and a tuple `R`, which can be computed one entry at a time. This is the
operator `TauCeti.positiveFaceSum`. It is the bookkeeping device for homotopies on Hochschild chains
that change only the first entries of a tuple.

## Main definitions

* `TauCeti.positiveFaceSum F y R`: the sum `∑ᵢ (-1)ⁱ F y' R'` over the faces `(y', R')` of index
  `i + 1` of the tuple `(y, R)`.

## Main results

* `TauCeti.positiveFaceSum_cons`, `TauCeti.positiveFaceSum_cons_cons`: the operator for a tuple with
  one entry, and for a tuple with an additional first entry.
* `TauCeti.positiveFaceSum_mul`: the operator commutes with right multiplication of the
  coefficient.
-/

public section

namespace TauCeti

variable {M : Type*} {n : ℕ}

variable {N N' : Type*} [AddCommGroup N] [AddCommGroup N']

/-- The alternating sum `∑ᵢ (-1)ⁱ F y' R'` over the Hochschild faces `(y', R')` of index `i + 1` of
the tuple `(y, R)`. -/
def positiveFaceSum [Mul M] (F : M → (Fin n → M) → N) (y : M) (R : Fin (n + 1) → M) : N :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
    F (hochschildFace i.succ (Fin.cons y R : Fin (n + 2) → M) 0)
      (Fin.tail (hochschildFace i.succ (Fin.cons y R : Fin (n + 2) → M)))

/-- The defining formula of `positiveFaceSum`. -/
theorem positiveFaceSum_def [Mul M] (F : M → (Fin n → M) → N) (y : M) (R : Fin (n + 1) → M) :
    positiveFaceSum F y R = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
      F (hochschildFace i.succ (Fin.cons y R : Fin (n + 2) → M) 0)
        (Fin.tail (hochschildFace i.succ (Fin.cons y R : Fin (n + 2) → M))) :=
  (rfl)

/-- The alternating sum of all Hochschild faces is the zeroth face minus `positiveFaceSum`. -/
theorem sum_neg_one_pow_smul_hochschildFace_cons_cons [Mul M] (F : (Fin (n + 1) → M) → N) (y u : M)
    (R : Fin n → M) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F (hochschildFace i
      (Fin.cons y (Fin.cons u R : Fin (n + 1) → M) : Fin (n + 2) → M)) =
        F (Fin.cons (y * u) R) - positiveFaceSum (fun y R ↦ F (Fin.cons y R)) y (Fin.cons u R) := by
  rw [Fin.sum_univ_succ, hochschildFace_zero_cons_cons, positiveFaceSum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.cons_self_tail]
    simp [pow_succ]

/-- The operator `positiveFaceSum` for a tuple with two more entries `u` and `v`: the product `u v`
contributes to the first face, and the other faces do not change `u`. -/
theorem positiveFaceSum_cons_cons [Mul M] (F : M → (Fin (n + 1) → M) → N) (y u v : M)
    (R : Fin n → M) :
    positiveFaceSum F y (Fin.cons u (Fin.cons v R : Fin (n + 1) → M)) =
      F y (Fin.cons (u * v) R) -
        positiveFaceSum (fun y' R' ↦ F y' (Fin.cons u R')) y (Fin.cons v R) := by
  rw [positiveFaceSum, Fin.sum_univ_succ, positiveFaceSum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [hochschildFace_succ_zero_cons_cons_cons]
    simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hochschildFace_succ_succ_cons_cons]
    simp [pow_succ]

/-- An additive map commutes with `positiveFaceSum`. -/
theorem map_positiveFaceSum [Mul M] {G : Type*} [FunLike G N N'] [AddMonoidHomClass G N N'] (g : G)
    (F : M → (Fin n → M) → N) (y : M) (R : Fin (n + 1) → M) :
    g (positiveFaceSum F y R) = positiveFaceSum (fun y' R' ↦ g (F y' R')) y R := by
  simp [positiveFaceSum]

/-- The operator `positiveFaceSum` vanishes on the zero function. -/
@[simp]
theorem positiveFaceSum_zero [Mul M] (y : M) (R : Fin (n + 1) → M) :
    positiveFaceSum (fun _ _ ↦ (0 : N)) y R = 0 := by
  simp [positiveFaceSum]

/-- The operator `positiveFaceSum` is additive in the function. -/
theorem positiveFaceSum_sum [Mul M] {ι : Type*} (s : Finset ι) (F : ι → M → (Fin n → M) → N) (y : M)
    (R : Fin (n + 1) → M) :
    positiveFaceSum (fun y' R' ↦ ∑ j ∈ s, F j y' R') y R = ∑ j ∈ s, positiveFaceSum (F j) y R := by
  simp only [positiveFaceSum, Finset.smul_sum]
  exact Finset.sum_comm

/-- The operator `positiveFaceSum` for a tuple with one entry `u`, which multiplies `y` from the
left. -/
@[simp]
theorem positiveFaceSum_cons [Mul M] (F : M → (Fin 0 → M) → N) (y u : M) (R : Fin 0 → M) :
    positiveFaceSum F y (Fin.cons u R) = F (u * y) R := by
  rw [positiveFaceSum, Fin.sum_univ_one, hochschildFace_succ_zero_cons_cons]
  simp

/-- The operator `positiveFaceSum` commutes with the right multiplication of the coefficient. -/
theorem positiveFaceSum_mul [Semigroup M] (F : M → (Fin n → M) → N) (y z : M)
    (R : Fin (n + 1) → M) :
    positiveFaceSum F (y * z) R = positiveFaceSum (fun y' ↦ F (y' * z)) y R := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hochschildFace_succ_cons_mul]
  simp

end TauCeti
