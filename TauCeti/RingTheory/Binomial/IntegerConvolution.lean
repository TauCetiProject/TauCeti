/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.RingTheory.Binomial.Convolution

/-!
# Integer-weighted convolution in additive groups

The subset-weighted Vandermonde identity contracts a double finite sum whose
values depend only on the chosen subset size. Integer weights act by repeated
addition, so the value group needs no binomial ring or rational scalar action.
The fixed-depth mode Leibniz identity uses this contraction before applying
any vertex-specific identities.
-/

public section

namespace Int

/-- Contract the subset index in an integer-weighted Vandermonde sum.
The value at each subset size can lie in any additive commutative group. -/
theorem sum_antidiagonal_sum_range_choose_smul {M : Type*} [AddCommGroup M]
    (m k : ℤ) (s : ℕ) (f : ℕ → M) :
    (∑ ij ∈ Finset.antidiagonal s, ∑ t ∈ Finset.range (s + 1),
      (_root_.Ring.choose m ij.1 * _root_.Ring.choose k ij.2 *
        _root_.Ring.choose (ij.1 : ℤ) t) • f t) =
      ∑ tp ∈ Finset.antidiagonal s,
        (_root_.Ring.choose m tp.1 * _root_.Ring.choose (m + k - tp.1) tp.2) • f tp.1 := by
  classical
  rw [Finset.sum_comm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun t p ↦ (_root_.Ring.choose m t * _root_.Ring.choose (m + k - t) p) • f t) s]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  exact TauCeti.Ring.sum_antidiagonal_choose_mul_choose_mul_choose (R := ℤ) m k s t
    (Nat.le_of_lt_succ (Finset.mem_range.mp ht))

end Int
