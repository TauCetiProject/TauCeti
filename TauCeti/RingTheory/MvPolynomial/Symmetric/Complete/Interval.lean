/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Complete homogeneous polynomials in an interval of variables

For an integer `m` and natural numbers `c`, `d`, the polynomial `TauCeti.intervalHsymm R m c d` is
Stanley's `h(m; c, d)`: the sum of the monomials `x_{k₁} ⋯ x_{kₘ}` over the integer sequences
`c ≥ k₁ ≥ ⋯ ≥ kₘ ≥ d`. For `m ≥ 0` and `d ≤ c` it is the complete homogeneous symmetric
polynomial of degree `m` in the variables `x_d, …, x_c`, and it is `0` for `m < 0` or `c < d`. The
second case includes the degree `m = 0`, where the complete homogeneous polynomial in no variables
is `1`, not `0`. In degree `n` it is the sum of the monomials of the weakly increasing words of
length `n` in `d, …, c` (`TauCeti.intervalHsymm_natCast_eq_sum_monotone`).

With this convention the recursion in the lowest variable,
`h(m; c, d) = [m = 0 and d = c] + x_d h(m - 1; c, d) + h(m; c, d + 1)`,
holds for every integer `m` and all `c`, `d` (`TauCeti.intervalHsymm_eq_ite_add`). It is the
recursion of the generating function of the lattice paths with right and down steps that end at
height `d`, sorted by their last step, when a right step at height `j` has weight `x_j`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Section 2.7, (2.35).
* The recursion follows `EnumerativeCombinatorics.chainSum_eq_ite_add` in
  `EnumerativeCombinatorics/LatticePath/RightDownPath.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, copyright (c) 2026 Colin Defant),
  where the polynomial is defined as the sum over sequences.
-/

public section

namespace TauCeti

open MvPolynomial

variable (R : Type*) [CommSemiring R]

/-- Stanley's `h(m; c, d)`: the complete homogeneous symmetric polynomial of integer degree `m` in
the variables `x_d, …, x_c`, read as `0` when `c < d`, even in degree `0`. It also vanishes for
`m < 0`. -/
noncomputable def intervalHsymm (m : ℤ) (c d : ℕ) : MvPolynomial ℕ R :=
  if d ≤ c then rename Subtype.val (hsymmInt (Finset.Icc d c) R m) else 0

variable {R}

/-- In a nonnegative degree and for `d ≤ c`, `intervalHsymm R m c d` is the complete homogeneous
symmetric polynomial in the variables `x_d, …, x_c`. -/
theorem intervalHsymm_of_nonneg {m : ℤ} {c d : ℕ} (hm : 0 ≤ m) (h : d ≤ c) :
    intervalHsymm R m c d = rename Subtype.val (hsymm (Finset.Icc d c) R m.toNat) := by
  rw [intervalHsymm, ite_eq_left h, hsymmInt_of_nonneg hm]

/-- In a natural-number degree `n` and for `d ≤ c`, `intervalHsymm R n c d` is the complete
homogeneous symmetric polynomial of degree `n` in the variables `x_d, …, x_c`. -/
theorem intervalHsymm_natCast (n : ℕ) {c d : ℕ} (h : d ≤ c) :
    intervalHsymm R n c d = rename Subtype.val (hsymm (Finset.Icc d c) R n) := by
  rw [intervalHsymm_of_nonneg (Int.natCast_nonneg n) h, Int.toNat_natCast]

/-- **`h(n; c, d)` as a sum over weakly increasing words**: for `d ≤ c` it is the sum of the
monomials `X (f 0) ⋯ X (f (n - 1))` over the weakly increasing words `f` of length `n` in
`d, …, c`. -/
theorem intervalHsymm_natCast_eq_sum_monotone (n : ℕ) {c d : ℕ} (h : d ≤ c)
    [DecidablePred (Monotone : (Fin n → Finset.Icc d c) → Prop)] :
    intervalHsymm R n c d =
      ∑ f : Fin n → Finset.Icc d c with Monotone f, ∏ i, X (f i : ℕ) := by
  rw [intervalHsymm_natCast n h]
  convert congrArg (rename Subtype.val) (hsymm_eq_sum_monotone (Finset.Icc d c) R n) using 3
  simp_rw [map_sum, map_prod, rename_X]

/-- `h(m; c, d) = 0` in a negative degree `m`. -/
@[simp]
theorem intervalHsymm_of_neg {m : ℤ} (hm : m < 0) (c d : ℕ) : intervalHsymm R m c d = 0 := by
  simp [intervalHsymm, hm]

/-- `h(m; c, d) = 0` when `c < d`, in every degree `m`. -/
@[simp]
theorem intervalHsymm_of_lt (m : ℤ) {c d : ℕ} (h : c < d) : intervalHsymm R m c d = 0 := by
  rw [intervalHsymm, ite_eq_right h.not_ge]

/-- `h(0; c, d)` is `1` if `d ≤ c` and `0` otherwise. -/
@[simp]
theorem intervalHsymm_zero (c d : ℕ) :
    intervalHsymm R 0 c d = if d ≤ c then 1 else 0 := by
  simp [intervalHsymm]

/-- Splitting off the lowest variable: `h(n + 1; c, d) = x_d h(n; c, d) + h(n + 1; c, d + 1)`,
by whether a monomial contains `x_d`. -/
theorem intervalHsymm_natCast_add_one (n c d : ℕ) :
    intervalHsymm R (n + 1) c d =
      X d * intervalHsymm R n c d + intervalHsymm R (n + 1) c (d + 1) := by
  rcases lt_or_ge c d with h | h
  · simp [h, h.trans d.lt_succ_self]
  -- Adjoin the variable `x_d` to those of `Icc (d + 1) c`.
  let e := Finset.subtypeInsertEquivOption (t := Finset.Icc (d + 1) c) (x := d) (by simp)
  -- Under `e`, `none` is the new variable `x_d` and `some` includes the others.
  have hnone : (e.symm none : ℕ) = d := rfl
  have hsome : (Subtype.val ∘ e.symm) ∘ some = Subtype.val := rfl
  have he (k : ℕ) : rename Subtype.val (hsymm (Finset.Icc d c) R k) =
      rename (Subtype.val ∘ e.symm) (hsymm (Option (Finset.Icc (d + 1) c)) R k) := by
    rw [← rename_rename, rename_hsymm, Finset.insert_Icc_add_one_left_eq_Icc h]
  have hlast : intervalHsymm R (n + 1) c (d + 1) =
      rename Subtype.val (hsymm (Finset.Icc (d + 1) c) R (n + 1)) := by
    rcases h.lt_or_eq with h | rfl
    · exact_mod_cast intervalHsymm_natCast (n + 1) h
    · -- There are no variables left, and the degree is positive.
      have : IsEmpty (Finset.Icc (d + 1) d) :=
        Finset.isEmpty_coe_sort.2 (Finset.Icc_eq_empty d.lt_succ_self.not_ge)
      rw [intervalHsymm_of_lt _ d.lt_succ_self, hsymm, Finset.univ_eq_empty, Finset.sum_empty,
        map_zero]
  rw [hlast, intervalHsymm_natCast n h, he, ← Nat.cast_add_one, intervalHsymm_natCast _ h, he,
    hsymm_option_succ, map_add, map_mul, rename_X, rename_rename,
    Function.comp_apply, hnone, hsome]

/-- **The recursion in the lowest variable**: for every integer `m`,
`h(m; c, d) = [m = 0 and d = c] + x_d h(m - 1; c, d) + h(m; c, d + 1)`. -/
theorem intervalHsymm_eq_ite_add (m : ℤ) (c d : ℕ) :
    intervalHsymm R m c d = (if m = 0 ∧ d = c then 1 else 0) +
      X d * intervalHsymm R (m - 1) c d + intervalHsymm R m c (d + 1) := by
  rcases lt_or_ge c d with h | h
  · simp [h, h.trans d.lt_succ_self, h.ne']
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [hm, hm.ne, show m - 1 < 0 by omega]
  · rcases h.lt_or_eq with h | rfl
    · simp [h.le, h.ne, Nat.succ_le_of_lt h]
    · simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [intervalHsymm_natCast_add_one, ite_eq_right (by omega), zero_add, add_sub_cancel_right]

end TauCeti
