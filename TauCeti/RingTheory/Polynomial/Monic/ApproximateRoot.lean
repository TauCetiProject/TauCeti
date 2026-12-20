/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Approximate roots of monic polynomials

Let `A` be a monic polynomial of degree `r * m` over a nontrivial ring, not necessarily
commutative, in which `r` is invertible. Then `A` has exactly one approximate `r`-th root: a monic
polynomial `C` of degree `m` whose `r`-th power agrees with `A` in all degrees at least
`m * (r - 1)`, that is, in the highest `m` coefficients below the leading one.

## Main results

* `Polynomial.IsMonicOfDegree.exists_degree_sub_pow_lt`: existence, for `r` invertible.
* `Polynomial.IsMonicOfDegree.eq_of_degree_sub_pow_lt`: uniqueness, for `r` not a zero divisor.
* `Polynomial.degree_comp_sub_comp_pow_lt`: composition on the right with a nonconstant polynomial
  preserves approximate roots.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.3, Lemma 3, p. 18.

The existence statement is adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), file `POLY/Composition/Engstrom.lean`, with a different
proof.
-/

public section

namespace Polynomial

variable {R : Type*} [Ring R]

/-- Let `p` and `q` be monic of degree `m` with `deg (p - q) ≤ d`. Then `p ^ (s + 1) - q ^ (s + 1)`
has degree at most `m * s + d`, and its coefficient in that degree is `s + 1` times the one of
`p - q` in degree `d`. -/
private theorem natDegree_pow_succ_sub_pow_succ_le_and_coeff {p q : R[X]} {m d : ℕ}
    (hp : p.IsMonicOfDegree m) (hq : q.IsMonicOfDegree m) (hd : (p - q).natDegree ≤ d) (s : ℕ) :
    (p ^ (s + 1) - q ^ (s + 1)).natDegree ≤ m * s + d ∧
      (p ^ (s + 1) - q ^ (s + 1)).coeff (m * s + d) = (s + 1) * (p - q).coeff d := by
  induction s with
  | zero => simpa using hd
  | succ s ih =>
    -- `p ^ (s + 2) - q ^ (s + 2) = p ^ (s + 1) * (p - q) + (p ^ (s + 1) - q ^ (s + 1)) * q`
    have hsplit : p ^ (s + 1 + 1) - q ^ (s + 1 + 1) =
        p ^ (s + 1) * (p - q) + (p ^ (s + 1) - q ^ (s + 1)) * q := by
      rw [mul_sub, sub_mul, pow_succ, pow_succ q]
      abel
    have h1 := (hp.pow (s + 1)).natDegree_eq.le
    have hc1 : (p ^ (s + 1)).coeff (m * (s + 1)) = 1 := by
      rw [← (hp.pow (s + 1)).natDegree_eq]
      exact (hp.pow (s + 1)).monic.coeff_natDegree
    have hc2 : q.coeff m = 1 := by
      rw [← hq.natDegree_eq]
      exact hq.monic.coeff_natDegree
    have he : m * (s + 1) + d = m * s + d + m := by ring
    rw [hsplit]
    refine ⟨natDegree_add_le_of_degree_le (natDegree_mul_le_of_le h1 hd)
      (he ▸ natDegree_mul_le_of_le ih.1 hq.natDegree_eq.le), ?_⟩
    rw [coeff_add, coeff_mul_add_eq_of_natDegree_le h1 hd, hc1, he,
      coeff_mul_add_eq_of_natDegree_le ih.1 hq.natDegree_eq.le, ih.2, hc2]
    rw [one_mul, mul_one, Nat.cast_add_one, add_one_mul (↑s + 1 : R), add_comm]

/-- Let `p` and `q` be monic of degree `m` with `deg (p - q) ≤ d`. Then `p ^ r - q ^ r` has degree
at most `m * (r - 1) + d`, and its coefficient in that degree is `r` times the one of `p - q` in
degree `d`. -/
private theorem natDegree_pow_sub_pow_le_and_coeff {p q : R[X]} {m d : ℕ}
    (hp : p.IsMonicOfDegree m) (hq : q.IsMonicOfDegree m) (hd : (p - q).natDegree ≤ d) (r : ℕ) :
    (p ^ r - q ^ r).natDegree ≤ m * (r - 1) + d ∧
      (p ^ r - q ^ r).coeff (m * (r - 1) + d) = r * (p - q).coeff d := by
  rcases r with _ | s
  · simp
  · simpa using natDegree_pow_succ_sub_pow_succ_le_and_coeff hp hq hd s


/-- **Existence of approximate roots**: if `A` is monic of degree `r * m` and `r` is invertible
in the nontrivial coefficient ring, then there is a monic polynomial `C` of degree `m` such that
`deg (A - C ^ r) < m * (r - 1)`. -/
theorem IsMonicOfDegree.exists_degree_sub_pow_lt [Nontrivial R] {A : R[X]} {r m : ℕ}
    (hA : A.IsMonicOfDegree (r * m)) (hr : IsUnit (r : R)) :
    ∃ C : R[X], C.IsMonicOfDegree m ∧ (A - C ^ r).degree < ↑(m * (r - 1)) := by
  obtain ⟨u, hu⟩ := hr
  -- Starting from `X ^ m`, correct the coefficients of `C` in the degrees `m - 1, …, 0`.
  suffices H : ∀ k j : ℕ, k + j = m →
      ∃ C : R[X], C.IsMonicOfDegree m ∧ (A - C ^ r).degree < ↑(m * (r - 1) + j) from
    H m 0 rfl
  intro k
  induction k with
  | zero =>
    intro j hj
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by rw [hu, Nat.cast_zero])
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr0
    have hdeg : m * (s + 1 - 1) + j = (s + 1) * m := by
      rw [Nat.add_sub_cancel, ← hj]
      ring
    have hX := isMonicOfDegree_X_pow R m
    refine ⟨X ^ m, hX, ?_⟩
    rw [hdeg]
    exact hA.degree_sub_lt (mul_comm m (s + 1) ▸ hX.pow (s + 1))
  | succ k ih =>
    intro j hkj
    obtain ⟨C, hC, hlt⟩ := ih (j + 1) (by omega)
    set c := (A - C ^ r).coeff (m * (r - 1) + j)
    have he : (monomial j (↑u⁻¹ * c)).natDegree ≤ j := natDegree_monomial_le _
    have hC' := hC.add_right (he.trans_lt (by omega : j < m))
    refine ⟨C + monomial j (↑u⁻¹ * c), hC', (degree_lt_iff_coeff_zero _ _).2 fun i hi ↦ ?_⟩
    obtain ⟨hdeg, hcoeff⟩ := natDegree_pow_sub_pow_le_and_coeff hC' hC
      (he.trans_eq' (by rw [add_sub_cancel_left])) r
    rw [← sub_sub_sub_cancel_right A _ (C ^ r), coeff_sub]
    rcases hi.eq_or_lt with rfl | hi
    · rw [hcoeff, add_sub_cancel_left, coeff_monomial_same, ← hu, Units.mul_inv_cancel_left,
        sub_self]
    · rw [(degree_lt_iff_coeff_zero _ _).1 hlt i hi,
        coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi), sub_zero]

/-- **Uniqueness of approximate roots**: if `r` is not a zero divisor in the coefficient ring,
there is at most one monic polynomial `C` of degree `m` with `deg (A - C ^ r) < m * (r - 1)`. -/
theorem IsMonicOfDegree.eq_of_degree_sub_pow_lt {A C D : R[X]} {r m : ℕ}
    (hC : C.IsMonicOfDegree m) (hD : D.IsMonicOfDegree m) (hr : (r : R) ∈ nonZeroDivisors R)
    (hAC : (A - C ^ r).degree < ↑(m * (r - 1))) (hAD : (A - D ^ r).degree < ↑(m * (r - 1))) :
    C = D := by
  have hcoeff := (natDegree_pow_sub_pow_le_and_coeff hC hD le_rfl r).2
  have hlt : (C ^ r - D ^ r).degree < ↑(m * (r - 1)) := by
    rw [← sub_sub_sub_cancel_left _ _ A]
    exact (degree_sub_le _ _).trans_lt (max_lt hAD hAC)
  rw [(degree_lt_iff_coeff_zero _ _).1 hlt _ (Nat.le_add_right _ _), coeff_natDegree,
    (Nat.cast_commute r _).eq] at hcoeff
  exact sub_eq_zero.1 (leadingCoeff_eq_zero.1
    ((mul_right_mem_nonZeroDivisors_eq_zero_iff hr).1 hcoeff.symm))

omit [Ring R] in
/-- If `C ^ r` agrees with `A` in all degrees at least `m * (r - 1)` and `q` is not constant, then
`(C ∘ q) ^ r` agrees with `A ∘ q` in all degrees at least `m * deg q * (r - 1)`. -/
theorem degree_comp_sub_comp_pow_lt [CommRing R] {A C q : R[X]} {r m : ℕ}
    (hAC : (A - C ^ r).degree < ↑(m * (r - 1))) (hq : q.natDegree ≠ 0) :
    (A.comp q - C.comp q ^ r).degree < ↑(m * q.natDegree * (r - 1)) := by
  rw [← pow_comp, ← sub_comp, mul_right_comm]
  by_cases h0 : A - C ^ r = 0
  · rw [h0, zero_comp, degree_zero]
    exact WithBot.bot_lt_coe _
  rw [← natDegree_lt_iff_degree_lt h0] at hAC
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_comp_le.trans_lt
    (Nat.mul_lt_mul_of_pos_right hAC (Nat.pos_of_ne_zero hq))))

end Polynomial
