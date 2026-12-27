/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Algebra.Polynomial.Degree.Comp
import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Approximate roots of monic polynomials

Let `A` be a monic polynomial of degree `r * m` over a nontrivial ring, not necessarily
commutative, in which `r` is invertible. Then `A` has exactly one approximate `r`-th root: a monic
polynomial `C` of degree `m` whose `r`-th power agrees with `A` in all degrees at least
`m * (r - 1)`, that is, in the highest `m` coefficients below the leading one.

## Main results

* `Polynomial.IsMonicOfDegree.exists_degree_sub_pow_lt`: existence, for `r` invertible.
* `Polynomial.IsMonicOfDegree.eq_of_degree_sub_pow_lt`: uniqueness, for `r` not a zero divisor.

* `Polynomial.IsMonicOfDegree.exists_comp_isMonicOfDegree_degree_sub_pow_lt` shows that over a
  commutative ring, an approximate root of a composite retains the monic right component
  when the degree of that component divides the degree of the root.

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
    have hd : (C + monomial j (↑u⁻¹ * c) - C).natDegree ≤ j :=
      he.trans_eq' (by rw [add_sub_cancel_left])
    have hdeg := natDegree_pow_sub_pow_le hC'.natDegree_eq.le hC.natDegree_eq.le hd r
    have hcoeff := hC'.coeff_pow_sub_pow hC hd r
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
  apply hC.eq_of_degree_pow_sub_pow_lt hD hr
  rw [← sub_sub_sub_cancel_left _ _ A]
  exact (degree_sub_le _ _).trans_lt (max_lt hAD hAC)

/-- Over a commutative ring, if `Q = U ∘ G` is monic of degree `L * r`, `G` is monic of degree
dividing `L` and `r` is invertible, then the approximate `r`-th root of `Q` has the form `C ∘ G`. -/
theorem IsMonicOfDegree.exists_comp_isMonicOfDegree_degree_sub_pow_lt
    {S : Type*} [CommRing S] {G U Q : S[X]} {n L r : ℕ}
    (hG : G.IsMonicOfDegree n) (hnL : n ∣ L) (hU : Q = U.comp G)
    (hQ : Q.IsMonicOfDegree (L * r)) (hr : IsUnit (r : S)) :
    ∃ C : S[X], (C.comp G).IsMonicOfDegree L ∧ (Q - C.comp G ^ r).degree < ↑(L * (r - 1)) := by
  obtain ⟨μ, rfl⟩ := hnL
  by_cases hn : n = 0
  · subst n
    simp only [zero_mul, isMonicOfDegree_zero_iff] at hQ ⊢
    exact ⟨1, by simp [hQ]⟩
  have : Nontrivial S := by
    by_contra! h
    exact hn (hG.natDegree_eq.symm.trans (by rw [Subsingleton.elim G 0, natDegree_zero]))
  have hUm : U.IsMonicOfDegree (r * μ) :=
    .of_comp hn (by rw [← hU, show r * μ * n = n * μ * r by ring]; exact hQ) hG
  obtain ⟨C, hC, hUC⟩ := hUm.exists_degree_sub_pow_lt hr
  have hCG := degree_comp_lt hUC (hG.natDegree_eq.trans_ne hn)
  rw [sub_comp, pow_comp, hG.natDegree_eq, ← hU, mul_right_comm, mul_comm μ n] at hCG
  exact ⟨C, mul_comm μ n ▸ hC.comp hn hG, hCG⟩

end Polynomial
