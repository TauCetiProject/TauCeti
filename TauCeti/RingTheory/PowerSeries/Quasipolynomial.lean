/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.PowerSeries.Reciprocity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.Polynomial.Quasipolynomial.ForwardDiff
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.PolynomialSequence

/-!
# Generating functions of quasipolynomials

Let `R` be a commutative `ℚ`-algebra. A sequence `f : ℕ → R` agrees at every `n ≥ 0` with a
quasipolynomial of quasiperiod `N` whose constituents have degree at most `d` if and only if
`(1 - X ^ N) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree less than `N * (d + 1)`. Both
conditions say that the forward difference with step `N` of order `d + 1` of `f` vanishes.

More generally, if `∏ j ∈ J, (1 - X ^ N j)` times `∑ f(n) Xⁿ` is a polynomial of degree less than
`∑ j ∈ J, N j`, then `f` agrees at every `n ≥ 0` with a quasipolynomial whose quasiperiod is the
least common multiple of the `N j` and whose constituents have degree at most `#J - 1`. The bound on
the degree of the numerator is needed for the agreement at small `n`: the coefficients
`1, 0, 2, 0, 2, …` of `(1 + X ^ 2) / (1 - X ^ 2)` differ from `1 + (-1) ^ n` at `n = 0`.

The values of a quasipolynomial `q` at the negative integers have the generating function
`∑_{n ≥ 1} q(-n) Xⁿ`, which is `-F(1/x)` for the rational function `F = ∑_{n ≥ 0} q(n) Xⁿ`. This is
proved with denominators cleared, over every commutative ring.

## Main results

* `TauCeti.exists_quasipolynomial_iff`: the sequences with denominator `(1 - X ^ N) ^ (d + 1)`.
* `TauCeti.fwdDiff_iter_eq_zero_of_prod_mul_mk_eq`: over every commutative ring, a sequence with
  denominator `∏ j ∈ J, (1 - X ^ N j)` and numerator of degree less than `∑ j ∈ J, N j` is
  annihilated by `Δ_[L]^[#J]`, for every common multiple `L` of the `N j`.
* `TauCeti.exists_quasipolynomial_of_mul_prod`: sequences with denominator
  `∏ j ∈ J, (1 - X ^ N j)` and numerator of degree less than `∑ j ∈ J, N j` are quasipolynomials.
* `TauCeti.negSeries_quasipolynomial`: reciprocity for quasipolynomials.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Section 4.4 and
  Proposition 4.2.3.
* M. Beck and R. Sanyal, *Combinatorial Reciprocity Theorems* (2018), Proposition 4.5.1, p. 120, and
  Theorem 4.1.6, p. 111.
* C. Defant / Axiom Math, *Enumerative Combinatorics in Lean 4*,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean`. The statement of
  `TauCeti.exists_quasipolynomial_iff` is adapted from
  `isQuasipolynomialDegLE_iff_exists_mk_mul_one_sub_X_pow_pow` there, which treats sequences in a
  field of characteristic zero. The recurrence behind `TauCeti.negSeries_quasipolynomial` is
  `satisfiesRecurrenceInt_one_sub_X_pow_pow_of_isQuasipolynomialDegLE` there. The proof of
  `TauCeti.fwdDiff_iter_eq_zero_of_prod_mul_mk_eq` multiplies by the same cofactor as the proof of
  `isQuasipolynomial_ehrhartCount` in
  `EnumerativeCombinatorics/Polyhedral/EhrhartQuasipolynomial.lean` there.
-/

public section

open Finset fwdDiff
open scoped Polynomial

namespace TauCeti

open PowerSeries

variable {R : Type*} [CommRing R]

/-- When `N` and `d!` are units in the commutative ring `R`, a sequence `f : ℕ → R` agrees at every
`n ≥ 0` with a quasipolynomial of quasiperiod `N` with constituents of degree at most `d` if and
only if `(1 - X ^ N) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree less than `N * (d + 1)`. -/
theorem exists_quasipolynomial_iff_of_isUnit {N : ℕ} (f : ℕ → R) (d : ℕ) (hN : IsUnit (N : R))
    (hd : IsUnit (d.factorial : R)) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℕ, f n = (c n).eval (n : R)) ↔
      ∃ P : R[X], P.degree < (N * (d + 1) : ℕ) ∧ (1 - X ^ N : R⟦X⟧) ^ (d + 1) * mk f = P := by
  rw [exists_quasipolynomial_natCast_iff_fwdDiff_of_isUnit f d hN hd,
    exists_one_sub_X_pow_pow_mul_mk_eq_iff, funext_iff]
  simp only [Pi.zero_apply]

/-- **The denominator `(1 - X ^ N) ^ (d + 1)`**: over a `ℚ`-algebra, a sequence `f` agrees at every
`n ≥ 0` with a quasipolynomial of quasiperiod `N` with constituents of degree at most `d` if and
only if `(1 - X ^ N) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree less than `N * (d + 1)`. For
`N = 0` both conditions hold for every `f`. -/
theorem exists_quasipolynomial_iff [Algebra ℚ R] (f : ℕ → R) (N d : ℕ) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℕ, f n = (c n).eval (n : R)) ↔
      ∃ P : R[X], P.degree < (N * (d + 1) : ℕ) ∧ (1 - X ^ N : R⟦X⟧) ^ (d + 1) * mk f = P := by
  rw [exists_quasipolynomial_natCast_iff_fwdDiff, exists_one_sub_X_pow_pow_mul_mk_eq_iff,
    funext_iff]
  simp only [Pi.zero_apply]

/-- Let `L` be a common multiple of the numbers `N j`, for `j` in a finite set `J`. If
`(∏ j ∈ J, (1 - X ^ N j)) * ∑ f(n) Xⁿ` is a polynomial of degree less than `∑ j ∈ J, N j`, then the
forward difference with step `L` of order `#J` of `f` vanishes. -/
theorem fwdDiff_iter_eq_zero_of_prod_mul_mk_eq {ι : Type*} {J : Finset ι} {N : ι → ℕ} {L : ℕ}
    (hL : ∀ j ∈ J, N j ∣ L) {f : ℕ → R} {P : R[X]} (hP : P.degree < (∑ j ∈ J, N j : ℕ))
    (hf : (∏ j ∈ J, (1 - X ^ N j : R⟦X⟧)) * mk f = P) : Δ_[L]^[#J] f = 0 := by
  by_cases hJ : L = 0 ∧ J.Nonempty
  · exact hJ.1 ▸ fwdDiff_iter_zero_step f (card_ne_zero.2 hJ.2)
  -- `1 - X ^ L = (1 - X ^ N j) * G j` with `G j` of degree at most `L - N j`
  set G : ι → R[X] := fun j ↦ ∑ i ∈ range (L / N j), (Polynomial.X ^ N j) ^ i
  have hG (j : ι) (hj : j ∈ J) : (1 - X ^ N j : R⟦X⟧) * (G j : R⟦X⟧) = 1 - X ^ L := by
    simp only [G, Polynomial.coe_sum, Polynomial.coe_pow, Polynomial.coe_X]
    rw [mul_neg_geom_sum, ← pow_mul, Nat.mul_div_cancel' (hL j hj)]
  have hGdeg (j : ι) (hj : j ∈ J) : (G j).natDegree ≤ L - N j := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    rw [← pow_mul]
    refine (Polynomial.natDegree_X_pow_le _).trans (Nat.le_sub_of_add_le ?_)
    rw [← Nat.mul_succ, ← Nat.mul_div_cancel' (hL j hj)]
    exact Nat.mul_le_mul_left _ (mem_range.1 hi)
  have hsum : L * #J = ∑ j ∈ J, N j + ∑ j ∈ J, (L - N j) := by
    rw [← sum_add_distrib, sum_congr rfl fun j hj ↦ Nat.add_sub_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h ↦ hJ ⟨h, j, hj⟩) (hL j hj)), sum_const,
      smul_eq_mul, mul_comm]
  refine funext <| (exists_one_sub_X_pow_pow_mul_mk_eq_iff f _ _).1 ⟨P * ∏ j ∈ J, G j, ?_, ?_⟩
  · have hprod : (∏ j ∈ J, G j).degree ≤ (∑ j ∈ J, (L - N j) : ℕ) :=
      Polynomial.natDegree_le_iff_degree_le.1 <|
        (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum hGdeg)
    rw [hsum, Nat.cast_add]
    exact (Polynomial.degree_mul_le _ _).trans_lt <| (add_le_add_right hprod _).trans_lt <|
      WithBot.add_lt_add_right WithBot.coe_ne_bot hP
  · have hcoe : ((∏ j ∈ J, G j : R[X]) : R⟦X⟧) = ∏ j ∈ J, (G j : R⟦X⟧) :=
      map_prod Polynomial.coeToPowerSeries.ringHom G J
    rw [← prod_eq_pow_card hG, prod_mul_distrib, Polynomial.coe_mul, ← hf, hcoe, mul_right_comm]

/-- **Products of denominators**: over a `ℚ`-algebra, if
`(∏ j ∈ J, (1 - X ^ N j)) * ∑ f(n) Xⁿ` is a polynomial of degree less than `∑ j ∈ J, N j`, then `f`
agrees at every `n ≥ 0` with a quasipolynomial whose quasiperiod is the least common multiple of the
`N j` and whose constituents have degree at most `#J - 1`. If some `N j` is `0`, the quasiperiod is
`0` and the conclusion holds for every `f`; if `J` is empty, then `f = 0`. -/
theorem exists_quasipolynomial_of_mul_prod [Algebra ℚ R] {ι : Type*} {J : Finset ι} {N : ι → ℕ}
    {f : ℕ → R} {P : R[X]} (hP : P.degree < (∑ j ∈ J, N j : ℕ))
    (hf : (∏ j ∈ J, (1 - X ^ N j : R⟦X⟧)) * mk f = P) :
    ∃ c : ZMod (J.lcm N) → R[X], (∀ a, (c a).natDegree ≤ #J - 1) ∧
      ∀ n : ℕ, f n = (c n).eval (n : R) :=
  (exists_quasipolynomial_natCast_iff_fwdDiff f _ _).2 <|
    fwdDiff_iter_eq_zero_of_le
      (fwdDiff_iter_eq_zero_of_prod_mul_mk_eq (fun _ ↦ dvd_lcm) hP hf) (by omega)

/-- **Reciprocity for quasipolynomials**, with denominators cleared, over every commutative ring.
Let `q` be a quasipolynomial of quasiperiod `N` with constituents of degree at most `d`. Then
`(1 - X ^ N) ^ (d + 1) * ∑_{n ≥ 0} q(n) Xⁿ` is a polynomial `P` of degree less than `N * (d + 1)`,
and `(1 - X ^ N) ^ (d + 1) * ∑_{n ≥ 1} q(-n) Xⁿ` is `(-1) ^ d` times the reflection
`x ^ (N * (d + 1)) P(1/x)`. -/
theorem negSeries_quasipolynomial {N d : ℕ} {c : ZMod N → R[X]} (hc : ∀ a, (c a).natDegree ≤ d)
    {q : ℤ → R} (hq : ∀ n : ℤ, q n = (c n).eval (n : R)) :
    ∃ P : R[X], P.degree < (N * (d + 1) : ℕ) ∧
      (1 - X ^ N : R⟦X⟧) ^ (d + 1) * mk (fun n : ℕ ↦ q n) = P ∧
      (1 - X ^ N : R⟦X⟧) ^ (d + 1) * negSeries q =
        (-1) ^ d * (P.reflect (N * (d + 1)) : R⟦X⟧) := by
  have hΔ : Δ_[(N : ℤ)]^[d + 1] q = 0 := funext hq ▸
    fwdDiff_iter_eval_constituent_eq_zero fun a ↦ Nat.lt_succ_iff.2 (hc a)
  obtain ⟨P, hP, hPq⟩ := (exists_one_sub_X_pow_pow_mul_mk_eq_iff (fun n : ℕ ↦ q n) N (d + 1)).2
    fun n ↦ by rw [fwdDiff_iter_comp_natCast, hΔ, Pi.zero_apply]
  refine ⟨P, hP, hPq, ?_⟩
  rw [one_sub_X_pow_pow_mul_negSeries hΔ hPq, pow_succ _ (d + 1), pow_succ]
  simp

end TauCeti
