/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Quasipolynomial.Basic
public import TauCeti.RingTheory.PowerSeries.Reciprocity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Polynomial.Div
import TauCeti.Algebra.Polynomial.Quasipolynomial.ForwardDiff
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.PolynomialSequence

/-!
# Generating functions of quasipolynomials

Let `R` be a `ℚ`-algebra. A sequence `f : ℕ → R` agrees at every `n ≥ 0` with a quasipolynomial of
quasiperiod `N` whose constituents have degree at most `d` if and only if
`(1 - X ^ N) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree less than `N * (d + 1)`. Both
conditions say that the forward difference with step `N` of order `d + 1` of `f` vanishes.

More generally, if `R` is commutative and `∏ j ∈ J, (1 - X ^ N j)` times `∑ f(n) Xⁿ` is a polynomial
of degree less than `∑ j ∈ J, N j`, then `f` agrees at every `n ≥ 0` with a quasipolynomial whose
quasiperiod is the least common multiple of the `N j` and whose constituents have degree at most
`#J - 1`. Without the bound on the degree of the numerator `P`, exactly one quasipolynomial agrees
with `f` at all large `n`, if no `N j` is `0`. They agree for `n > deg P - ∑ j ∈ J, N j`, and if
`P ≠ 0` and `deg P ≥ ∑ j ∈ J, N j`, they differ at `n = deg P - ∑ j ∈ J, N j`. For example, the
coefficients `1, 0, 2, 0, 2, …` of `(1 + X ^ 2) / (1 - X ^ 2)` differ from `1 + (-1) ^ n` at `n = 0`
and nowhere else.

The values of a quasipolynomial `q` at the negative integers have the generating function
`∑_{n ≥ 1} q(-n) Xⁿ`, which is `-F(1/x)` for the rational function `F = ∑_{n ≥ 0} q(n) Xⁿ`. This is
proved with denominators cleared, over every ring.

## Main results

* `TauCeti.exists_quasipolynomial_iff`: the sequences with denominator `(1 - X ^ N) ^ (d + 1)`.
* `TauCeti.exists_quasipolynomial_of_prod_mul_mk_eq`: sequences with denominator
  `∏ j ∈ J, (1 - X ^ N j)` and numerator of degree less than `∑ j ∈ J, N j` are quasipolynomials.
  `TauCeti.exists_quasipolynomial_of_prod_mul_mk_eq_of_isUnit` is the version over every commutative
  ring in which the least common multiple of the `N j` and `(#J - 1)!` are units.
* `TauCeti.exists_quasipolynomial_eventually_of_prod_mul_mk_eq`: for the same denominator with all
  `N j` nonzero and a numerator `P` of any degree, exactly one quasipolynomial agrees with the
  sequence at all large `n`; they agree for `n > deg P - ∑ j ∈ J, N j`.
  `TauCeti.exists_quasipolynomial_eventually_of_prod_mul_mk_eq_of_isUnit` is the version over every
  commutative ring in which the least common multiple of the `N j` and `(#J - 1)!` are units.
* `TauCeti.negSeries_quasipolynomial`: reciprocity for quasipolynomials.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Section 4.4 and
  Propositions 4.2.2 and 4.2.3.
* M. Beck and R. Sanyal, *Combinatorial Reciprocity Theorems* (2018), Proposition 4.5.1, p. 120, and
  Theorem 4.1.6, p. 111.
* C. Defant / Axiom Math, *Enumerative Combinatorics in Lean 4*,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean`. The statement of
  `TauCeti.exists_quasipolynomial_iff` is adapted from
  `isQuasipolynomialDegLE_iff_exists_mk_mul_one_sub_X_pow_pow` there, which treats sequences in a
  field of characteristic zero. The recurrence behind `TauCeti.negSeries_quasipolynomial` is
  `satisfiesRecurrenceInt_one_sub_X_pow_pow_of_isQuasipolynomialDegLE` there.
-/

public section

open Filter Finset fwdDiff
open scoped Polynomial

namespace TauCeti

open PowerSeries

section Ring

variable {R : Type*} [Ring R]

/-- When `N` and `d!` are units in the ring `R`, a sequence `f : ℕ → R` agrees at every `n ≥ 0`
with a quasipolynomial of quasiperiod `N` with constituents of degree at most `d` if and only if
`(1 - X ^ N) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree less than `N * (d + 1)`. -/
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

/-- **Reciprocity for quasipolynomials**, with denominators cleared, over every ring. Let `q` be a
quasipolynomial of quasiperiod `N` with constituents of degree at most `d`. Then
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
    fwdDiff_iter_eval_constituent_eq_zero fun a ↦
      (Polynomial.natDegree_le_iff_degree_le.1 (hc a)).trans_lt (Nat.cast_lt.2 d.lt_succ_self)
  obtain ⟨P, hP, hPq⟩ := (exists_one_sub_X_pow_pow_mul_mk_eq_iff (fun n : ℕ ↦ q n) N (d + 1)).2
    fun n ↦ by rw [fwdDiff_iter_comp_natCast, hΔ, Pi.zero_apply]
  refine ⟨P, hP, hPq, ?_⟩
  rw [one_sub_X_pow_pow_mul_negSeries hΔ hPq, pow_succ _ (d + 1), pow_succ]
  simp

end Ring

section CommRing

variable {R : Type*} [CommRing R] {ι : Type*} {J : Finset ι} {N : ι → ℕ} {f : ℕ → R} {P : R[X]}

/-- Let `(∏ j ∈ J, (1 - X ^ N j)) * ∑ f(n) Xⁿ` be a polynomial of degree less than `∑ j ∈ J, N j`.
When the least common multiple of the `N j` and `(#J - 1)!` are units in the commutative ring `R`,
the sequence `f` agrees at every `n ≥ 0` with a quasipolynomial whose quasiperiod is that least
common multiple and whose constituents have degree at most `#J - 1`. -/
theorem exists_quasipolynomial_of_prod_mul_mk_eq_of_isUnit
    (hP : P.degree < (∑ j ∈ J, N j : ℕ)) (hf : (∏ j ∈ J, (1 - X ^ N j : R⟦X⟧)) * mk f = P)
    (hN : IsUnit ((J.lcm N : ℕ) : R)) (hJ : IsUnit ((#J - 1).factorial : R)) :
    ∃ c : ZMod (J.lcm N) → R[X], (∀ a, (c a).natDegree ≤ #J - 1) ∧
      ∀ n : ℕ, f n = (c n).eval (n : R) :=
  (exists_quasipolynomial_natCast_iff_fwdDiff_of_isUnit f _ hN hJ).2 <|
    fwdDiff_iter_eq_zero_of_le
      (fwdDiff_iter_eq_zero_of_prod_mul_mk_eq (fun _ ↦ dvd_lcm) hP hf) (by omega)

/-- **Products of denominators**: over a commutative `ℚ`-algebra, if
`(∏ j ∈ J, (1 - X ^ N j)) * ∑ f(n) Xⁿ` is a polynomial of degree less than `∑ j ∈ J, N j`, then `f`
agrees at every `n ≥ 0` with a quasipolynomial whose quasiperiod is the least common multiple of the
`N j` and whose constituents have degree at most `#J - 1`. If some `N j` is `0`, the quasiperiod is
`0` and the conclusion holds for every `f`; if `J` is empty, then `f = 0`. -/
theorem exists_quasipolynomial_of_prod_mul_mk_eq [Algebra ℚ R]
    (hP : P.degree < (∑ j ∈ J, N j : ℕ)) (hf : (∏ j ∈ J, (1 - X ^ N j : R⟦X⟧)) * mk f = P) :
    ∃ c : ZMod (J.lcm N) → R[X], (∀ a, (c a).natDegree ≤ #J - 1) ∧
      ∀ n : ℕ, f n = (c n).eval (n : R) := by
  rcases eq_or_ne (J.lcm N) 0 with h | h
  · exact (exists_quasipolynomial_natCast_iff_fwdDiff f _ _).2 <|
      h ▸ fwdDiff_iter_zero_step f (Nat.succ_ne_zero _)
  · exact exists_quasipolynomial_of_prod_mul_mk_eq_of_isUnit hP hf (isUnit_natCast_of_ne_zero ℚ h)
      (IsUnit.natCast_factorial_of_algebra ℚ _)

/-- Let `(∏ j ∈ J, (1 - X ^ N j)) * ∑ f(n) Xⁿ` be a polynomial `P` of any degree. When the least
common multiple of the `N j` and `(#J - 1)!` are units in the commutative ring `R`, exactly one
quasipolynomial `q` agrees with `f` at all large `n`. Its quasiperiod is that least common multiple,
and it has constituents `c` of degree at most `#J - 1`. The agreement `f(n) = q(n)` holds for every
`n ≥ 0` with `n > deg P - ∑ j ∈ J, N j`. At `n = deg P - ∑ j ∈ J, N j`, if this is not negative,
`f(n) - q(n)` is `(-1) ^ #J` times the leading coefficient of `P`. Here the degree of the zero
polynomial is `0`. -/
theorem exists_quasipolynomial_eventually_of_prod_mul_mk_eq_of_isUnit
    (hf : (∏ j ∈ J, (1 - X ^ N j : R⟦X⟧)) * mk f = P)
    (hN : IsUnit ((J.lcm N : ℕ) : R)) (hJ : IsUnit ((#J - 1).factorial : R)) :
    ∃ c : ZMod (J.lcm N) → R[X], (∀ a, (c a).natDegree ≤ #J - 1) ∧
      (∀ n : ℕ, P.natDegree < n + ∑ j ∈ J, N j → f n = (c n).eval (n : R)) ∧
      (∀ n : ℕ, P.natDegree = n + ∑ j ∈ J, N j →
        f n = (c n).eval (n : R) + (-1) ^ #J * P.leadingCoeff) ∧
      ∀ q : ℤ → R, (IsQuasipolynomial q ∧ ∀ᶠ n : ℕ in atTop, f n = q n) ↔
        q = fun n : ℤ ↦ (c n).eval (n : R) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, by simp, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _,
      fun q ↦ iff_of_true ⟨Subsingleton.elim 0 q ▸ mem_quasipolynomialSubalgebra.1 (zero_mem _),
        .of_forall fun _ ↦ Subsingleton.elim _ _⟩ (Subsingleton.elim _ _)⟩
  have hL : J.lcm N ≠ 0 := fun h ↦ hN.ne_zero (by rw [h, Nat.cast_zero])
  have hmonic (j : ι) (hj : j ∈ J) :=
    Polynomial.monic_X_pow_sub_one (R := R) (Finset.lcm_ne_zero_iff.1 hL j hj)
  -- up to sign, the denominator is the monic polynomial `M` of degree `∑ j ∈ J, N j`
  set M : R[X] := ∏ j ∈ J, (Polynomial.X ^ N j - 1)
  have hM : M.Monic := Polynomial.monic_prod_of_monic _ _ hmonic
  have hMdeg : M.natDegree = ∑ j ∈ J, N j := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmonic]
    exact sum_congr rfl fun j _ ↦ by rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  set ε : R[X] := Polynomial.C ((-1) ^ #J) with hε
  have hεε : ε * ε = 1 := by simp [hε, ← mul_pow]
  have hprod : ((ε * M : R[X]) : R⟦X⟧) = ∏ j ∈ J, (1 - X ^ N j : R⟦X⟧) := by
    rw [hε, map_pow, map_neg, map_one, ← prod_neg, ← Polynomial.coeToPowerSeries.ringHom_apply,
      map_prod]
    simp
  -- subtracting the polynomial part `ε * (P /ₘ M)` leaves a proper fraction with numerator `P %ₘ M`
  have hmod : P - ε * (P /ₘ M) * (ε * M) = P %ₘ M := by
    rw [Polynomial.modByMonic_eq_sub_mul_div]
    linear_combination -(M * (P /ₘ M)) * hεε
  have hg := mk_sub_coeff_mul_coe (hprod ▸ (mul_comm _ _).trans hf) (ε * (P /ₘ M))
  rw [hmod, hprod, mul_comm] at hg
  obtain ⟨c, hc, hgc⟩ := exists_quasipolynomial_of_prod_mul_mk_eq_of_isUnit
    (hMdeg ▸ Polynomial.degree_eq_natDegree hM.ne_zero ▸ Polynomial.degree_modByMonic_lt P hM)
    hg hN hJ
  simp only [hε, Polynomial.coeff_C_mul] at hgc
  have hlarge (n : ℕ) (hn : P.natDegree < n + ∑ j ∈ J, N j) : f n = (c n).eval (n : R) := by
    have hdeg := Polynomial.degree_divByMonic_lt_of_degree_lt (q := P) (N := n) hM <|
      Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
    rw [← hgc, Polynomial.coeff_eq_zero_of_degree_lt hdeg, mul_zero, sub_zero]
  refine ⟨c, hc, hlarge, fun n hn ↦ ?_, fun q ↦ isQuasipolynomial_and_eventually_eq_iff hL ?_⟩
  · rcases eq_or_ne P 0 with rfl | hP
    · simp [← hgc]
    have hdeg : (P /ₘ M).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic P hM, hMdeg, hn, Nat.add_sub_cancel]
    have hle : M.degree ≤ P.degree := by
      rw [Polynomial.degree_eq_natDegree hM.ne_zero, Polynomial.degree_eq_natDegree hP, hMdeg, hn]
      exact Nat.cast_le.2 (Nat.le_add_left _ _)
    rw [← hgc, ← Polynomial.leadingCoeff_divByMonic_of_monic hM hle, Polynomial.leadingCoeff, hdeg,
      sub_add_cancel]
  · filter_upwards [eventually_gt_atTop P.natDegree] with n hn
    exact hlarge n (hn.trans_le (Nat.le_add_right _ _))

/-- **Products of denominators, eventual form**: over a commutative `ℚ`-algebra, let
`(∏ j ∈ J, (1 - X ^ N j)) * ∑ f(n) Xⁿ` be a polynomial `P` of any degree, with all `N j` nonzero.
Exactly one quasipolynomial `q` agrees with `f` at all large `n`. Its quasiperiod is the least
common multiple of the `N j`, and it has constituents `c` of degree at most `#J - 1`. The agreement
`f(n) = q(n)` holds for every `n ≥ 0` with `n > deg P - ∑ j ∈ J, N j`. At
`n = deg P - ∑ j ∈ J, N j`, if this is not negative, `f(n) - q(n)` is `(-1) ^ #J` times the leading
coefficient of `P`, so that `f(n) ≠ q(n)` if `P ≠ 0`. Here the degree of the zero polynomial is
`0`. -/
theorem exists_quasipolynomial_eventually_of_prod_mul_mk_eq [Algebra ℚ R]
    (hN : ∀ j ∈ J, N j ≠ 0) (hf : (∏ j ∈ J, (1 - X ^ N j : R⟦X⟧)) * mk f = P) :
    ∃ c : ZMod (J.lcm N) → R[X], (∀ a, (c a).natDegree ≤ #J - 1) ∧
      (∀ n : ℕ, P.natDegree < n + ∑ j ∈ J, N j → f n = (c n).eval (n : R)) ∧
      (∀ n : ℕ, P.natDegree = n + ∑ j ∈ J, N j →
        f n = (c n).eval (n : R) + (-1) ^ #J * P.leadingCoeff) ∧
      ∀ q : ℤ → R, (IsQuasipolynomial q ∧ ∀ᶠ n : ℕ in atTop, f n = q n) ↔
        q = fun n : ℤ ↦ (c n).eval (n : R) :=
  exists_quasipolynomial_eventually_of_prod_mul_mk_eq_of_isUnit hf
    (isUnit_natCast_of_ne_zero ℚ (Finset.lcm_ne_zero_iff.2 hN))
    (IsUnit.natCast_factorial_of_algebra ℚ _)

end CommRing

end TauCeti
