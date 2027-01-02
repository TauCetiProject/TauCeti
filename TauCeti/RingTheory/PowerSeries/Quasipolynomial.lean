/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.PowerSeries.Reciprocity
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Polynomial.Quasipolynomial.ForwardDiff
import TauCeti.Algebra.Polynomial.Quasipolynomial.RootsOfUnity
import TauCeti.RingTheory.PowerSeries.PolynomialSequence
import TauCeti.RingTheory.PowerSeries.Rational.ClosedForm

/-!
# Generating functions of quasipolynomials

Let `R` be a `ℚ`-algebra. A sequence `f : ℕ → R` agrees at every `n ≥ 0` with a quasipolynomial of
quasiperiod `N` whose constituents have degree at most `d` if and only if
`(1 - X ^ N) ^ (d + 1) * ∑ f(n) Xⁿ` is a polynomial of degree less than `N * (d + 1)`. Both
conditions say that the forward difference with step `N` of order `d + 1` of `f` vanishes.

More generally, if `R` is commutative and `∏ j ∈ J, (1 - X ^ N j)` times `∑ f(n) Xⁿ` is a polynomial
of degree less than `∑ j ∈ J, N j`, then `f` agrees at every `n ≥ 0` with a quasipolynomial whose
quasiperiod is the least common multiple of the `N j` and whose constituents have degree at most
`#J - 1`. The bound on the degree of the numerator is needed for the agreement at small `n`: the
coefficients `1, 0, 2, 0, 2, …` of `(1 + X ^ 2) / (1 - X ^ 2)` differ from `1 + (-1) ^ n` at
`n = 0`.

The values of a quasipolynomial `q` at the negative integers have the generating function
`∑_{n ≥ 1} q(-n) Xⁿ`, which is `-F(1/x)` for the rational function `F = ∑_{n ≥ 0} q(n) Xⁿ`. This is
proved with denominators cleared, over every ring.

Let `K` be a field of characteristic zero in which `X ^ N - 1` splits, with `N ≠ 0`. The
constituents of a quasipolynomial of quasiperiod `N` over `K` have degree less than `k` if and only
if every pole of its generating function has order at most `k`. So the degree of a nonzero
quasipolynomial, which is the largest degree of a constituent, is one less than the largest order of
a pole. The splitting is needed: over `ℚ`, the generating function of `n * (1, -1, 0, 1, -1, 0, …)`
has the denominator `(1 + X + X ^ 2) ^ 2` in lowest terms, which has no root in `ℚ`.

## Main results

* `TauCeti.exists_quasipolynomial_iff`: the sequences with denominator `(1 - X ^ N) ^ (d + 1)`.
* `TauCeti.exists_quasipolynomial_of_prod_mul_mk_eq`: sequences with denominator
  `∏ j ∈ J, (1 - X ^ N j)` and numerator of degree less than `∑ j ∈ J, N j` are quasipolynomials.
  `TauCeti.exists_quasipolynomial_of_prod_mul_mk_eq_of_isUnit` is the version over every commutative
  ring in which the least common multiple of the `N j` and `(#J - 1)!` are units.
* `TauCeti.negSeries_quasipolynomial`: reciprocity for quasipolynomials.
* `IsCoprime.forall_degree_constituent_lt_iff`: the degree from the orders of the poles.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Section 4.4 and
  Propositions 4.2.3 and 4.4.1.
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

end CommRing

/-- **The degree of a quasipolynomial from the poles**: over a field of characteristic zero in which
`X ^ N - 1` splits, with `N ≠ 0`, let `∑ f(n) Xⁿ` be the fraction of `P` by `Q` in lowest terms, and
let `f` agree at all large `n` with the quasipolynomial of quasiperiod `N` with constituents `c`.
Then the constituents have degree less than `k` if and only if every root of `Q` has multiplicity at
most `k`. So if the quasipolynomial is nonzero, the largest multiplicity of a root of `Q` is one
more than its degree, and if it is zero, `Q` has no roots. -/
theorem _root_.IsCoprime.forall_degree_constituent_lt_iff {K : Type*} [Field K] [CharZero K]
    {N : ℕ} [NeZero N] {f : ℕ → K} {P Q : K[X]} {c : ZMod N → K[X]} (hPQ : IsCoprime P Q)
    (hK : (Polynomial.X ^ N - 1 : K[X]).Splits) (hf : mk f * (Q : K⟦X⟧) = P)
    (hc : ∀ᶠ n : ℕ in atTop, f n = (c n).eval (n : K)) (k : ℕ) :
    (∀ a, (c a).degree < k) ↔ ∀ x, Q.rootMultiplicity x ≤ k := by
  let g (n : ℤ) : K := (c n).eval (n : K)
  have hpoles {p : K → K[X]}
      (hp : ∀ n : ℤ, g n = ∑ γ ∈ Polynomial.nthRootsFinset N (1 : K), (p γ).eval (n : K) * γ ^ n) :=
    hPQ.forall_rootMultiplicity_le_iff_of_eventually_eq_sum_eval_mul_pow hf
      (hc.mono fun n hn ↦ by simpa [g, hn] using hp n)
      (fun _ ↦ Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero) k
  have hsum := exists_constituent_mem_iff_exists_eq_sum_eval_mul_zpow (NeZero.ne _) hK g
    (Polynomial.degreeLT K k)
  simp only [Polynomial.mem_degreeLT] at hsum
  constructor
  · intro h
    obtain ⟨p, hp, hg⟩ := hsum.1 ⟨c, h, fun _ ↦ rfl⟩
    exact (hpoles hg).2 hp
  · intro h
    obtain ⟨p, hg⟩ := (mem_quasipolynomials_iff_exists_eq_sum_eval_mul_zpow (NeZero.ne _) hK).1
      (mem_quasipolynomials_iff.2 ⟨c, fun _ ↦ rfl⟩ : g ∈ quasipolynomials K N)
    obtain ⟨c', hc', hg'⟩ := hsum.2 ⟨p, (hpoles hg).1 h, hg⟩
    exact quasipolynomials.constituent_unique hg' ▸ hc'

end TauCeti
