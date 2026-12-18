/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.RootString.G2.ShortPair

/-!
# Integral short-root insertion in the positive G₂ algebra

For positive Chevalley root vectors `x, y, z, w, v, s` corresponding to
`α, β, α+β, 2α+β, 3α+β, 3α+2β`, with `α` short, this file computes the
coefficients of `x⁽ⁿ⁾ y⁽ᵃ⁾ z⁽ᵇ⁾ w⁽ᶜ⁾ v⁽ᵈ⁾ s⁽ᵉ⁾ x⁽ᶠ⁾` in the same ordered
monomials. The coefficients are natural numbers, including the powers of two and three
coming from the short-root strings. No bad prime is inverted in the coefficients.

`TauCeti.Associative.G2.dividedPower_mul_orderedMonomial` combines the two root-string
straightening rules with the central-commutator rules for `[x,w] = 3v` and `[w,z] = 3s`.
The last crossing is essential: the `w` factors released while crossing `y` need not
commute with the remaining `z` factors. The four summation indices record these four
successive crossings. The formula is an identity in a rational algebra; interpreting
it after integral specialization does not mean dividing by factorials in positive
characteristic. No independence of the ordered monomials is asserted.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §26.2.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.

The two root-string formulas are those in
`TauCeti.RingTheory.DividedPowers.RootString.G2.Basic` and
`TauCeti.RingTheory.DividedPowers.RootString.G2.ShortPair`.
-/

public section

namespace TauCeti.Associative.G2

open Finset

attribute [local instance] HasUniqueDiv.of_module_rat

variable {A : Type*} [Semiring A] [Algebra ℚ A] {x y z w v s : A}

/-- The positive type-G₂ ordered monomial `y⁽ᵃ⁾ z⁽ᵇ⁾ w⁽ᶜ⁾ v⁽ᵈ⁾ s⁽ᵉ⁾ x⁽ᶠ⁾`. -/
noncomputable def orderedMonomial (x y z w v s : A) (a b c d e f : ℕ) : A :=
  dividedPower a y * dividedPower b z * dividedPower c w * dividedPower d v *
    dividedPower e s * dividedPower f x

/-- The six factors of a type-G₂ ordered monomial. -/
theorem orderedMonomial_def (x y z w v s : A) (a b c d e f : ℕ) :
    orderedMonomial x y z w v s a b c d e f =
      dividedPower a y * dividedPower b z * dividedPower c w * dividedPower d v *
        dividedPower e s * dividedPower f x := (rfl)

-- Only the w/z crossing is noncommutative in the product of these two tails.
private theorem collect_tails (hzv : Commute z v) (hzs : Commute z s) (hwv : Commute w v)
    (hws : Commute w s) (hvs : Commute v s) (b c d e B C D E f : ℕ)
    (hmove : dividedPower c w * dividedPower B z =
      ∑ t ∈ range (min c B + 1),
        (3 ^ t) • (dividedPower (B - t) z * dividedPower t s * dividedPower (c - t) w)) :
    (dividedPower b z * dividedPower c w * dividedPower d v * dividedPower e s) *
        (dividedPower B z * dividedPower C w * dividedPower D v * dividedPower E s *
          dividedPower f x) =
      ∑ t ∈ range (min c B + 1),
        (3 ^ t * Nat.choose (b + (B - t)) b * Nat.choose (c - t + C) (c - t) *
          Nat.choose (d + D) d * Nat.choose (t + e) t *
          Nat.choose (t + e + E) (t + e)) •
        (dividedPower (b + (B - t)) z * dividedPower (c - t + C) w *
          dividedPower (d + D) v * dividedPower (t + e + E) s * dividedPower f x) := by
  classical
  simp only [mul_assoc]
  rw [(commute_dividedPower_dividedPower hzs.symm e B).left_comm,
    (commute_dividedPower_dividedPower hzv.symm d B).left_comm,
    (commute_dividedPower_dividedPower hws.symm e C).left_comm,
    (commute_dividedPower_dividedPower hwv.symm d C).left_comm,
    (commute_dividedPower_dividedPower hvs.symm e D).left_comm,
    ← mul_assoc (dividedPower c w), hmove]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [(commute_dividedPower_dividedPower hws.symm t (c - t)).left_comm,
    (commute_dividedPower_dividedPower hws.symm t C).left_comm,
    (commute_dividedPower_dividedPower hvs.symm t d).left_comm,
    (commute_dividedPower_dividedPower hvs.symm t D).left_comm]
  rw [← mul_assoc (dividedPower b z), mul_dividedPower,
    ← mul_assoc (dividedPower (c - t) w), mul_dividedPower,
    ← mul_assoc (dividedPower d v), mul_dividedPower,
    ← mul_assoc (dividedPower t s), mul_dividedPower]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [← mul_assoc (dividedPower (t + e) s), mul_dividedPower]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  ac_rfl

-- After crossing z and w, collect the two strings of divided powers by commutation.
private theorem insert_tail (hxv : Commute x v) (hxs : Commute x s)
    (hwv : Commute w v) (hws : Commute w s) (hvs : Commute v s)
    (i j k l r n d e f : ℕ) :
    dividedPower i w * dividedPower j v * dividedPower k s *
        (dividedPower l w * dividedPower r v * dividedPower n x) *
        dividedPower d v * dividedPower e s * dividedPower f x =
      (Nat.choose (i + l) i * Nat.choose (j + r) j * Nat.choose (j + r + d) (j + r) *
        Nat.choose (k + e) k * Nat.choose (n + f) n) •
      (dividedPower (i + l) w * dividedPower (j + r + d) v *
        dividedPower (k + e) s * dividedPower (n + f) x) := by
  simp only [mul_assoc]
  rw [(commute_dividedPower_dividedPower hws.symm k l).left_comm,
    (commute_dividedPower_dividedPower hwv.symm j l).left_comm,
    (commute_dividedPower_dividedPower hvs.symm k r).left_comm,
    (commute_dividedPower_dividedPower hxv n d).left_comm,
    (commute_dividedPower_dividedPower hvs.symm k d).left_comm,
    (commute_dividedPower_dividedPower hxs n e).left_comm]
  rw [← mul_assoc (dividedPower i w), mul_dividedPower,
    ← mul_assoc (dividedPower j v), mul_dividedPower]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [← mul_assoc (dividedPower (j + r) v), mul_dividedPower,
    ← mul_assoc (dividedPower k s), mul_dividedPower,
    mul_dividedPower n f]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
  congr 1
  ac_rfl

/-- **Integral insertion of a short simple-root divided power in type G₂.**
The indices `p`, `q`, `r`, and `t` record, respectively, the crossings of `x` with `y`,
of the residual `x` with `z`, of the residual `x` with `w`, and of the released `w`
with the remaining `z`. The local letters `N, B, K, C, D, E, F` are residual exponents.
Every coefficient is a natural number. The only explicit commutations are those of
`x` with `v` and of `y` with `z`. -/
theorem dividedPower_mul_orderedMonomial
    (hxy : x * y = y * x + z) (hxz : x * z = z * x + 2 • w)
    (hxw : x * w = w * x + 3 • v) (hwz : w * z = z * w + 3 • s)
    (hxv : Commute x v) (hyz : Commute y z) (n a b c d e f : ℕ) :
    dividedPower n x * orderedMonomial x y z w v s a b c d e f =
      ∑ p ∈ chainG2Index n a,
        let N := n - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2
        ∑ q ∈ g2ShortPairIndex N b,
          let B := b - q.1 - q.2.1 - 2 * q.2.2
          let K := N - q.1 - 2 * q.2.1 - q.2.2
          ∑ r ∈ range (min K c + 1),
            let C := q.1 + (c - r)
            let D := q.2.1 + r + d
            let E := q.2.2 + e
            let F := K - r + f
            ∑ t ∈ range (min p.2.1 B + 1),
              (2 ^ q.1 * 3 ^ (q.2.1 + q.2.2) * 3 ^ r *
                Nat.choose C q.1 * Nat.choose (q.2.1 + r) q.2.1 *
                Nat.choose D (q.2.1 + r) * Nat.choose E q.2.2 * Nat.choose F (K - r) *
                (3 ^ t * Nat.choose (p.1 + (B - t)) p.1 *
                  Nat.choose (p.2.1 - t + C) (p.2.1 - t) *
                  Nat.choose (p.2.2.1 + D) p.2.2.1 * Nat.choose (t + p.2.2.2) t *
                  Nat.choose (t + p.2.2.2 + E) (t + p.2.2.2))) •
              orderedMonomial x y z w v s (a - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2)
                (p.1 + (B - t)) (p.2.1 - t + C) (p.2.2.1 + D) (t + p.2.2.2 + E) F := by
  classical
  -- The rational action supplies subtraction for the Jacobi identity.
  let : Ring A := Algebra.semiringToRing ℚ
  obtain ⟨hxs, _, _, hzv, hzs, hwv, hws, hvs⟩ :=
    commute_of_g2_root_string hxy hxz hxw hwz hxv hyz
      (.nat_of_hasUniqueDiv two_ne_zero) (.nat_of_hasUniqueDiv three_ne_zero)
  simp only [orderedMonomial_def]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    dividedPower_mul_dividedPower_of_commutator_eq_three_nsmul
      hxy hxz hxw hwz hxv hxs hyz hwv hzs hws hvs]
  simp only [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  -- Cross z and w with the residual x, then collect the resulting tail.
  let N := n - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2
  simp only [mul_assoc]
  rw [← mul_assoc (dividedPower N x),
    dividedPower_mul_dividedPower_of_g2_short_pair hxz hxw hwz hxv hxs hzs]
  simp only [sum_mul, smul_mul_assoc, mul_sum, mul_smul_comm]
  refine sum_congr rfl fun q _ => ?_
  let K := N - q.1 - 2 * q.2.1 - q.2.2
  simp only [mul_assoc]
  rw [← mul_assoc (dividedPower K x),
    dividedPower_mul_dividedPower_of_commutator_eq_nsmul hxw hxv hwv]
  simp only [sum_mul, smul_mul_assoc, mul_sum, mul_smul_comm, Finset.smul_sum]
  refine sum_congr rfl fun r _ => ?_
  have htail := insert_tail hxv hxs hwv hws hvs q.1 q.2.1 q.2.2 (c - r) r (K - r) d e f
  simp only [mul_assoc] at htail ⊢
  rw [htail]
  simp only [mul_smul_comm]
  -- The remaining noncommuting w/z crossing accounts for the fourth summation.
  have hcollect := collect_tails (x := x) hzv hzs hwv hws hvs
    p.1 p.2.1 p.2.2.1 p.2.2.2 (b - q.1 - q.2.1 - 2 * q.2.2)
    (q.1 + (c - r)) (q.2.1 + r + d) (q.2.2 + e) (K - r + f)
    (dividedPower_mul_dividedPower_of_commutator_eq_nsmul hwz hws hzs _ _)
  simp only [mul_assoc] at hcollect
  rw [hcollect]
  simp only [mul_sum, Finset.smul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_smul_comm, smul_smul, mul_assoc, K, N]

end TauCeti.Associative.G2
