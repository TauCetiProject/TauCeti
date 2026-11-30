/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Identities
public import TauCeti.RingTheory.WittVector.Big.NonUnital.Teichmuller

/-!
# Identities between Frobenius and Verschiebung on nonunital big Witt rings

This file proves the nonunital counterparts of the Frobenius–Verschiebung and projection identities
from `TauCeti.RingTheory.WittVector.Big.Identities` on `NonUnitalBigWittVector S R` for any
nonunital commutative ring `R`.

All identities are deduced from the unital identities via the injective nonunital ring
homomorphism `TauCeti.NonUnitalBigWittVector.toBigWitt` into the big Witt ring of the integral
unitization `Unitization ℤ R`.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1, Lemmas 1.3–1.5.
* F. Wagner, *q-Witt vectors and q-Hodge complexes*, §2.6,
  <https://arxiv.org/abs/2410.23078v5>.
-/

public section

noncomputable section

namespace TauCeti.NonUnitalBigWittVector

open BigWitt

variable {S : TruncationSet} {R : Type*} [NonUnitalCommRing R]

/-! ### Composition of Frobenius and Verschiebung -/

/-- Composing Frobenius and Verschiebung of the same index multiplies by that index:
`F_n (V_n x) = n • x`. -/
@[simp]
theorem frobenius_verschiebung (n : ℕ) (x : NonUnitalBigWittVector (S / n) R) :
    frobenius n (verschiebung n x) = n • x := by
  apply toBigWitt_injective
  simp only [toBigWitt_frobenius, toBigWitt_verschiebung, map_nsmul,
    BigWittVector.frobenius_verschiebung]

/-- **Frobenius–Verschiebung gcd interchange** on nonunital big Witt vectors: for `c = a.gcd b`,
`F_a (V_b x) = c • V_{b/c} (F_{a/c} x)`. -/
theorem frobenius_verschiebung_gcd (a b : ℕ) (x : NonUnitalBigWittVector (S / b) R) :
    frobenius a (verschiebung b x) =
      (a.gcd b) • verschiebung (b / a.gcd b)
        (restrict (TruncationSet.div_div_div_gcd_comm S a b).le (frobenius (a / a.gcd b) x)) := by
  apply toBigWitt_injective
  simp only [toBigWitt_frobenius, toBigWitt_verschiebung, map_nsmul, toBigWitt_restrict,
    BigWittVector.frobenius_verschiebung_gcd]

/-- Coprime Frobenius and Verschiebung commute up to identifying their shifted truncation sets:
`F_a (V_b x) = V_b (F_a x)`. -/
theorem frobenius_verschiebung_of_coprime {a b : ℕ} (hab : a.Coprime b)
    (x : NonUnitalBigWittVector (S / b) R) :
    frobenius a (verschiebung b x) =
      verschiebung b (restrict (TruncationSet.div_right_comm S a b).le (frobenius a x)) := by
  apply toBigWitt_injective
  simp only [toBigWitt_frobenius, toBigWitt_verschiebung, toBigWitt_restrict,
    BigWittVector.frobenius_verschiebung_of_coprime hab]

/-! ### The projection formula -/

/-- **The projection formula** on nonunital big Witt vectors:
`x * V_n y = V_n (F_n x * y)`. -/
theorem mul_verschiebung (n : ℕ) (x : NonUnitalBigWittVector S R)
    (y : NonUnitalBigWittVector (S / n) R) :
    x * verschiebung n y = verschiebung n (frobenius n x * y) := by
  apply toBigWitt_injective
  simp only [map_mul, toBigWitt_verschiebung, toBigWitt_frobenius]
  exact BigWittVector.mul_verschiebung (R := Unitization ℤ R) n (toBigWitt x) (toBigWitt y)

/-- The symmetric form of the projection formula on nonunital big Witt vectors:
`V_n x * y = V_n (x * F_n y)`. -/
theorem verschiebung_mul (n : ℕ) (x : NonUnitalBigWittVector (S / n) R)
    (y : NonUnitalBigWittVector S R) :
    verschiebung n x * y = verschiebung n (x * frobenius n y) := by
  rw [mul_comm, mul_verschiebung, mul_comm]

/-! ### Products and iterates of Verschiebung and Teichmüller elements -/

/-- Multiplying two Verschiebung images of the same index gives `n • V_n (x * y)`. -/
theorem verschiebung_mul_verschiebung (n : ℕ) (x y : NonUnitalBigWittVector (S / n) R) :
    verschiebung n x * verschiebung n y = n • verschiebung n (x * y) := by
  rw [mul_verschiebung, frobenius_verschiebung, smul_mul_assoc, map_nsmul]

/-- Multiplying two Verschiebung images of arbitrary indices `a` and `b` gives
`(a.gcd b) • V_{a.lcm b} (F_{b / a.gcd b} x * F_{a / a.gcd b} y)`. -/
theorem verschiebung_mul_verschiebung_gcd (a b : ℕ)
    (x : NonUnitalBigWittVector (S / a) R) (y : NonUnitalBigWittVector (S / b) R) :
    verschiebung a x * verschiebung b y =
      (a.gcd b) • verschiebung (a.lcm b)
        (restrict (TruncationSet.div_div_div_gcd S a b).ge (frobenius (b / a.gcd b) x) *
          restrict (TruncationSet.div_div_div_gcd_right S a b).ge (frobenius (a / a.gcd b) y)) := by
  apply toBigWitt_injective
  simp only [map_mul, toBigWitt_verschiebung, map_nsmul, toBigWitt_restrict, toBigWitt_frobenius,
    BigWittVector.verschiebung_mul_verschiebung_gcd]

/-- Multiplying two Verschiebung images of coprime indices gives
`V_{a * b} (F_b x * F_a y)`. -/
theorem verschiebung_mul_verschiebung_of_coprime {a b : ℕ} (hab : a.Coprime b)
    (x : NonUnitalBigWittVector (S / a) R) (y : NonUnitalBigWittVector (S / b) R) :
    verschiebung a x * verschiebung b y =
      verschiebung (a * b)
        (restrict (TruncationSet.div_div S a b).ge (frobenius b x) *
          restrict (by rw [TruncationSet.div_div, mul_comm]) (frobenius a y)) := by
  apply toBigWitt_injective
  simp only [map_mul, toBigWitt_verschiebung, toBigWitt_restrict, toBigWitt_frobenius,
    BigWittVector.verschiebung_mul_verschiebung_of_coprime hab]

/-- Repeated multiplication of a Verschiebung image satisfies
`(· * V_n x)^[k] (V_n x) = n ^ k • V_n ((· * x)^[k] x)`. -/
theorem verschiebung_iterate_mul (n : ℕ) (x : NonUnitalBigWittVector (S / n) R) :
    ∀ k : ℕ, (· * verschiebung n x)^[k] (verschiebung n x) =
      n ^ k • verschiebung n ((· * x)^[k] x)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', verschiebung_iterate_mul n x k, smul_mul_assoc,
      verschiebung_mul_verschiebung, ← Function.iterate_succ_apply' (· * x) k x,
      ← mul_smul, ← Nat.pow_succ]

/-- Multiplying a Teichmüller representative by a positive-index Verschiebung image pushes the
corresponding power inside: `τ(r) * V_{n+1} y = V_{n+1} (τ(r^(n+1)) * y)`. -/
theorem teichmuller_mul_verschiebung (n : ℕ) (r : R)
    (y : NonUnitalBigWittVector (S / (n + 1)) R) :
    teichmuller S r * verschiebung (n + 1) y =
      verschiebung (n + 1) (teichmuller (S / (n + 1)) ((· * r)^[n] r) * y) := by
  rw [mul_verschiebung, frobenius_teichmuller]

/-- Multiplying a positive-index Verschiebung image by a Teichmüller representative pushes the
corresponding power inside: `V_{n+1} x * τ(r) = V_{n+1} (x * τ(r^(n+1)))`. -/
theorem verschiebung_mul_teichmuller (n : ℕ) (x : NonUnitalBigWittVector (S / (n + 1)) R)
    (r : R) :
    verschiebung (n + 1) x * teichmuller S r =
      verschiebung (n + 1) (x * teichmuller (S / (n + 1)) ((· * r)^[n] r)) := by
  rw [verschiebung_mul, frobenius_teichmuller]

end TauCeti.NonUnitalBigWittVector
