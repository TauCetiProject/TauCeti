/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.NonUnital.Frobenius
public import TauCeti.RingTheory.WittVector.Big.NonUnital.Verschiebung

import TauCeti.RingTheory.WittVector.Big.Identities

/-!
# Relations between Frobenius and Verschiebung on nonunital big Witt vectors

Over a nonunital commutative ring, the Frobenius `F_n : W_S(R) → W_{S/n}(R)` and the Verschiebung
`V_n : W_{S/n}(R) → W_S(R)` satisfy the same relations as over a ring with identity:
`F_n V_n = n`, the interchange formula `F_a V_b = c V_{b/c} F_{a/c}` for `c = gcd(a, b)`, and the
projection formula `V_n(F_n(x) y) = x V_n(y)`. They are read off in the big Witt ring of the
integral unitization, which contains the nonunital Witt ring compatibly with both operators.

## Main results

* `TauCeti.NonUnitalBigWittVector.frobenius_verschiebung`: `F_n V_n = n`.
* `TauCeti.NonUnitalBigWittVector.frobenius_verschiebung_gcd`: the interchange formula for
  `F_a V_b`, with the coprime case
  `TauCeti.NonUnitalBigWittVector.frobenius_verschiebung_of_coprime`.
* `TauCeti.NonUnitalBigWittVector.verschiebung_frobenius_mul` and
  `TauCeti.NonUnitalBigWittVector.verschiebung_mul_frobenius`: the projection formula.
* `TauCeti.NonUnitalBigWittVector.verschiebung_mul_verschiebung`: `V_n(x) V_n(y) = n V_n(x y)`.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1, Lemma 1.5.
* F. Wagner, *q-Witt vectors and q-Hodge complexes*, §2.6,
  <https://arxiv.org/abs/2410.23078v5>.
-/

public section

namespace TauCeti.NonUnitalBigWittVector

open BigWitt

variable {S : TruncationSet} {R : Type*} [NonUnitalCommRing R]

/-- The composite `F_n V_n` is multiplication by `n`. -/
@[simp]
theorem frobenius_verschiebung (n : ℕ) (x : NonUnitalBigWittVector (S / n) R) :
    frobenius n (verschiebung n x) = n • x :=
  toBigWitt_injective (by
    rw [toBigWitt_frobenius, toBigWitt_verschiebung, BigWittVector.frobenius_verschiebung,
      map_nsmul, nsmul_eq_mul])

/-- **Interchange of Frobenius and Verschiebung.** For `c = gcd(a, b)`,
`F_a V_b = c V_{b/c} F_{a/c}`. The restriction identifies the target `W_{S/b/(a/c)}(R)` of
`F_{a/c}` with the source `W_{S/a/(b/c)}(R)` of `V_{b/c}`. -/
theorem frobenius_verschiebung_gcd (a b : ℕ) (x : NonUnitalBigWittVector (S / b) R) :
    frobenius a (verschiebung b x) =
      a.gcd b • verschiebung (b / a.gcd b)
        (restrict (TruncationSet.div_div_gcd S a b).le (frobenius (a / a.gcd b) x)) :=
  toBigWitt_injective (by
    rw [toBigWitt_frobenius, toBigWitt_verschiebung, BigWittVector.frobenius_verschiebung_gcd,
      map_nsmul, toBigWitt_verschiebung, toBigWitt_restrict, toBigWitt_frobenius, nsmul_eq_mul])

/-- Frobenius and Verschiebung commute at coprime indices. The restriction identifies the target
`W_{S/b/a}(R)` of `F_a` with the source `W_{S/a/b}(R)` of `V_b`. -/
theorem frobenius_verschiebung_of_coprime {a b : ℕ} (hab : a.Coprime b)
    (x : NonUnitalBigWittVector (S / b) R) :
    frobenius a (verschiebung b x) =
      verschiebung b (restrict (TruncationSet.div_right_comm S a b).le (frobenius a x)) :=
  toBigWitt_injective (by
    rw [toBigWitt_frobenius, toBigWitt_verschiebung,
      BigWittVector.frobenius_verschiebung_of_coprime hab, toBigWitt_verschiebung,
      toBigWitt_restrict, toBigWitt_frobenius])

/-- **The projection formula**, with the Frobenius on the left: `V_n(F_n(x) y) = x V_n(y)`. -/
theorem verschiebung_frobenius_mul (n : ℕ) (x : NonUnitalBigWittVector S R)
    (y : NonUnitalBigWittVector (S / n) R) :
    verschiebung n (frobenius n x * y) = x * verschiebung n y :=
  toBigWitt_injective (by
    rw [toBigWitt_verschiebung, map_mul toBigWitt, map_mul toBigWitt, toBigWitt_frobenius,
      toBigWitt_verschiebung, BigWittVector.verschiebung_frobenius_mul])

/-- **The projection formula**, with the Frobenius on the right: `V_n(x F_n(y)) = V_n(x) y`. -/
theorem verschiebung_mul_frobenius (n : ℕ) (x : NonUnitalBigWittVector (S / n) R)
    (y : NonUnitalBigWittVector S R) :
    verschiebung n (x * frobenius n y) = verschiebung n x * y := by
  rw [mul_comm, verschiebung_frobenius_mul, mul_comm]

/-- The product of two Verschiebungs at the same index: `V_n(x) V_n(y) = n V_n(x y)`. -/
theorem verschiebung_mul_verschiebung (n : ℕ) (x y : NonUnitalBigWittVector (S / n) R) :
    verschiebung n x * verschiebung n y = n • verschiebung n (x * y) := by
  rw [← verschiebung_frobenius_mul, frobenius_verschiebung, smul_mul_assoc, map_nsmul]

end TauCeti.NonUnitalBigWittVector
