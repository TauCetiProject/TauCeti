/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Iwasawa.LevelCoordinate
public import TauCeti.RingTheory.Polynomial.Cyclotomic.SignedControl.Basic

/-!
# Characters of signed control elements in the Iwasawa algebra

The signed control polynomials are defined in
`TauCeti.RingTheory.Polynomial.Cyclotomic.SignedControl.Basic` in the variable `γ`. Under the
Iwasawa coordinate `γ = 1 + X`, a character of `Γ / Γ_n ≅ ℤ/pⁿ` evaluates their images in `O⟦X⟧`
by substituting its value at a generator for `γ`.

This file connects those polynomial zero-set laws to the level coordinate
`O⟦X⟧ → O[ℤ/pⁿ]`. A character of exact order `p ^ r` kills the plus element exactly when `r` is
even and positive, and kills the minus element exactly when `r = 0` or `r` is odd. In terms of
the conductor exponent, which is `0` for the trivial character and `r + 1` otherwise, these are
the odd and even conductor characters respectively. In particular, the trivial character kills
only the minus element.

## Main results

* `TauCeti.Iwasawa.lift_levelCoordinate_signedControlPlus_eq_zero_iff`: the characters killing
  the plus element through the level coordinate.
* `TauCeti.Iwasawa.lift_levelCoordinate_signedControlMinus_eq_zero_iff`: the characters killing
  the minus element through the level coordinate.

## References

* A. Agboola and B. Howard, *Anticyclotomic Iwasawa theory of CM elliptic curves II*, Math. Res.
  Lett. 12 (2005), 611–621, §5, the definitions on p. 618 and (5.1).
* A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966, §2 and §6.0.2.
-/

public section

open Polynomial

namespace TauCeti.Iwasawa

variable {p : ℕ} [Fact p.Prime] {O L : Type*} [CommRing O] [IsLocalRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (hp : (p : O) ∈ IsLocalRing.maximalIdeal O)
  [CommRing L] [IsDomain L] [Algebra O L] [NeZero (p : L)] {n r : ℕ}
  {χ : Multiplicative (ZMod (p ^ n)) →* L}

/-- A character `χ` through level `n` of exact order `p ^ r` kills the plus signed control
element exactly when `r` is even and positive, that is, when its conductor exponent is odd. -/
theorem lift_levelCoordinate_signedControlPlus_eq_zero_iff
    (hχ : IsPrimitiveRoot (χ (Multiplicative.ofAdd 1)) (p ^ r)) :
    MonoidAlgebra.lift O L _ χ (levelCoordinate hp n
      (((signedControlPlus O p n).comp (X + 1) : Polynomial O) : PowerSeries O)) = 0 ↔
      r ≠ 0 ∧ Even r := by
  have hr : r ≤ n := by
    rw [← Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]
    simpa [← hχ.eq_orderOf] using orderOf_map_dvd χ (Multiplicative.ofAdd 1)
  rw [lift_levelCoordinate_coe, aeval_comp]
  simp only [map_add, aeval_X, map_one, sub_add_cancel]
  simp only [aeval_def, eval₂_eq_eval_map, map_signedControlPlus]
  simpa only [IsRoot.def, hr, and_true] using
    isRoot_signedControlPlus_iff (R := L) p (Fact.out : p.Prime).ne_one hχ n

/-- A character `χ` through level `n` of exact order `p ^ r` kills the minus signed control
element exactly when `r = 0` or `r` is odd, that is, when its conductor exponent is even. -/
theorem lift_levelCoordinate_signedControlMinus_eq_zero_iff
    (hχ : IsPrimitiveRoot (χ (Multiplicative.ofAdd 1)) (p ^ r)) :
    MonoidAlgebra.lift O L _ χ (levelCoordinate hp n
      (((signedControlMinus O p n).comp (X + 1) : Polynomial O) : PowerSeries O)) = 0 ↔
      r = 0 ∨ Odd r := by
  have hr : r ≤ n := by
    rw [← Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]
    simpa [← hχ.eq_orderOf] using orderOf_map_dvd χ (Multiplicative.ofAdd 1)
  rw [lift_levelCoordinate_coe, aeval_comp]
  simp only [map_add, aeval_X, map_one, sub_add_cancel]
  simp only [aeval_def, eval₂_eq_eval_map, map_signedControlMinus]
  simpa only [IsRoot.def, hr, and_true] using
    isRoot_signedControlMinus_iff (R := L) p (Fact.out : p.Prime).ne_one hχ n

end TauCeti.Iwasawa
