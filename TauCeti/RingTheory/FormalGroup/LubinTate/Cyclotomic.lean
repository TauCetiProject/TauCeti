/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.FormalGroup.LubinTate.Interpolation
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.FormalGroup.LubinTate.Polynomial

/-!
# The cyclotomic Lubin–Tate polynomial over `ℤ_[p]`

The polynomial `(X + 1) ^ p - 1` is a Lubin–Tate polynomial for the uniformizer `p` of `ℤ_[p]`. Its
`m`-th iterate is `(X + 1) ^ p ^ m - 1`
(`Polynomial.iterate_comp_X_add_one_pow_sub_one`), so its torsion points are the `ζ - 1` for the
roots of unity `ζ` of `p`-power order.

## Main results

* `TauCeti.isLubinTatePolynomial_X_add_one_pow_prime_sub_one`: `(X + 1) ^ p - 1` is a Lubin–Tate
  polynomial for `p` over `ℤ_[p]`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- `(X + 1) ^ p - 1` is a Lubin–Tate polynomial for the uniformizer `p` of `ℤ_[p]`. -/
theorem isLubinTatePolynomial_X_add_one_pow_prime_sub_one :
    IsLubinTatePolynomial (p : ℤ_[p]) (Nat.card (ResidueField ℤ_[p])) ((X + 1) ^ p - 1) := by
  rw [PadicInt.card_residueField]
  simpa using isLubinTatePolynomial_X_add_one_pow_sub_one (O := ℤ_[p]) Fact.out
    ((mem_maximalIdeal _).mpr PadicInt.irreducible_p.not_isUnit) 1

end TauCeti
