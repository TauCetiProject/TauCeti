/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.RingTheory.FormalGroup.LubinTate.Interpolation
import TauCeti.Algebra.Polynomial.IterateComp
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.FormalGroup.LubinTate.DivisionField

/-!
# The cyclotomic Lubin–Tate polynomial over `ℤ_[p]`

The polynomial `(X + 1) ^ p - 1` is a Lubin–Tate polynomial for the uniformizer `p` of `ℤ_[p]`. Its
`m`-th iterate is `(X + 1) ^ p ^ m - 1`
(`Polynomial.iterate_comp_X_add_one_pow_sub_one`), so its torsion points are the `ζ - 1` for the
roots of unity `ζ` of `p`-power order.

## Main results

* `TauCeti.isLubinTatePolynomial_X_add_one_pow_prime_sub_one`: `(X + 1) ^ p - 1` is a Lubin–Tate
  polynomial for `p` over `ℤ_[p]`.
* `TauCeti.hasEnoughRootsOfUnity_of_splits_map_iterate_X_add_one_pow_sub_one`: a domain containing
  `ℤ_[p]` over which its `m`-th iterate splits contains a primitive `p ^ m`-th root of unity. The
  converse is `IsPrimitiveRoot.splits_map_iterate_X_add_one_pow_sub_one`.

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

/-- A domain containing `ℤ_[p]` over which the `m`-th iterate of `(X + 1) ^ p - 1` splits has
enough roots of unity of order `p ^ m`. -/
theorem hasEnoughRootsOfUnity_of_splits_map_iterate_X_add_one_pow_sub_one {L : Type*} [CommRing L]
    [IsDomain L] [Algebra ℤ_[p] L] [FaithfulSMul ℤ_[p] L] {m : ℕ}
    (hL : ((((X + 1) ^ p - 1 : ℤ_[p][X]).comp^[m] X).map (algebraMap ℤ_[p] L)).Splits) :
    HasEnoughRootsOfUnity L (p ^ m) := by
  refine ⟨?_, rootsOfUnity.isCyclic _ _⟩
  obtain _ | m := m
  · exact ⟨1, by simp⟩
  have hf := isLubinTatePolynomial_X_add_one_pow_prime_sub_one p
  obtain ⟨t, ht, ht'⟩ :=
    hf.exists_aeval_iterate_succ_eq_zero_and_ne_zero PadicInt.irreducible_p hL
  simp only [iterate_comp_X_add_one_pow_sub_one, map_sub, map_pow, map_add, aeval_X, map_one,
    sub_eq_zero, ne_eq] at ht ht'
  exact ⟨t + 1, orderOf_eq_prime_pow ht' ht ▸ IsPrimitiveRoot.orderOf _⟩

end TauCeti
