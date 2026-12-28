/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Basic
import TauCeti.Algebra.Polynomial.IterateComp
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.FormalGroup.LubinTate.Cyclotomic
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Lubin–Tate character for `ℚ_p` and `p` is the cyclotomic character

The polynomial `(X + 1) ^ p - 1` is a Lubin–Tate polynomial for the uniformizer `p` of `ℤ_[p]`. Its
`m`-th iterate is `(X + 1) ^ p ^ m - 1`, so its torsion points are the `ζ - 1` for the roots of
unity `ζ` of `p`-power order, and `[n](X) = (X + 1) ^ n - 1` for a natural number `n`. An
automorphism `σ` therefore acts on the torsion points as `[a]` exactly when it raises roots of
unity of `p`-power order to the power `a`, which is the defining property of the `p`-adic
cyclotomic character. Since the Lubin–Tate character depends only on the uniformizer, it is the
cyclotomic character for every Lubin–Tate polynomial for `p` over `ℤ_[p]`.

## Main results

* `TauCeti.IsLubinTatePolynomial.character_eq_cyclotomicCharacter`: the Lubin–Tate character for
  `p` over `ℤ_[p]` is the `p`-adic cyclotomic character.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti

namespace IsLubinTatePolynomial

variable {p : ℕ} [Fact p.Prime]

/-- **The Lubin–Tate character for `p` over `ℤ_[p]` is the `p`-adic cyclotomic character**, for
every Lubin–Tate polynomial `f` for `p`; in particular for `f = (X + 1) ^ p - 1`. -/
theorem character_eq_cyclotomicCharacter {K L : Type*} [CommRing K] [CommRing L] [IsDomain L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L] [Algebra K L] [IsScalarTower ℤ_[p] K L]
    [FaithfulSMul ℤ_[p] L] {f : ℤ_[p][X]}
    (hf : IsLubinTatePolynomial (p : ℤ_[p]) (Nat.card (ResidueField ℤ_[p])) f)
    (hL : ∀ m, ((f.comp^[m] X).map (algebraMap ℤ_[p] L)).Splits) (σ : Gal(L/K)) :
    character K PadicInt.irreducible_p hf hL σ = cyclotomicCharacter L p σ.toRingEquiv := by
  have hg := isLubinTatePolynomial_X_add_one_pow_prime_sub_one p
  have hL' m := splits_map_iterate_of_splits PadicInt.irreducible_p hf hg (hL m)
  have (i : ℕ) : HasEnoughRootsOfUnity L (p ^ i) :=
    have : NeZero ((p ^ i : ℕ) : L) :=
      .nat_of_injective (FaithfulSMul.algebraMap_injective ℤ_[p] L)
    hasEnoughRootsOfUnity_of_splits_map_iterate_X_add_one_pow_sub_one (hL' i)
  rw [character_eq_character PadicInt.irreducible_p hf hL hg hL', Units.ext_iff,
    coe_character_eq_iff]
  intro m s hs
  -- Modulo `p ^ m` the cyclotomic character of `σ` is a natural number `n`, and `[n]` sends
  -- `s = ζ - 1` to `ζ ^ n - 1`.
  set χ : ℤ_[p] := (cyclotomicCharacter L p σ.toRingEquiv : ℤ_[p])
  have hn : χ - ((χ.toZModPow m).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ m} := by
    rw [PadicInt.val_toZModPow_eq_appr]
    exact PadicInt.appr_spec m χ
  have hs' : (s + 1) ^ p ^ m = 1 := by
    simpa [sub_eq_zero] using hs
  rw [aevalRoot_formalModule_act_eq_of_sub_mem PadicInt.irreducible_p hg hs hn,
    IsLubinTateSeries.formalModule_act_natCast_of_X_add_one_pow_sub_one,
    IsDistinguishedAt.aevalRoot_coe]
  have hσ := cyclotomicCharacter.spec p σ.toRingEquiv (s + 1) hs'
  simp only [map_sub, map_pow, map_add, aeval_X, map_one] at hσ ⊢
  rw [← hσ]
  simp

end IsLubinTatePolynomial

end TauCeti
