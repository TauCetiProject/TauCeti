/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.NumberTheory.Padics.RingHoms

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

* `TauCeti.isLubinTatePolynomial_X_add_one_pow_prime_sub_one`: `(X + 1) ^ p - 1` is a Lubin–Tate
  polynomial for `p` over `ℤ_[p]`.
* `TauCeti.splits_map_iterate_X_add_one_pow_sub_one`: its iterates split over a field containing
  all roots of unity of `p`-power order;
  `TauCeti.hasEnoughRootsOfUnity_of_splits_map_iterate_X_add_one_pow_sub_one` is the converse.
* `TauCeti.IsLubinTateSeries.formalModule_act_natCast_of_X_add_one_pow_sub_one`: multiplication by
  `n` on its formal module is `(X + 1) ^ n - 1`.
* `TauCeti.IsLubinTatePolynomial.character_eq_cyclotomicCharacter`: the Lubin–Tate character for
  `p` over `ℤ_[p]` is the `p`-adic cyclotomic character.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti

/-- Multiplication by a natural number `n` on the Lubin–Tate module of `(X + 1) ^ k - 1` is
`(X + 1) ^ n - 1`, for every `k` for which `(X + 1) ^ k - 1` is a Lubin–Tate series. -/
theorem IsLubinTateSeries.formalModule_act_natCast_of_X_add_one_pow_sub_one {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {π : O} {k : ℕ} (hπ : Irreducible π)
    (hf : IsLubinTateSeries π (Nat.card (ResidueField O))
      (((X + 1) ^ k - 1 : O[X]) : PowerSeries O)) (n : ℕ) :
    ((hf.formalModule hπ).act (n : O)).toPowerSeries =
      (((X + 1) ^ n - 1 : O[X]) : PowerSeries O) := by
  have h₀ (j : ℕ) : (((X + 1) ^ j - 1 : O[X]) : PowerSeries O).constantCoeff = 0 := by
    simp
  refine (hf.formalModule_act_eq_iff hπ _ _).mpr ⟨h₀ n, ?_, ?_⟩
  · rw [coeff_coe, coeff_sub, coeff_X_add_one_pow]
    simp [Polynomial.coeff_one]
  · -- Both composites are `(X + 1) ^ (k * n) - 1`.
    rw [PowerSeries.subst_coe (.of_constantCoeff_zero' (h₀ n)),
      PowerSeries.subst_coe (.of_constantCoeff_zero' (h₀ k))]
    simp [← pow_mul, mul_comm]

variable (p : ℕ) [Fact p.Prime]

/-- `(X + 1) ^ p - 1` is a Lubin–Tate polynomial for the uniformizer `p` of `ℤ_[p]`. -/
theorem isLubinTatePolynomial_X_add_one_pow_prime_sub_one :
    IsLubinTatePolynomial (p : ℤ_[p]) (Nat.card (ResidueField ℤ_[p])) ((X + 1) ^ p - 1) := by
  rw [PadicInt.card_residueField]
  simpa using isLubinTatePolynomial_X_add_one_pow_sub_one (O := ℤ_[p]) Fact.out
    ((mem_maximalIdeal _).mpr PadicInt.irreducible_p.not_isUnit) 1

omit [Fact p.Prime] in
/-- The iterates of `(X + 1) ^ p - 1` split over a field containing all roots of unity of
`p`-power order. -/
theorem splits_map_iterate_X_add_one_pow_sub_one (R L : Type*) [CommRing R] [Field L] [Algebra R L]
    [∀ i, HasEnoughRootsOfUnity L (p ^ i)] (m : ℕ) :
    ((((X + 1) ^ p - 1 : R[X]).comp^[m] X).map (algebraMap R L)).Splits := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p ^ m)
  rw [iterate_comp_X_add_one_pow_sub_one]
  simpa using (X_pow_sub_one_splits hζ).comp_X_add_C 1

/-- Conversely, a domain containing `ℤ_[p]` over which the iterates of `(X + 1) ^ p - 1` split
contains all roots of unity of `p`-power order. -/
theorem hasEnoughRootsOfUnity_of_splits_map_iterate_X_add_one_pow_sub_one {L : Type*} [CommRing L]
    [IsDomain L] [Algebra ℤ_[p] L] [FaithfulSMul ℤ_[p] L]
    (hL : ∀ m, ((((X + 1) ^ p - 1 : ℤ_[p][X]).comp^[m] X).map (algebraMap ℤ_[p] L)).Splits)
    (i : ℕ) : HasEnoughRootsOfUnity L (p ^ i) := by
  refine ⟨?_, rootsOfUnity.isCyclic _ _⟩
  obtain _ | i := i
  · exact ⟨1, by simp⟩
  have hf := isLubinTatePolynomial_X_add_one_pow_prime_sub_one p
  obtain ⟨t, ht, ht'⟩ :=
    hf.exists_aeval_iterate_succ_eq_zero_and_ne_zero PadicInt.irreducible_p (hL (i + 1))
  simp only [iterate_comp_X_add_one_pow_sub_one, map_sub, map_pow, map_add, aeval_X, map_one,
    sub_eq_zero, ne_eq] at ht ht'
  exact ⟨t + 1, orderOf_eq_prime_pow ht' ht ▸ IsPrimitiveRoot.orderOf _⟩

namespace IsLubinTatePolynomial

variable {p}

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
  have := hasEnoughRootsOfUnity_of_splits_map_iterate_X_add_one_pow_sub_one p hL'
  rw [character_eq_character PadicInt.irreducible_p hf hL hg hL', Units.ext_iff,
    coe_character_eq_iff]
  intro m s hs
  -- Modulo `p ^ m` the cyclotomic character of `σ` is a natural number `n`, and `[n]` sends
  -- `s = ζ - 1` to `ζ ^ n - 1`.
  set χ : ℤ_[p] := (cyclotomicCharacter L p σ.toRingEquiv : ℤ_[p])
  have hn : χ - ((χ.toZModPow m).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ m} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      sub_self]
  have hs' : (s + 1) ^ p ^ m = 1 := by
    simpa [iterate_comp_X_add_one_pow_sub_one, sub_eq_zero] using hs
  rw [aevalRoot_formalModule_act_eq_of_sub_mem PadicInt.irreducible_p hg hs hn,
    IsLubinTateSeries.formalModule_act_natCast_of_X_add_one_pow_sub_one,
    IsDistinguishedAt.aevalRoot_coe]
  have hσ := cyclotomicCharacter.spec p σ.toRingEquiv (s + 1) hs'
  simp only [map_sub, map_pow, map_add, aeval_X, map_one] at hσ ⊢
  rw [← hσ]
  simp

end IsLubinTatePolynomial

end TauCeti
