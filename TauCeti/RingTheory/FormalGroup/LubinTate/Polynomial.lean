/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import TauCeti.RingTheory.FormalGroup.LubinTate.Interpolation
public import TauCeti.RingTheory.FormalGroup.LubinTate.PrimitiveDivisionPolynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Polynomial.IterateComp
import TauCeti.RingTheory.Polynomial.Distinguished

/-!
# Transport and iterates of Lubin–Tate polynomials

Let `f` be a Lubin–Tate polynomial for `π` and `q` over a local ring `O`
(`TauCeti.IsLubinTatePolynomial`): monic, with zero constant coefficient, linear coefficient `π`
and reduction `X ^ q`. Its `m`-th iterate `f^{∘m}` is monic of degree `q ^ m`, reduces to
`X ^ q ^ m` and is distinguished at the maximal ideal. The roots of `f^{∘k}` are roots of every
higher iterate, and in particular every iterate vanishes at `0`. The binomial `X ^ q + π X` is
a Lubin–Tate polynomial when `π` lies in the maximal ideal and `q ≥ 2`.

## Main results

* `TauCeti.isLubinTatePolynomial_uniformizerPolynomial`: `X ^ q + π X` is a Lubin–Tate
  polynomial.
* `TauCeti.IsLubinTatePolynomial.map_equiv`: a ring equivalence transports the Lubin–Tate
  condition, using the induced map on residue fields.
* `TauCeti.IsLubinTatePolynomial.isMonicOfDegree_iterate`: `f^{∘m}` is monic of degree `q ^ m`.
* `TauCeti.IsLubinTatePolynomial.map_residue_iterate`: `f^{∘m}` reduces to `X ^ q ^ m`.
* `TauCeti.IsLubinTatePolynomial.aeval_iterate_eq_zero_of_le`: a root of `f^{∘k}` is a root of
  `f^{∘n}` for `k ≤ n`.
* `TauCeti.IsLubinTatePolynomial.isDistinguishedAt_iterate`: `f^{∘m}` is distinguished at the
  maximal ideal.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §1.
-/

public section

open Polynomial IsLocalRing

namespace TauCeti

/-- The binomial `X ^ q + π X` is a Lubin–Tate polynomial for `π` when `π` lies in the maximal
ideal and `q ≥ 2`. -/
theorem isLubinTatePolynomial_uniformizerPolynomial {O : Type*} [CommRing O] [IsLocalRing O]
    {π : O} (hπ : π ∈ maximalIdeal O) {q : ℕ} (hq : 2 ≤ q) :
    IsLubinTatePolynomial π q (LubinTate.uniformizerPolynomial π q) where
  monic := by
    simpa using (LubinTate.isMonicOfDegree_iterate_comp_uniformizerPolynomial π q 1 hq).monic
  isLubinTateSeries := by
    rw [LubinTate.coe_uniformizerPolynomial]
    exact isLubinTateSeries_C_mul_X_add_X_pow hπ hq

namespace IsLubinTatePolynomial

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {q : ℕ} {f : O[X]}
  {B : Type*} [CommRing B] [Algebra O B]

/-- Mapping the coefficients of a Lubin–Tate polynomial along a local ring homomorphism `e` that
sends `π` to `π′` preserves the Lubin–Tate condition with the same exponent `q`. -/
theorem map_equiv (hf : IsLubinTatePolynomial π q f) {O' : Type*} [CommRing O']
    [IsLocalRing O'] (e : O →+* O') [IsLocalHom e] {π' : O'} (hπ : e π = π') :
    IsLubinTatePolynomial π' q (f.map (e : O →+* O')) := by
  have h₀ : (f.map (e : O →+* O')).coeff 0 = 0 := by
    rw [Polynomial.coeff_map, hf.coeff_zero, map_zero]
  have h₁ : (f.map (e : O →+* O')).coeff 1 = π' := by
    rw [Polynomial.coeff_map, hf.coeff_one]
    exact hπ
  have hred : (f.map (e : O →+* O')).map (residue O') = X ^ q := by
    calc
      (f.map (e : O →+* O')).map (residue O') =
          (f.map (residue O)).map (ResidueField.map (e : O →+* O')) := by
        simp only [Polynomial.map_map, ResidueField.map_comp_residue]
      _ = X ^ q := by rw [hf.map_residue, Polynomial.map_pow, Polynomial.map_X]
  exact of_coeff (hf.monic.map (e : O →+* O')) h₀ h₁ hred

/-- The `m`-th iterate of a Lubin–Tate polynomial of degree `q` is monic of degree `q ^ m`. -/
theorem isMonicOfDegree_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    (f.comp^[m] X).IsMonicOfDegree (q ^ m) :=
  IsMonicOfDegree.iterate_comp ⟨hf.natDegree_eq, hf.monic⟩ m

/-- The `m`-th iterate of a Lubin–Tate polynomial reduces to `X ^ q ^ m`. -/
theorem map_residue_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    (f.comp^[m] X).map (residue O) = X ^ q ^ m := by
  rw [map_iterate_comp, hf.map_residue, map_X, iterate_comp_X_pow]

/-- A root of an iterate of a Lubin–Tate polynomial is a root of every higher iterate. -/
theorem aeval_iterate_eq_zero_of_le (hf : IsLubinTatePolynomial π q f) {k n : ℕ} (hkn : k ≤ n)
    {t : B} (ht : aeval t (f.comp^[k] X) = 0) : aeval t (f.comp^[n] X) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  rw [Function.iterate_add_apply, aeval_def, iterate_comp_eval₂, ← aeval_def, ht]
  exact Function.iterate_fixed (by simp [eval₂_at_zero, hf.coeff_zero]) j

/-- The iterates of a Lubin–Tate polynomial vanish at `0`. -/
theorem aeval_zero_iterate (hf : IsLubinTatePolynomial π q f) (n : ℕ) :
    aeval (0 : B) (f.comp^[n] X) = 0 :=
  hf.aeval_iterate_eq_zero_of_le n.zero_le (aeval_X 0)

/-- A Lubin–Tate polynomial for a nonunit has degree at least `2`. -/
theorem two_le (hπ : ¬IsUnit π) (hf : IsLubinTatePolynomial π q f) : 2 ≤ q := by
  have hq := hf.isLubinTateSeries.exponent_ne_zero
  by_contra h
  obtain rfl : q = 1 := by omega
  apply hπ
  rw [← hf.coeff_one, ← hf.natDegree_eq, coeff_natDegree, hf.monic.leadingCoeff]
  exact isUnit_one

/-- The iterates of a Lubin–Tate polynomial are distinguished at the maximal ideal. -/
theorem isDistinguishedAt_iterate (hf : IsLubinTatePolynomial π q f) (m : ℕ) :
    Polynomial.IsDistinguishedAt (f.comp^[m] X) (maximalIdeal O) :=
  .of_monic_of_map_residue_eq_X_pow (hf.isMonicOfDegree_iterate m).monic
    (by rw [hf.map_residue_iterate, (hf.isMonicOfDegree_iterate m).natDegree_eq])

end IsLubinTatePolynomial

end TauCeti
