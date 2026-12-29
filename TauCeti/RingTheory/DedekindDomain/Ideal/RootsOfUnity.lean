/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Roots of unity modulo an ideal of a Dedekind domain

Let `R` be a Dedekind domain with enough `n`-th roots of unity, and let `P` be a prime ideal of
`R` whose absolute norm `N P` is prime to `n`. Then reduction modulo `P` identifies the `n`-th
roots of unity of `R` with those of the quotient `R ⧸ P`, and in particular `N P ≡ 1 (mod n)`.
By multiplicativity of the absolute norm, `N 𝔞 ≡ 1 (mod n)` holds for every ideal `𝔞` of `R`
whose norm is prime to `n`.

For `R = 𝓞 K` the ring of integers of a number field, this is the input needed to define the
`n`-th power residue symbol at a maximal ideal `P`: an `n`-th root of unity of the residue field,
such as `u ^ ((N P - 1) / n)`, lifts uniquely to `𝓞 K`.

## Main results

* `Ideal.absNorm_modEq_one`: `N 𝔞 ≡ 1 (mod n)` for every ideal `𝔞` whose norm is prime to `n`.
* `Ideal.dvd_absNorm_sub_one`: the same as a divisibility, `n ∣ N P - 1`.
* `Ideal.eq_of_pow_eq_one_of_mk_eq`: two `n`-th roots of unity of `R` congruent modulo a proper
  ideal `P` with `N P` prime to `n` are equal.
* `Ideal.pow_absNorm_sub_one_eq_one`: every unit of `R ⧸ P` (for `P` prime) has order dividing
  `N P - 1`.
* `Ideal.exponent_units_quotient_mul`: the exponent of `(R ⧸ P Q)ˣ`, for distinct maximal ideals
  `P` and `Q`, is the least common multiple of `N P - 1` and `N Q - 1`.
* `Ideal.rootsOfUnityEquivQuot`: reduction modulo a prime `P` with `N P` prime to `n` as an
  isomorphism between the `n`-th roots of unity of `R` and those of `R ⧸ P`.
* `Ideal.pow_absNorm_sub_one_div_mem_rootsOfUnity`: `u ^ ((N P - 1) / n)` is an `n`-th root of
  unity for every unit `u` of `R ⧸ P`.
* `Ideal.absNorm_sub_one_div_ne_zero`: the exponent `(N P - 1) / n` is positive when `1 < N P`.

## References

* S. D. Adhikari, *The early reciprocity laws: from Gauss to Eisenstein*, §4.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 14, §2.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- A natural number prime to the absolute norm of a proper ideal is nonzero in the quotient. -/
private theorem natCast_quotient_ne_zero {P : Ideal R} (hP₁ : P ≠ ⊤) {n : ℕ}
    (hP : (absNorm P).Coprime n) : ((n : ℕ) : R ⧸ P) ≠ 0 := by
  rw [← map_natCast (Ideal.Quotient.mk P), Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact natCast_notMem_of_coprime_absNorm hP₁ hP.symm

/-- **The norm of an ideal prime to `n` is one modulo `n`.** If `R` has enough `n`-th roots of
unity and the absolute norm of the ideal `𝔞` is prime to `n`, then `N 𝔞 ≡ 1 (mod n)`. -/
theorem absNorm_modEq_one {n : ℕ} [HasEnoughRootsOfUnity R n] {𝔞 : Ideal R}
    (h𝔞 : (absNorm 𝔞).Coprime n) : absNorm 𝔞 ≡ 1 [MOD n] := by
  -- Induct on the factorisation of `𝔞` into primes; the norm is multiplicative.
  induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    rw [Ideal.zero_eq_bot, absNorm_bot, Nat.coprime_zero_left] at h𝔞
    rw [h𝔞]
    exact Nat.modEq_one
  | h₂ 𝔞 h => rw [Ideal.isUnit_iff.mp h, absNorm_top]
  | h₃ 𝔞 P _ hP ih =>
    have := Ideal.isPrime_of_prime hP
    rw [map_mul, Nat.coprime_mul_iff_left] at h𝔞
    rw [map_mul]
    obtain h0 | h0 := eq_or_ne (absNorm P) 0
    · rw [h0, Nat.coprime_zero_left] at h𝔞
      rw [h𝔞.1]
      exact Nat.modEq_one
    have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP.ne_zero ‹_›
    let _ := Ideal.Quotient.field P
    have hcard : absNorm P = Nat.card (R ⧸ P) := by
      rw [absNorm_of_ne_bot hP.ne_zero, Submodule.cardQuot_apply]
    have : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (hcard ▸ h0)
    have hn : ((n : ℕ) : R ⧸ P) ≠ 0 := natCast_quotient_ne_zero IsPrime.ne_top' h𝔞.1
    have : NeZero n := ⟨fun h ↦ hn (by simp [h])⟩
    have hdvd : n ∣ absNorm P - 1 := by
      have hinj : Function.Injective ((rootsOfUnity n (R ⧸ P)).subtype.comp
          (restrictRootsOfUnity (Ideal.Quotient.mk P) n)) :=
        Subtype.val_injective.comp
          ((Ideal.Quotient.mk P).restrictRootsOfUnity_injective_of_natCast_ne_zero hn)
      have h := Subgroup.card_dvd_of_injective _ hinj
      rwa [HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_units, ← hcard] at h
    have hP₀ : 1 ≤ absNorm P := Nat.one_le_iff_ne_zero.mpr h0
    simpa using ((Nat.modEq_iff_dvd' hP₀).mpr hdvd).symm.mul (ih h𝔞.2)

/-- **The norm of an ideal prime to `n` is one modulo `n`**, as a divisibility: if `R` has enough
`n`-th roots of unity and the absolute norm of the ideal `P` is prime to `n`, then `n ∣ N P - 1`.
The ideal `P` need not be prime. -/
theorem dvd_absNorm_sub_one {n : ℕ} [HasEnoughRootsOfUnity R n] {P : Ideal R}
    (hP : (absNorm P).Coprime n) : n ∣ absNorm P - 1 :=
  (absNorm_modEq_one hP).symm.dvd'

/-- Two `n`-th roots of unity of `R` that are congruent modulo a proper ideal `P` with `N P` prime
to `n` are equal. -/
theorem eq_of_pow_eq_one_of_mk_eq {n : ℕ} {P : Ideal R} (hP₁ : P ≠ ⊤)
    (hP : (absNorm P).Coprime n) {μ ν : R} (hμ : μ ^ n = 1) (hν : ν ^ n = 1)
    (h : Ideal.Quotient.mk P μ = Ideal.Quotient.mk P ν) : μ = ν :=
  (Ideal.Quotient.mk P).eq_of_pow_eq_one_of_map_eq (natCast_quotient_ne_zero hP₁ hP) hμ hν h

/-- Every unit of the quotient `R ⧸ P` by a prime ideal `P` has order dividing `N P - 1`. -/
theorem pow_absNorm_sub_one_eq_one (P : Ideal R) [P.IsPrime] (u : (R ⧸ P)ˣ) :
    u ^ (absNorm P - 1) = 1 := by
  obtain rfl | hP₀ := eq_or_ne P ⊥
  · simp
  obtain h0 | h0 := eq_or_ne (absNorm P) 0
  · simp [h0]
  have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₀ ‹_›
  let _ := Ideal.Quotient.field P
  have hcard : absNorm P = Nat.card (R ⧸ P) := by
    rw [absNorm_of_ne_bot hP₀, Submodule.cardQuot_apply]
  have : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (hcard ▸ h0)
  rw [hcard, ← Nat.card_units]
  exact pow_card_eq_one'

/-- **The exponent of the units modulo a product of two primes.** For distinct maximal ideals `P`
and `Q` of `R`, the exponent of `(R ⧸ P Q)ˣ` is the least common multiple of `N P - 1` and
`N Q - 1`. -/
theorem exponent_units_quotient_mul {P Q : Ideal R} [P.IsMaximal] [Q.IsMaximal] (hPQ : P ≠ Q) :
    Monoid.exponent (R ⧸ P * Q)ˣ = (absNorm P - 1).lcm (absNorm Q - 1) := by
  -- Distinct maximal ideals in a Dedekind domain are both nonzero (else `R` would be a field).
  have hne_bot {I J : Ideal R} [I.IsMaximal] [J.IsMaximal] (hIJ : I ≠ J) : I ≠ ⊥ := by
    rintro rfl
    have hF : IsField R := Ring.isField_iff_maximal_bot.mpr ‹_›
    let _ := hF.toField
    exact hIJ ((Ideal.eq_bot_or_top J).resolve_right IsPrime.ne_top').symm
  -- For any nonzero maximal ideal `I`, the exponent of `(R ⧸ I)ˣ` is `N I - 1` (finite cyclic if
  -- `R ⧸ I` is finite, and `0 = 0 - 1` if `R ⧸ I` is infinite).
  have hexp (I : Ideal R) [I.IsMaximal] (hI : I ≠ ⊥) :
      Monoid.exponent (R ⧸ I)ˣ = absNorm I - 1 := by
    let _ := Ideal.Quotient.field I
    rw [absNorm_of_ne_bot hI, Submodule.cardQuot_apply]
    rcases finite_or_infinite (R ⧸ I) with _ | _
    · rw [IsCyclic.exponent_eq_card, Nat.card_units]
    · rw [Nat.card_eq_zero_of_infinite]
      by_contra he
      have : NeZero (Monoid.exponent (R ⧸ I)ˣ) := ⟨he⟩
      have hfin_u : Finite (R ⧸ I)ˣ :=
        Finite.of_injective
          (fun u : (R ⧸ I)ˣ ↦ (⟨u, (mem_rootsOfUnity _ _).mpr
            (Monoid.pow_exponent_eq_one u)⟩ : rootsOfUnity (Monoid.exponent (R ⧸ I)ˣ) (R ⧸ I)))
          fun _ _ h ↦ congrArg Subtype.val h
      classical
      have : Finite (R ⧸ I) :=
        Finite.of_injective
          (fun x : R ⧸ I ↦ if hx : x = 0 then (none : Option (R ⧸ I)ˣ) else some (Units.mk0 x hx))
          fun x y h ↦ by
            by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all
      exact not_finite (R ⧸ I)
  -- By the Chinese remainder theorem the units modulo `P Q` are pairs of units modulo `P` and `Q`.
  rw [Monoid.exponent_eq_of_mulEquiv ((Units.mapEquiv (quotientMulEquivQuotientProd P Q
    (isCoprime_of_isMaximal hPQ)).toMulEquiv).trans MulEquiv.prodUnits), Monoid.exponent_prod,
    hexp P (hne_bot hPQ), hexp Q (hne_bot hPQ.symm), lcm_eq_nat_lcm]

/-- **Reduction of roots of unity modulo a prime not dividing `n`.** If `R` has enough `n`-th
roots of unity and `P` is a prime ideal with `N P` prime to `n`, then reduction modulo `P` is an
isomorphism from the `n`-th roots of unity of `R` onto those of `R ⧸ P`. -/
noncomputable def rootsOfUnityEquivQuot (P : Ideal R) [P.IsPrime] (n : ℕ)
    [HasEnoughRootsOfUnity R n] (hP : (absNorm P).Coprime n) :
    rootsOfUnity n R ≃* rootsOfUnity n (R ⧸ P) :=
  (Ideal.Quotient.mk P).rootsOfUnityEquiv n (natCast_quotient_ne_zero IsPrime.ne_top' hP)

variable {P : Ideal R} {n : ℕ} [HasEnoughRootsOfUnity R n]

/-- The isomorphism `rootsOfUnityEquivQuot` is reduction modulo `P`. -/
@[simp]
theorem coe_rootsOfUnityEquivQuot_apply [P.IsPrime] (hP : (absNorm P).Coprime n)
    (ζ : rootsOfUnity n R) :
    ((rootsOfUnityEquivQuot P n hP ζ : (R ⧸ P)ˣ) : R ⧸ P) =
      Ideal.Quotient.mk P ((ζ : Rˣ) : R) :=
  (Ideal.Quotient.mk P).coe_rootsOfUnityEquiv_apply n _ ζ

/-- The inverse of `rootsOfUnityEquivQuot` lifts a root of unity of `R ⧸ P` to the unique root of
unity of `R` reducing to it. -/
@[simp]
theorem mk_coe_rootsOfUnityEquivQuot_symm_apply [P.IsPrime] (hP : (absNorm P).Coprime n)
    (ζ : rootsOfUnity n (R ⧸ P)) :
    Ideal.Quotient.mk P (((rootsOfUnityEquivQuot P n hP).symm ζ : Rˣ) : R) =
      ((ζ : (R ⧸ P)ˣ) : R ⧸ P) := by
  rw [← coe_rootsOfUnityEquivQuot_apply hP, MulEquiv.apply_symm_apply]

/-- If `P` is a prime ideal with `N P` prime to `n` and `R` has enough `n`-th roots of unity, then
the `(N P - 1) / n`-th power of a unit of `R ⧸ P` is an `n`-th root of unity. -/
theorem pow_absNorm_sub_one_div_mem_rootsOfUnity [P.IsPrime] (hP : (absNorm P).Coprime n)
    (u : (R ⧸ P)ˣ) : u ^ ((absNorm P - 1) / n) ∈ rootsOfUnity n (R ⧸ P) := by
  rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel (dvd_absNorm_sub_one hP),
    pow_absNorm_sub_one_eq_one]

/-- If `1 < N P`, `N P` is prime to `n`, and `R` has enough `n`-th roots of unity, then the
exponent `(N P - 1) / n` is positive. -/
theorem absNorm_sub_one_div_ne_zero (hP₁ : 1 < absNorm P) (hP : (absNorm P).Coprime n) :
    (absNorm P - 1) / n ≠ 0 := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hP
    omega
  exact (Nat.div_ne_zero_iff_of_dvd (dvd_absNorm_sub_one hP)).mpr
    ⟨Nat.sub_ne_zero_of_lt hP₁, hn⟩

end Ideal
