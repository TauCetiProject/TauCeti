/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.GenericDepressed.Tschirnhaus

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Prime
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.Polynomial.Resultant.FreeMonic

/-!
# Primality of the generic depressed discriminant

When `(m : R)` is invertible, the Tschirnhaus `R`-algebra equivalence
`TauCeti.tschirnhausAlgEquiv : MvPolynomial (Fin m) R ≃ₐ[R] (MvPolynomial (Fin (m - 1)) R)[X]`
carries `(Polynomial.freeMonic R m).discr` to `Polynomial.C (TauCeti.depressedDiscr R m)`
(`TauCeti.tschirnhausAlgEquiv_discr_freeMonic` in
`TauCeti.RingTheory.Polynomial.Resultant.GenericDepressed.Tschirnhaus`). Over any commutative ring
`R` with `IsUnit (m : R)`, this gives the primality transfer
`Prime (TauCeti.depressedDiscr R m) ↔ Prime (Polynomial.freeMonic R m).discr`
(`TauCeti.prime_depressedDiscr_iff_prime_discr_freeMonic_of_isUnit`). Over an integral domain `R`
with `2 ≤ m` and `IsUnit (m : R)`, it gives `Prime (TauCeti.depressedDiscr R m) ↔ (2 : R) ≠ 0`
(`TauCeti.prime_depressedDiscr_iff_of_isUnit`), and hence `TauCeti.depressedDiscr_prime` (covering
any domain with `(2 : R) ≠ 0` and `IsUnit (m : R)`, in particular fields with `(m : K) ≠ 0` via
`IsUnit.mk0`).

For `3 ≤ m` over an integral domain `R` with `(2 : R) ≠ 0` and `(m : R) ≠ 0`, localizing away
from `m` gives primality over `Rₘ`, and specializing `X ^ m + a_{m-1} X` modulo `m` exhibits a
unit coefficient `±1` in `depressedDiscr (R ⧸ Ideal.span {(m : R)}) m`, which by McCoy's
regularity lemma makes the discriminant ideal saturated with respect to `m`. Hence
`TauCeti.depressedDiscr R m` is prime over any integral domain `R` with `(2 : R) ≠ 0` and
`(m : R) ≠ 0` (`3 ≤ m`), without requiring unique factorization
(`TauCeti.prime_depressedDiscr_of_three_le`).

In low degrees, the quadratic (`m = 2`) discriminant `TauCeti.depressedDiscr R 2 = -4 X₀` is prime
over an integral domain `R` if and only if `IsUnit (2 : R)`
(`TauCeti.prime_depressedDiscr_two_iff`). Sharpness counterexamples are given in degree `2`
(quadratic) when `(2 : R) = 0` (`TauCeti.not_prime_depressedDiscr_two_of_two_eq_zero`) and over `ℤ`
(`TauCeti.not_prime_depressedDiscr_int_two`), and in degree `3` (cubic) when `(3 : R) = 0`
(`TauCeti.not_prime_depressedDiscr_three_of_three_eq_zero`).

## Main results

* `TauCeti.prime_depressedDiscr_iff_prime_discr_freeMonic_of_isUnit`: over any commutative ring `R`
  with `IsUnit (m : R)`, `depressedDiscr R m` is prime if and only if `(freeMonic R m).discr` is
  prime.
* `TauCeti.prime_depressedDiscr_iff_of_isUnit`, `TauCeti.depressedDiscr_prime`: over an integral
  domain `R` with `2 ≤ m` and `IsUnit (m : R)`, `depressedDiscr R m` is prime if and only if
  `(2 : R) ≠ 0`.
* `TauCeti.prime_depressedDiscr_of_three_le`: integral-domain primality of `depressedDiscr R m` for
  `3 ≤ m` when `(2 : R) ≠ 0` and `(m : R) ≠ 0`.
* `TauCeti.prime_depressedDiscr_two_iff`: degree-`2` primality criterion over an integral domain.
* `TauCeti.not_prime_depressedDiscr_two_of_two_eq_zero`,
  `TauCeti.not_prime_depressedDiscr_int_two`: quadratic (`m = 2`) sharpness counterexamples.
* `TauCeti.not_prime_depressedDiscr_three_of_three_eq_zero`: cubic (`m = 3`) sharpness
  counterexample.

## References

* S. Lang, *Algebra*, Revised Third Edition, GTM 211, Springer (2002), Chapter IV, §8.
* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser (1994), Chapter 12, §1.B.
-/

public section

open Finset MvPolynomial Polynomial

namespace TauCeti

section Tschirnhaus

/-- When `(m : R)` is a unit, `TauCeti.depressedDiscr R m` is prime in
`MvPolynomial (Fin (m - 1)) R` if and only if `(Polynomial.freeMonic R m).discr` is prime in
`MvPolynomial (Fin m) R`. -/
theorem prime_depressedDiscr_iff_prime_discr_freeMonic_of_isUnit {R : Type*} [CommRing R] {m : ℕ}
    (hmu : IsUnit (m : R)) :
    Prime (depressedDiscr R m) ↔ Prime (freeMonic R m).discr := by
  rw [← Polynomial.prime_C_iff, ← tschirnhausAlgEquiv_discr_freeMonic hmu,
    MulEquiv.prime_iff (tschirnhausAlgEquiv hmu)]

/-- Over an integral domain `R` with `2 ≤ m` and `IsUnit (m : R)`, the generic depressed
discriminant is prime if and only if `(2 : R) ≠ 0`. -/
theorem prime_depressedDiscr_iff_of_isUnit {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : 2 ≤ m) (hmu : IsUnit (m : R)) :
    Prime (depressedDiscr R m) ↔ (2 : R) ≠ 0 :=
  (prime_depressedDiscr_iff_prime_discr_freeMonic_of_isUnit hmu).trans
    (prime_discr_freeMonic_iff hm)

/-- **The generic depressed discriminant is prime.** Over a domain in which `2 ≠ 0` and `m ≥ 2` is
invertible, in particular over a field of characteristic `0`, the discriminant of
`Xᵐ + a₂ Xᵐ⁻² + ⋯ + aₘ` is a prime element of `R[a₂, …, aₘ]`. -/
theorem depressedDiscr_prime {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} (h2 : (2 : R) ≠ 0)
    (hm : IsUnit (m : R)) (hm2 : 2 ≤ m) : Prime (depressedDiscr R m) :=
  (prime_depressedDiscr_iff_of_isUnit hm2 hm).mpr h2

/-- Specializing the `X`-variable `⟨m - 3, _⟩` of `genericDepressed A m` (`3 ≤ m`) to
`Polynomial.X` and all other variables to `0` produces `X ^ m + C X * X` over `A[X]`. -/
private theorem map_aeval_single_X_genericDepressed (A : Type*) [CommSemiring A] {m : ℕ}
    (hm : 3 ≤ m) :
    (genericDepressed A m).map
        (MvPolynomial.aeval fun j : Fin (m - 1) ↦
          if j = ⟨m - 3, by omega⟩ then (Polynomial.X : A[X]) else 0).toRingHom =
      Polynomial.X ^ m + Polynomial.C (Polynomial.X : A[X]) * Polynomial.X := by
  rw [map_aeval_genericDepressed,
    Finset.sum_eq_single ⟨m - 3, by omega⟩
      (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp [show m - 2 - (m - 3) = 1 by omega]

/-- Over a quotient `R₀ = R ⧸ Ideal.span {(m : R)}` with `3 ≤ m`, `depressedDiscr R₀ m` has a
unit coefficient and is therefore regular in `MvPolynomial (Fin (m - 1)) R₀`. -/
private theorem isRegular_depressedDiscr_quotient {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m) :
    IsRegular (depressedDiscr (R ⧸ Ideal.span {(m : R)}) m) := by
  let I : Ideal R := Ideal.span {(m : R)}
  let R₀ := R ⧸ I
  have hm0 : (m : R₀) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I) m]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hm1 : ((m - 1 : ℕ) : R₀) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, hm0, zero_sub]
  let j₀ : Fin (m - 1) := ⟨m - 3, by omega⟩
  have hgen : (genericDepressed R₀ m).map
        (MvPolynomial.aeval fun j : Fin (m - 1) ↦
          if j = j₀ then (Polynomial.X : R₀[X]) else 0).toRingHom =
      Polynomial.X ^ m - Polynomial.C (-Polynomial.X : R₀[X]) * Polynomial.X := by
    dsimp only [j₀]
    rw [map_aeval_single_X_genericDepressed R₀ hm, map_neg]
    ring
  let u : R₀ˣ := (-1) ^ ((m - 1) * (m - 2) / 2 + (m - 1))
  have hdiscr_val :
      (MvPolynomial.aeval fun j : Fin (m - 1) ↦
        if j = j₀ then (Polynomial.X : R₀[X]) else 0) (depressedDiscr R₀ m) =
        Polynomial.monomial m (u : R₀) := by
    rw [aeval_depressedDiscr, hgen, Polynomial.discr_X_pow_sub_C_mul_X (-Polynomial.X) (by omega)]
    have hm1_cast : ((m - 1 : ℕ) : R₀[X]) = -1 := by
      rw [← map_natCast (Polynomial.C : R₀ →+* R₀[X]), hm1, map_neg, map_one]
    rw [hm1_cast, neg_neg, ← Polynomial.C_mul_X_pow_eq_monomial]
    have hu : Polynomial.C (u : R₀) =
        (-1 : R₀[X]) ^ ((m - 1) * (m - 2) / 2) * (-1) ^ (m - 1) := by
      simp [u, pow_add]
    rw [← hu]
  have hunit : IsUnit ((depressedDiscr R₀ m).coeff (Finsupp.single j₀ m)) := by
    rw [← MvPolynomial.coeff_aeval_ite_X j₀ (depressedDiscr R₀ m) m, hdiscr_val,
      Polynomial.coeff_monomial_same]
    exact u.isUnit
  exact MvPolynomial.isRegular_of_isRegular_coeff (Finsupp.single j₀ m) hunit.isRegular

/-- **Primality of the generic depressed discriminant over an integral domain for `3 ≤ m`.**
Unlike degree `m = 2` (where `depressedDiscr ℤ 2 = -4 X 0` is divisible by `2`), for every `m ≥ 3`
over any integral domain `R` with `(2 : R) ≠ 0` and `(m : R) ≠ 0`, `TauCeti.depressedDiscr R m`
is prime in `MvPolynomial (Fin (m - 1)) R`. -/
theorem prime_depressedDiscr_of_three_le {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {m : ℕ} (hm : 3 ≤ m) (hm0 : (m : R) ≠ 0) :
    Prime (depressedDiscr R m) := by
  set D := depressedDiscr R m with hD
  -- Step 1 (localization): over `Rₘ = Localization.Away (m : R)`, `(m : Rₘ)` is a unit so
  -- `depressedDiscr Rₘ m` is prime, which also forces `D ≠ 0` and `¬ IsUnit D`.
  let Rₘ := Localization.Away (m : R)
  have hM : Submonoid.powers (m : R) ≤ nonZeroDivisors R := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hm0)
  have : IsDomain Rₘ := IsLocalization.isDomain_localization hM
  have hinjM : Function.Injective (algebraMap R Rₘ) := IsLocalization.injective Rₘ hM
  have h2M : (2 : Rₘ) ≠ 0 := by
    rw [← map_ofNat (algebraMap R Rₘ) 2]
    exact fun h ↦ h2 (hinjM (h.trans (map_zero _).symm))
  have hmM : IsUnit (m : Rₘ) := by
    rw [← map_natCast (algebraMap R Rₘ) m]
    exact IsLocalization.Away.algebraMap_isUnit (m : R)
  have hprimeM : Prime (MvPolynomial.map (algebraMap R Rₘ) D) := by
    rw [hD, map_depressedDiscr]
    exact depressedDiscr_prime h2M hmM (by omega)
  have hD0 : D ≠ 0 := fun h0 ↦ hprimeM.ne_zero (by rw [h0, map_zero])
  have hDnu : ¬ IsUnit D :=
    fun hu ↦ hprimeM.not_isUnit (hu.map (MvPolynomial.map (algebraMap R Rₘ)))
  -- Step 2 (saturation): regularity of `depressedDiscr (R ⧸ (m)) m` makes divisibility by `D`
  -- `m`-saturated, so divisibility in `Rₘ` descends back to `R`.
  have hreg_quot : IsRegular
      (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(m : R)})) D) := by
    rw [hD, map_depressedDiscr]
    exact isRegular_depressedDiscr_quotient hm
  have hm_reg : IsRegular (m : R) :=
    isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero hm0)
  have hsat := MvPolynomial.dvd_of_C_pow_mul_dvd_of_isRegular_map_quotient hm_reg hreg_quot
  have hdescend : ∀ {f : MvPolynomial (Fin (m - 1)) R},
      MvPolynomial.map (algebraMap R Rₘ) D ∣ MvPolynomial.map (algebraMap R Rₘ) f → D ∣ f := by
    intro f hf
    let : Algebra (MvPolynomial (Fin (m - 1)) R) (MvPolynomial (Fin (m - 1)) Rₘ) :=
      MvPolynomial.algebraMvPolynomial
    have hmem : algebraMap (MvPolynomial (Fin (m - 1)) R) (MvPolynomial (Fin (m - 1)) Rₘ) f ∈
        (Ideal.span {D}).map
          (algebraMap (MvPolynomial (Fin (m - 1)) R) (MvPolynomial (Fin (m - 1)) Rₘ)) := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
      exact hf
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff
      ((Submonoid.powers (m : R)).map (MvPolynomial.C : R →+* MvPolynomial (Fin (m - 1)) R))]
      at hmem
    obtain ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hk⟩ := hmem
    rw [Ideal.mem_span_singleton] at hk
    exact hsat k f hk
  refine ⟨hD0, hDnu, fun f g hfg ↦ ?_⟩
  have hfgM : MvPolynomial.map (algebraMap R Rₘ) D ∣
      MvPolynomial.map (algebraMap R Rₘ) f * MvPolynomial.map (algebraMap R Rₘ) g := by
    rw [← map_mul]
    exact _root_.map_dvd (MvPolynomial.map (algebraMap R Rₘ)) hfg
  rcases hprimeM.dvd_or_dvd hfgM with hf | hg
  · exact Or.inl (hdescend hf)
  · exact Or.inr (hdescend hg)

end Tschirnhaus

/-! ### Degree-two criterion and sharpness -/

section LowDegree

/-- Over an integral domain `R`, `depressedDiscr R 2 = -4 X₀` is prime if and only if
`IsUnit (2 : R)`. -/
theorem prime_depressedDiscr_two_iff {R : Type*} [CommRing R] [IsDomain R] :
    Prime (depressedDiscr R 2) ↔ IsUnit (2 : R) := by
  rw [depressedDiscr_two]
  constructor
  · intro hp
    have h2 : (2 : R) ≠ 0 := fun h ↦ by
      apply hp.ne_zero
      have h4 : (-4 : R) = 0 := by linear_combination -2 * h
      calc (-4 : MvPolynomial (Fin 1) R) * MvPolynomial.X 0
          = MvPolynomial.C (-4 : R) * MvPolynomial.X 0 := by rw [map_neg, map_ofNat]
        _ = 0 := by rw [h4, map_zero, zero_mul]
    have hdvd : (-4 : MvPolynomial (Fin 1) R) * MvPolynomial.X 0 ∣
        (-2 : MvPolynomial (Fin 1) R) * (2 * MvPolynomial.X 0) := ⟨1, by ring⟩
    rcases hp.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : R))) hq
      simp only [map_mul, map_neg, map_ofNat, MvPolynomial.eval_X, mul_zero, zero_mul] at hev
      exact absurd (neg_eq_zero.mp hev) h2
    · have hmul : MvPolynomial.X 0 * (2 : MvPolynomial (Fin 1) R) =
          MvPolynomial.X 0 * (-4 * q) := by
        rw [mul_comm (MvPolynomial.X 0) 2, hq]; ring
      have h2eq : (2 : MvPolynomial (Fin 1) R) = -4 * q :=
        mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) hmul
      have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : R))) h2eq
      simp only [map_ofNat, map_mul, map_neg] at hev
      exact IsUnit.of_mul_eq_one (-(MvPolynomial.eval (fun _ ↦ 0) q))
        (mul_left_cancel₀ h2 (by linear_combination -hev))
  · intro hu
    have h4 : (-4 : R) = -(2 ^ 2) := by norm_num
    have h4u : IsUnit (MvPolynomial.C (-4 : R) : MvPolynomial (Fin 1) R) := by
      rw [h4]
      exact ((hu.pow 2).neg).map MvPolynomial.C
    have hC4 : (-4 : MvPolynomial (Fin 1) R) * MvPolynomial.X 0 =
        MvPolynomial.C (-4 : R) * MvPolynomial.X 0 := by rw [map_neg, map_ofNat]
    rw [hC4]
    exact ((associated_unit_mul_left (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) _
      h4u).symm).prime MvPolynomial.prime_X

/-- When `(2 : R) = 0`, `depressedDiscr R 2` is not prime. -/
theorem not_prime_depressedDiscr_two_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    ¬ Prime (depressedDiscr R 2) := by
  rw [depressedDiscr_two_of_two_eq_zero h2]
  exact not_prime_zero

/-- When `(3 : R) = 0`, `depressedDiscr R 3` is not prime. -/
theorem not_prime_depressedDiscr_three_of_three_eq_zero {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) : ¬ Prime (depressedDiscr R 3) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (depressedDiscr R 3) 0]
    exact not_prime_zero
  rw [depressedDiscr_three_of_three_eq_zero h3]
  intro hp
  have hp' : Prime (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) R) := by
    simpa using Prime.neg hp
  obtain ⟨q, hq⟩ := hp'.dvd_of_dvd_pow
    (dvd_rfl : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 3 ∣ _)
  let ev : MvPolynomial (Fin 2) R →+* R[X] :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
  have hev := congrArg ev hq
  simp only [ev, map_mul, map_pow, eval₂Hom_X', Matrix.cons_val_zero] at hev
  have hevq0 : ev q ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hev
    exact X_ne_zero hev
  have hdeg3 : (Polynomial.X ^ 3 * ev q : R[X]).natDegree = 3 + (ev q).natDegree := by
    rw [(monic_X_pow 3).natDegree_mul' hevq0, natDegree_X_pow]
  rw [← hev, natDegree_X] at hdeg3
  omega

/-- Over `ℤ`, `depressedDiscr ℤ 2 = -4 X₀` is not prime because `2` is not a unit in `ℤ`
(witnessing that at `m = 2`, replacing `IsUnit (m : R)` by `(m : R) ≠ 0` in
`TauCeti.depressedDiscr_prime` fails even though the separate `(2 : R) ≠ 0` hypothesis holds over
`ℤ`, unlike `3 ≤ m` in `TauCeti.prime_depressedDiscr_of_three_le`). -/
theorem not_prime_depressedDiscr_int_two : ¬ Prime (depressedDiscr ℤ 2) :=
  fun hp ↦ (Int.isUnit_iff.not.mpr (by decide)) (prime_depressedDiscr_two_iff.mp hp)

end LowDegree

end TauCeti
