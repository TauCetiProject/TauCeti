/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.Minpoly.Dvd
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Divisibility by cyclotomic polynomials

`Φₐ` is irreducible over `ℚ`, so it divides the minimal polynomial of an element `x` of a
`ℚ`-algebra as soon as the minimal polynomial divides `Φₐ q` for some `q` that does not annihilate
`x`. Over `ℤ` it is the minimal polynomial of every primitive `a`-th root of unity in characteristic
zero, so it divides every integral polynomial that vanishes at one of them.

Over a domain `R` with fraction field `K`, let `ζ` be a root of `Φₙ` in a faithful `R`-algebra
without zero divisors. Then `Φₙ` divides every polynomial over `R` vanishing at `ζ` exactly when it
is irreducible over `K`.

## Main results

* `Polynomial.cyclotomic_dvd_minpoly`: if `minpoly ℚ x ∣ Φₐ q` and `q` does not annihilate `x`,
  then `Φₐ ∣ minpoly ℚ x`.
* `Polynomial.prod_cyclotomic_dvd_of_aeval_eq_zero`: an integral polynomial that vanishes at
  primitive roots of unity of several orders is divisible by the product of their cyclotomic
  polynomials.
* `Polynomial.irreducible_cyclotomic_iff_forall_dvd`: `Φₙ` is irreducible over the fraction field of
  a domain `R` exactly when it divides every polynomial over `R` vanishing at a given root of `Φₙ`
  in a faithful `R`-algebra without zero divisors.
-/

public section

namespace Polynomial

/-- If the minimal polynomial of `x` divides `Φₐ q` and `q` does not annihilate `x`, then `Φₐ`
divides the minimal polynomial, since `Φₐ` is irreducible over `ℚ`. -/
theorem cyclotomic_dvd_minpoly {A : Type*} [Ring A] [Algebra ℚ A] {x : A} {a : ℕ} (ha : 0 < a)
    {q : ℚ[X]} (hq : minpoly ℚ x ∣ cyclotomic a ℚ * q) (hn : aeval x q ≠ 0) :
    cyclotomic a ℚ ∣ minpoly ℚ x := by
  by_contra h
  have hcop := ((cyclotomic.irreducible_rat ha).coprime_iff_not_dvd.2 h).symm
  exact hn (minpoly.dvd_iff.1 (hcop.dvd_of_dvd_mul_left hq))

/-- If an integral polynomial `p` vanishes at some primitive `m`-th root of unity in characteristic
zero, for each `m` in a finite set `s`, then `∏ m ∈ s, Φₘ` divides `p`. -/
theorem prod_cyclotomic_dvd_of_aeval_eq_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {s : Finset ℕ} {p : ℤ[X]}
    (h : ∀ m ∈ s, ∃ ζ : K, IsPrimitiveRoot ζ m ∧ aeval ζ p = 0) :
    ∏ m ∈ s, cyclotomic m ℤ ∣ p := by
  refine Finset.prod_dvd_of_isRelPrime (fun m _ n _ hmn ↦ ?_) fun m hm ↦ ?_
  · exact (cyclotomic.isPrimitive m ℤ).isRelPrime_of_isRelPrime_map (Int.castRingHom ℚ)
      (by simp [(cyclotomic.monic m ℤ).leadingCoeff])
      (by simpa only [map_cyclotomic_int] using (cyclotomic.isCoprime_rat hmn).isRelPrime)
  · obtain ⟨ζ, hζ, h0⟩ := h m hm
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    rw [cyclotomic_eq_minpoly hζ hm]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hm) h0

/-- Let `R` be a domain with fraction field `K`, and let `ζ` be a root of `Φₙ` in a faithful
`R`-algebra `A` without zero divisors. Then `Φₙ` is irreducible over `K` exactly when it divides
every polynomial over `R` vanishing at `ζ`. -/
theorem irreducible_cyclotomic_iff_forall_dvd {R A : Type*} (K : Type*) [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Semiring A] [NoZeroDivisors A] [Algebra R A]
    [FaithfulSMul R A] {n : ℕ} {ζ : A} (hζ : aeval ζ (cyclotomic n R) = 0) :
    Irreducible (cyclotomic n K) ↔ ∀ p : R[X], aeval ζ p = 0 → cyclotomic n R ∣ p := by
  rw [← map_cyclotomic n (algebraMap R K)]
  exact (cyclotomic.monic n R).irreducible_map_iff_forall_dvd K hζ

end Polynomial

end
