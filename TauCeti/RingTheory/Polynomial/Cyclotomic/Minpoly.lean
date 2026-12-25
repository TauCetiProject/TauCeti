/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic factors of rational and integral polynomials

`Φₐ` is irreducible over `ℚ`, so it divides the minimal polynomial of an element `x` of a
`ℚ`-algebra as soon as the minimal polynomial divides `Φₐ q` for some `q` that does not annihilate
`x`. Over `ℤ` it is the minimal polynomial of every primitive `a`-th root of unity in characteristic
zero, so it divides every integral polynomial that vanishes at one of them.

## Main results

* `Polynomial.cyclotomic_dvd_minpoly`: if `minpoly ℚ x ∣ Φₐ q` and `q` does not annihilate `x`,
  then `Φₐ ∣ minpoly ℚ x`.
* `Polynomial.prod_cyclotomic_dvd_of_aeval_eq_zero`: an integral polynomial that vanishes at
  primitive roots of unity of several orders is divisible by the product of their cyclotomic
  polynomials.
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
  · rcases m.eq_zero_or_pos with rfl | hm
    · simpa [Function.onFun] using isRelPrime_one_left
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa [Function.onFun] using isRelPrime_one_right
    refine (cyclotomic.irreducible hm).isRelPrime_iff_not_dvd.2 fun hd ↦ hmn ?_
    exact cyclotomic_injective (R := ℤ) <| eq_of_monic_of_associated (cyclotomic.monic _ _)
      (cyclotomic.monic _ _) <| (cyclotomic.irreducible hm).associated_of_dvd
        (cyclotomic.irreducible hn) hd
  · obtain ⟨ζ, hζ, h0⟩ := h m hm
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    rw [cyclotomic_eq_minpoly hζ hm]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hm) h0

end Polynomial

end
