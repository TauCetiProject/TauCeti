/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
public import TauCeti.RingTheory.PowerSeries.Quotient.DiscreteValuationRing

import Mathlib.RingTheory.Ideal.Int
import TauCeti.RingTheory.Ideal.Quotient.ChineseRemainder
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# Quotients of power series rings by cyclotomic factors of `(1 + X) ^ p ^ r - 1`

Let `O` be a commutative ring and `p` a prime. In `O⟦X⟧`, the series `(1 + X) ^ p ^ r - 1`
factors as `X * ∏_{j < r} Φ_{p ^ (j + 1)}(1 + X)`. This file studies the quotients by these
cyclotomic factors, and the quotient by `(1 + X) ^ p ^ r - 1` after `X` is inverted, for instance
in the Laurent series ring `O⸨X⸩`.

For `O = ℤ` this is the algebra behind the Tate construction for the cyclic group of order `p ^ r`
acting on periodic complex K-theory: the coefficient ring of `KU^{tC_{p ^ r}}` is, up to the Bott
periodicity grading, `ℤ⸨X⸩ ⧸ ((1 + X) ^ p ^ r - 1)`. Inverting `X` forces `p` to become
invertible, and the cyclotomic factors become pairwise coprime, so the Chinese remainder theorem
splits the quotient into one factor for each `j < r`; each factor is a field, and every nonzero
integer is a unit in the quotient.

## Main results

* `TauCeti.CyclotomicQuotient.associated_mk_X_pow_totient`: in `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))`,
  the class of `X ^ φ(p ^ (n + 1))` is associated to `p`.
* `TauCeti.CyclotomicQuotient.isPrime_span`, `TauCeti.CyclotomicQuotient.isDiscreteValuationRing`:
  if `O` is a noetherian domain with `p ≠ 0` and `(p)` prime, then `Φ_{p ^ (n + 1)}(1 + X)`
  generates a prime ideal of `O⟦X⟧`; if moreover `(p)` is maximal, the quotient is a discrete
  valuation ring with uniformizer the class of `X`.
* `TauCeti.CyclotomicQuotient.isMaximal_span`: if `(p)` is maximal, after inverting `X` the
  factor `Φ_{p ^ (n + 1)}(1 + X)` generates a maximal ideal.
* `TauCeti.CyclotomicQuotient.isCoprime_algebraMap`: after inverting `X`, distinct factors
  `Φ_{p ^ (i + 1)}(1 + X)` and `Φ_{p ^ (j + 1)}(1 + X)` are coprime.
* `TauCeti.CyclotomicQuotient.quotientEquivPi`: the Chinese remainder decomposition
  `S ⧸ ((1 + X) ^ p ^ r - 1) ≃+* Π_{j < r} S ⧸ (Φ_{p ^ (j + 1)}(1 + X))` for `S` the localization of
  `O⟦X⟧` away from `X`.
* `TauCeti.CyclotomicQuotient.isUnit_mk_intCast`: for `O = ℤ`, every nonzero integer is a unit in
  `S ⧸ ((1 + X) ^ p ^ r - 1)`.

## Implementation notes

The cyclotomic factor is written `((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)`, the image of
the polynomial `Φ_{p ^ (n + 1)}(X + 1)` in `O⟦X⟧`. Its constant coefficient is `p`, so the
primality, discrete valuation ring and maximality statements are the cases of the general results
of `TauCeti.RingTheory.PowerSeries.Quotient.DiscreteValuationRing` for a power series whose constant
coefficient generates a prime or maximal ideal; they need no Weierstrass preparation.

The fields `S ⧸ (Φ_{p ^ (j + 1)}(1 + X))` are identified with the cyclotomic fields
`ℚ_p(ζ_{p ^ (j + 1)})`, for `O = ℤ` in particular, in
`TauCeti.RingTheory.PowerSeries.Quotient.Cyclotomic.PadicField`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), no. 2,
  203–409, for Tate constructions of periodic K-theory.
* L. C. Washington, *Introduction to cyclotomic fields*, 2nd ed., Graduate Texts in Mathematics
  83, Springer (1997), Chapter 7, for `ℤ_p⟦X⟧` and its quotients by `Φ_{p ^ n}(1 + X)`.
-/

public section

open Polynomial

open scoped PowerSeries

namespace TauCeti.CyclotomicQuotient


variable {O : Type*} [CommRing O] (p : ℕ) [hp : Fact p.Prime]

section PowerSeries

/-- The constant coefficient of `Φ_{p ^ (n + 1)}(1 + X)` is `p`. -/
theorem constantCoeff_cyclotomic_prime_pow_comp_X_add_one (n : ℕ) :
    PowerSeries.constantCoeff ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧) = p := by
  simp [Polynomial.constantCoeff_coe]

/-- **`X ^ φ(p ^ (n + 1))` and `p` are associated in `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))`.** -/
theorem associated_mk_X_pow_totient (n : ℕ) :
    Associated
      (Ideal.Quotient.mk (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
        PowerSeries.X ^ (p ^ (n + 1)).totient)
      (p : O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) := by
  set J := Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}
  set t := Ideal.Quotient.mk J PowerSeries.X
  have hroot : (cyclotomic (p ^ (n + 1)) (O⟦X⟧ ⧸ J)).IsRoot (t + 1) := by
    have h := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self
      ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧))
    rwa [PowerSeries.mk_coe_eq_aeval, aeval_comp, map_add, aeval_X, map_one, aeval_def,
      eval₂_eq_eval_map, map_cyclotomic] at h
  have h := associated_sub_one_pow_totient_of_isRoot_cyclotomic_prime_pow p hroot
    (by rw [add_sub_cancel_right]; exact PowerSeries.mk_X_mem_jacobson J)
  rwa [add_sub_cancel_right] at h

variable [IsDomain O] [IsNoetherianRing O]

/-- **`Φ_{p ^ (n + 1)}(1 + X)` generates a prime ideal of `O⟦X⟧`** when `O` is a noetherian
domain in which `p` is nonzero and generates a prime ideal, for instance `O = ℤ`, `O = ℤ_p` or
`O = ℤ[Y]`. -/
theorem isPrime_span (hp0 : (p : O) ≠ 0) (hpp : (Ideal.span {(p : O)}).IsPrime) (n : ℕ) :
    (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}).IsPrime :=
  PowerSeries.isPrime_span_singleton (constantCoeff_cyclotomic_prime_pow_comp_X_add_one p n)
    hp0 hpp

/-- **`O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))` is a discrete valuation ring with uniformizer `X`**
when `O` is a noetherian domain in which `p` is nonzero and generates a maximal ideal. -/
theorem isDiscreteValuationRing (hp0 : (p : O) ≠ 0) (hpm : (Ideal.span {(p : O)}).IsMaximal)
    (n : ℕ) :
    have := isPrime_span p hp0 hpm.isPrime n
    IsDiscreteValuationRing
      (O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) :=
  PowerSeries.isDiscreteValuationRing_quotient
    (constantCoeff_cyclotomic_prime_pow_comp_X_add_one p n) hp0 hpm

end PowerSeries

section Localization

variable {S : Type*} [CommRing S] [Algebra O⟦X⟧ S] [IsLocalization.Away (PowerSeries.X : O⟦X⟧) S]

/-- **After inverting `X`, `Φ_{p ^ (n + 1)}(1 + X)` generates a maximal ideal**, when `O` is a
noetherian domain in which `p` is nonzero and generates a maximal ideal. -/
theorem isMaximal_span [IsDomain O] [IsNoetherianRing O] (hp0 : (p : O) ≠ 0)
    (hpm : (Ideal.span {(p : O)}).IsMaximal) (n : ℕ) :
    (Ideal.span {(algebraMap O⟦X⟧ S
      ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧))}).IsMaximal :=
  PowerSeries.isMaximal_span_singleton_algebraMap
    (constantCoeff_cyclotomic_prime_pow_comp_X_add_one p n) hp0 hpm

/-- After inverting `X`, `p` becomes a unit modulo `Φ_{p ^ (n + 1)}(1 + X)`. -/
theorem isUnit_mk_natCast_prime (n : ℕ) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {algebraMap O⟦X⟧ S ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
      (p : S)) := by
  obtain ⟨u, hu⟩ := associated_mk_X_pow_totient (O := O) p n
  have h := congrArg (Ideal.quotientMap _ (algebraMap O⟦X⟧ S) (Ideal.span_le.2
    (Set.singleton_subset_iff.2 (Ideal.mem_comap.2 (Ideal.mem_span_singleton_self _))))) hu
  rw [map_mul, map_pow, Ideal.quotientMap_mk, map_natCast] at h
  rw [map_natCast, ← h]
  exact (((IsLocalization.Away.algebraMap_isUnit _).map _).pow _).mul (u.isUnit.map _)

/-- **Distinct cyclotomic factors are coprime after inverting `X`**: for `i ≠ j`, the images of
`Φ_{p ^ (i + 1)}(1 + X)` and `Φ_{p ^ (j + 1)}(1 + X)` are coprime. -/
theorem isCoprime_algebraMap {i j : ℕ} (hij : i ≠ j) :
    IsCoprime (algebraMap O⟦X⟧ S ((cyclotomic (p ^ (i + 1)) O).comp (X + 1) : O⟦X⟧))
      (algebraMap O⟦X⟧ S ((cyclotomic (p ^ (j + 1)) O).comp (X + 1) : O⟦X⟧)) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
  -- `p` lies in the ideal generated by the two factors, and is a unit modulo the first one.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hmem := Ideal.mem_map_of_mem
    ((algebraMap O⟦X⟧ S).comp (coeToPowerSeries.ringHom.comp (compRingHom (X + 1 : O[X]))))
    (C_eval_one_cyclotomic_mem_span_cyclotomic_mul (R := O) (p ^ (i + 1)) (p ^ (k + 1)))
  rw [eval_one_cyclotomic_prime_pow, ← pow_add, show i + 1 + (k + 1) = i + k + 1 + 1 by omega,
    Ideal.map_span, Set.image_pair, Ideal.mem_span_pair] at hmem
  obtain ⟨c, d, hcd⟩ := hmem
  simp only [RingHom.comp_apply, coe_compRingHom_apply, coeToPowerSeries.ringHom_apply,
    map_natCast] at hcd
  obtain ⟨y, hy⟩ := (isUnit_mk_natCast_prime (O := O) (S := S) p i).exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
    Ideal.mem_span_singleton'] at hy
  obtain ⟨z, hz⟩ := hy
  exact ⟨c * y - z, d * y, by linear_combination y * hcd - hz⟩

/-- **The cyclotomic factorization of `(1 + X) ^ p ^ r - 1` after inverting `X`**: it is associated
to the product of the factors `Φ_{p ^ (j + 1)}(1 + X)`, `j < r`, because the remaining factor
`Φ_1(1 + X) = X` has become a unit. -/
theorem associated_algebraMap_one_add_X_pow_sub_one (r : ℕ) :
    Associated (algebraMap O⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1))
      (∏ j : Fin r,
        algebraMap O⟦X⟧ S ((cyclotomic (p ^ ((j : ℕ) + 1)) O).comp (X + 1) : O⟦X⟧)) := by
  have h := congrArg coeToPowerSeries.ringHom
    (prod_range_cyclotomic_prime_pow_comp_X_add_one (R := O) p r)
  rw [Finset.prod_range_succ', map_mul, map_prod, ← Fin.prod_univ_eq_prod_range] at h
  simp only [pow_zero, cyclotomic_one, sub_comp, X_comp, one_comp, add_sub_cancel_right,
    coeToPowerSeries.ringHom_apply, coe_X, map_sub, map_pow, map_add, map_one] at h
  rw [← map_prod, ← h, map_mul]
  exact associated_mul_unit_left _ _ (IsLocalization.Away.algebraMap_isUnit _)

/-- **The Chinese remainder decomposition of `S ⧸ ((1 + X) ^ p ^ r - 1)`**, for `S` the ring
obtained from `O⟦X⟧` by inverting `X`, such as the Laurent series ring `O⸨X⸩`: it is the product
of the quotients by the cyclotomic factors `Φ_{p ^ (j + 1)}(1 + X)`, `j < r`. -/
noncomputable def quotientEquivPi (r : ℕ) :
    S ⧸ Ideal.span {algebraMap O⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1)} ≃+*
      ((j : Fin r) → S ⧸ Ideal.span
        {algebraMap O⟦X⟧ S ((cyclotomic (p ^ ((j : ℕ) + 1)) O).comp (X + 1) : O⟦X⟧)}) :=
  Ideal.quotientSpanEquivPiOfAssociatedProd
    (fun _ _ h ↦ isCoprime_algebraMap p (Fin.val_injective.ne h))
    (associated_algebraMap_one_add_X_pow_sub_one p r)

/-- The `j`-th component of `quotientEquivPi` sends the class of `s` to the class of `s`. -/
@[simp]
theorem quotientEquivPi_mk_apply (r : ℕ) (s : S) (j : Fin r) :
    quotientEquivPi (O := O) p r (Ideal.Quotient.mk _ s) j = Ideal.Quotient.mk _ s :=
  Ideal.quotientSpanEquivPiOfAssociatedProd_mk _ _ s j

end Localization

section Int

variable {S : Type*} [CommRing S] [Algebra ℤ⟦X⟧ S]
  [IsLocalization.Away (PowerSeries.X : ℤ⟦X⟧) S]

/-- **`S ⧸ ((1 + X) ^ p ^ r - 1)` is rational** when `S` is obtained from `ℤ⟦X⟧` by inverting
`X`, such as `ℤ⸨X⸩`: every nonzero integer becomes a unit. -/
theorem isUnit_mk_intCast (r : ℕ) {m : ℤ} (hm : m ≠ 0) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {algebraMap ℤ⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1)}) (m : S)) := by
  rw [← isUnit_map_iff (quotientEquivPi (O := ℤ) (S := S) p r), Pi.isUnit_iff]
  intro j
  rw [quotientEquivPi_mk_apply]
  obtain ⟨m', hm', hpm'⟩ := (Int.finiteMultiplicity_iff.2
    ⟨by simpa using hp.out.ne_one, hm⟩).exists_eq_pow_mul_and_not_dvd (a := (p : ℤ))
  rw [hm', Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow]
  refine ((isUnit_mk_natCast_prime p j).pow _).mul ?_
  -- `m'` is prime to `p`, so it is already a unit modulo `Φ_{p ^ (j + 1)}(1 + X)` in `ℤ⟦X⟧`.
  have h := (PowerSeries.isUnit_mk_of_constantCoeff_notMem
    (constantCoeff_cyclotomic_prime_pow_comp_X_add_one p j)
    (Int.ideal_span_isMaximal_of_prime p) (g := PowerSeries.C m')
    (by rwa [PowerSeries.constantCoeff_C, Ideal.mem_span_singleton])).map
    (Ideal.quotientMap _ (algebraMap ℤ⟦X⟧ S) (Ideal.span_le.2
      (Set.singleton_subset_iff.2 (Ideal.mem_comap.2 (Ideal.mem_span_singleton_self _)))))
  rw [Ideal.quotientMap_mk] at h
  simpa using h

end Int

end TauCeti.CyclotomicQuotient
