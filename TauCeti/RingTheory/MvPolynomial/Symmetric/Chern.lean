/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Chern
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

/-!
# Chern coefficients and elementary symmetric polynomials

Substituting the elementary symmetric polynomials for a finite Chern coefficient family
recovers `TauCeti.esymmInt` at every integer index. This includes the negative indices in
dual Jacobi–Trudi determinants, where the value must be zero.

The inverse of the total elementary Chern polynomial has coefficients `(-1)^n h_n`.
`RingHom.chernPolynomial_mul_mk_signed_hsymm` transports this identity under any
specialization of the symmetric functions. It follows from the elementary-complete
generating-function identity of Macdonald, *Symmetric Functions and Hall Polynomials*,
Chapter I, (2.6′).
-/

public section

namespace TauCeti

open MvPolynomial

/-- The Chern coefficients of an alphabet are its elementary symmetric polynomials,
extended by zero at negative indices and above the alphabet size. -/
@[simp] theorem elementaryCoefficient_esymm {R : Type*} [CommSemiring R] (a : ℕ) (r : ℤ) :
    elementaryCoefficient (fun i : Fin a ↦ esymm (Fin a) R ((i : ℕ) + 1)) r =
      esymmInt (Fin a) R r := by
  by_cases hr : r < 0
  · simp [hr]
  rw [esymmInt_of_nonneg (by omega), elementaryCoefficient_of_nonneg _ (by omega)]
  rcases r.toNat with _ | k
  · simp
  · by_cases hk : k < a
    · exact chernPolynomial_coeff_succ _ ⟨k, hk⟩
    · rw [chernPolynomial_coeff_eq_zero _ (by omega), esymm_eq_zero_of_card_lt (by simpa using
        (by omega : a < k + 1))]

/-- The total elementary Chern polynomial is inverse to the generating series
of signed complete symmetric polynomials. -/
theorem chernPolynomial_esymm_mul_mk_signed_hsymm (R : Type*) [CommRing R] (a : ℕ) :
    (chernPolynomial (fun i : Fin a ↦ esymm (Fin a) R (i.val + 1)) :
      PowerSeries (MvPolynomial (Fin a) R)) *
      PowerSeries.mk (fun n ↦ (-1 : MvPolynomial (Fin a) R) ^ n * hsymm (Fin a) R n) = 1 := by
  have he : PowerSeries.rescale (-1 : MvPolynomial (Fin a) R)
      (PowerSeries.mk (fun n ↦ (-1 : MvPolynomial (Fin a) R) ^ n * esymm (Fin a) R n)) =
        chernPolynomial (fun i : Fin a ↦ esymm (Fin a) R (i.val + 1)) := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Polynomial.coeff_coe]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    simpa only [elementaryCoefficient_of_nonneg _ (Int.natCast_nonneg n), Int.toNat_natCast,
      esymmInt_natCast] using (elementaryCoefficient_esymm (R := R) a (n : ℤ)).symm
  have h := congrArg (PowerSeries.rescale (-1 : MvPolynomial (Fin a) R))
    (mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one (σ := Fin a) R)
  rw [map_mul, map_one, he, PowerSeries.rescale_mk, mul_comm] at h
  exact h

/-- The inverse total Chern series, after any specialization of symmetric functions. -/
theorem _root_.RingHom.chernPolynomial_mul_mk_signed_hsymm
    {R T : Type*} [CommRing R] [CommRing T] {a : ℕ}
    (f : symmetricSubalgebra (Fin a) R →+* T) :
    (chernPolynomial (fun i : Fin a ↦ f (symmetricEsymm (Fin a) R (i.val + 1))) :
      PowerSeries T) *
      PowerSeries.mk (fun n ↦ (-1 : T) ^ n * f (symmetricHsymm (Fin a) R n)) = 1 := by
  have hs :
      (chernPolynomial (fun i : Fin a ↦ symmetricEsymm (Fin a) R (i.val + 1)) :
        PowerSeries (symmetricSubalgebra (Fin a) R)) *
        PowerSeries.mk (fun n ↦ (-1 : symmetricSubalgebra (Fin a) R) ^ n *
          symmetricHsymm (Fin a) R n) = 1 := by
    apply PowerSeries.ext
    intro n
    have hinj : Function.Injective (symmetricSubalgebra (Fin a) R).val := Subtype.val_injective
    apply hinj
    have hc (k : ℕ) : (symmetricSubalgebra (Fin a) R).val
        ((chernPolynomial (fun i : Fin a ↦ symmetricEsymm (Fin a) R (i.val + 1))).coeff k) =
        (chernPolynomial (fun i : Fin a ↦ esymm (Fin a) R (i.val + 1))).coeff k := by
      rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, RingHom.map_chernPolynomial]
      simp only [AlgHom.coe_toRingHom, Subalgebra.val_apply, coe_symmetricEsymm]
    have h := congrArg (PowerSeries.coeff n)
      (chernPolynomial_esymm_mul_mk_signed_hsymm R a)
    simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Polynomial.coeff_coe,
      PowerSeries.coeff_one, map_sum, map_mul, map_pow, map_neg, map_one, map_zero,
      hc, Subalgebra.val_apply, coe_symmetricHsymm, apply_ite] using h
  apply PowerSeries.ext
  intro n
  have h := congrArg f (congrArg (PowerSeries.coeff n) hs)
  simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Polynomial.coeff_coe,
    PowerSeries.coeff_one, map_sum, map_mul, map_pow, map_neg, map_one, map_zero,
    ← Polynomial.coeff_map, RingHom.map_chernPolynomial, apply_ite] using h

end TauCeti
