/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Derivation.MapCoeffs

/-!
# Coefficientwise derivations and substitution

The coefficientwise extension of a derivation satisfies the chain rule for substitution.
The substituted series may have a nilpotent constant coefficient; no zero-constant premise
is needed. This general provider is independent of exponential series.

* `Derivation.mapCoeffsPowerSeries_subst`: the coefficientwise chain rule for substitution.
-/

public section

namespace Derivation

open PowerSeries

variable {S : Type*} [CommRing S]

private theorem mapCoeffsPowerSeries_subst_coe {R : Type*} [CommSemiring R] [Algebra R S]
    (D : Derivation R S S) {g : S⟦X⟧} (hg : HasSubst g) (p : Polynomial S) :
    D.mapCoeffsPowerSeries ((p : S⟦X⟧).subst g) =
      (D.mapCoeffsPowerSeries (p : S⟦X⟧)).subst g +
        (d⁄dX (p : S⟦X⟧)).subst g * D.mapCoeffsPowerSeries g := by
  rw [subst_coe hg]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add]
    simp only [map_add, hp, hq, subst_add hg, add_mul]
    abel
  | monomial n a =>
    rw [Polynomial.coe_monomial, D.mapCoeffsPowerSeries_monomial,
      ← Polynomial.coe_monomial, subst_coe hg, ← Polynomial.coe_monomial,
      PowerSeries.derivative_coe, subst_coe hg]
    simp [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul]
    ring

/-- **The coefficientwise chain rule for substitution.** Applying a coefficient derivation
`D` to `f(g)` differentiates the coefficients of `f` and the substituted series `g`. -/
theorem mapCoeffsPowerSeries_subst {R : Type*} [CommSemiring R] [Algebra R S]
    (D : Derivation R S S) {g : S⟦X⟧} (hg : HasSubst g) (f : S⟦X⟧) :
    D.mapCoeffsPowerSeries (f.subst g) =
      (D.mapCoeffsPowerSeries f).subst g +
        (d⁄dX f).subst g * D.mapCoeffsPowerSeries g := by
  ext n
  obtain ⟨m, hm⟩ := (hg.eventually_coeff_pow_eq_zero n).exists_forall_of_atTop
  let p := trunc (m + 1) f
  have hsubst (q r : S⟦X⟧) (hqr : ∀ d < m, coeff d q = coeff d r) (i : ℕ) (hi : i ≤ n) :
      coeff i (q.subst g) = coeff i (r.subst g) := by
    rw [coeff_subst' hg, coeff_subst' hg]
    refine finsum_congr fun d ↦ ?_
    obtain hd | hd := lt_or_ge d m
    · rw [hqr d hd]
    · rw [hm d hd i hi, smul_zero, smul_zero]
  have hfp : ∀ d < m, coeff d f = coeff d (p : S⟦X⟧) := by
    intro d hd
    rw [coeff_coe_trunc_of_lt (by omega)]
  have hDp : ∀ d < m,
      coeff d (D.mapCoeffsPowerSeries f) =
        coeff d (D.mapCoeffsPowerSeries (p : S⟦X⟧)) := by
    intro d hd
    simp only [Derivation.coeff_mapCoeffsPowerSeries, hfp d hd]
  have hderiv : ∀ d < m,
      coeff d (d⁄dX f) = coeff d (d⁄dX (p : S⟦X⟧)) := by
    intro d hd
    simp only [coeff_derivative]
    congr 1
    rw [coeff_coe_trunc_of_lt (by omega)]
  calc
    coeff n (D.mapCoeffsPowerSeries (f.subst g)) =
        coeff n (D.mapCoeffsPowerSeries ((p : S⟦X⟧).subst g)) := by
      simp only [Derivation.coeff_mapCoeffsPowerSeries]
      rw [hsubst f p hfp n le_rfl]
    _ = coeff n ((D.mapCoeffsPowerSeries (p : S⟦X⟧)).subst g +
        (d⁄dX (p : S⟦X⟧)).subst g * D.mapCoeffsPowerSeries g) := by
      rw [mapCoeffsPowerSeries_subst_coe D hg p]
    _ = coeff n ((D.mapCoeffsPowerSeries f).subst g +
        (d⁄dX f).subst g * D.mapCoeffsPowerSeries g) := by
      simp only [map_add, coeff_mul]
      congr 1
      · exact (hsubst _ _ hDp n le_rfl).symm
      · apply Finset.sum_congr rfl
        intro ij hij
        congr 1
        exact (hsubst _ _ hderiv ij.1 (by grind [Finset.mem_antidiagonal])).symm

end Derivation
