/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Kronecker substitution of power series

For positive exponents `e : σ → ℕ` and finitely many variables, the *Kronecker substitution*
`X s ↦ X ^ e s` carries a multivariate power series to a power series in one variable. This file
shows that it is a valid substitution and computes its coefficients: the coefficient of `X ^ n` is
the sum of the coefficients of the exponents `d` with `Finsupp.weight e d = n`, of which there are
finitely many. It is the power-series counterpart of the polynomial Kronecker substitution of
`TauCeti.RingTheory.MvPolynomial.Kronecker`.

## Main results

* `MvPowerSeries.HasSubst.powerSeries_X_pow`: the substitution `X s ↦ X ^ e s` with positive
  exponents is a valid substitution.
* `MvPowerSeries.coeff_subst_powerSeries_X_pow`: its coefficients are sums of coefficients over
  the exponents of a given weight.
-/

public section

namespace MvPowerSeries

variable {σ S : Type*} [CommRing S] [Finite σ] {e : σ → ℕ}

/-- The substitution `X s ↦ X ^ e s` with positive exponents is a valid substitution. -/
theorem HasSubst.powerSeries_X_pow (he : ∀ s, 0 < e s) :
    HasSubst fun s => (PowerSeries.X : PowerSeries S) ^ e s :=
  hasSubst_of_constantCoeff_zero fun s => by
    simp [PowerSeries.X_apply, (he s).ne']

/-- After the substitution `X s ↦ X ^ e s`, the coefficient of `X ^ n` is the sum of the
coefficients of the exponents of weight `n`. -/
theorem coeff_subst_powerSeries_X_pow (he : ∀ s, 0 < e s) (y : MvPowerSeries σ S)
    {n : Unit →₀ ℕ} {t : Finset (σ →₀ ℕ)}
    (ht : ∀ d, d ∈ t ↔ Finsupp.single () (Finsupp.weight e d) = n) :
    coeff n (subst (fun s => (PowerSeries.X : PowerSeries S) ^ e s) y) = ∑ d ∈ t, coeff d y := by
  rw [coeff_subst (HasSubst.powerSeries_X_pow he)]
  have hprod (d : σ →₀ ℕ) : (d.prod fun s k => ((PowerSeries.X : PowerSeries S) ^ e s) ^ k) =
      X () ^ Finsupp.weight e d := by
    simp [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← pow_mul, mul_comm,
      Finset.prod_pow_eq_pow_sum, PowerSeries.X_apply]
  simp only [hprod, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_sum_of_support_subset (s := t) _ fun d hd => (ht d).2 ?_]
  · exact Finset.sum_congr rfl fun d hd => ite_eq_left ((ht d).1 hd).symm
  · by_contra h
    exact hd (ite_eq_right (Ne.symm h))

end MvPowerSeries
