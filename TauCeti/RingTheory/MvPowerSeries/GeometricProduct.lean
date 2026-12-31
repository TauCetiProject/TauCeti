/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.GenFun
import TauCeti.RingTheory.MvPowerSeries.Rescale

/-!
# Products of geometric series in separate variables

The coefficient of `X^t` in the product of the geometric series with ratios `a i * X i`
is the monomial evaluated at `a`. Using `invOfUnit` allows the coefficients themselves to
be functions or restricted power series over any commutative ring.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- The generating series of all monomials evaluated at `a`, in coefficient form. -/
@[simp]
theorem coeff_prod_invOfUnit_one_sub_C_mul_X (a : σ → R) (t : σ →₀ ℕ) :
    coeff t (∏ i, invOfUnit (1 - C (a i) * X i) 1) = ∏ i, a i ^ t i := by
  classical
  -- The coordinate vectors enumerate every exponent exactly once.
  have hb : (fun m : σ → ℕ => ∑ i, m i • Pi.single i (1 : ℕ)) = id := by
    funext m
    simp [← Pi.single_smul', Finset.univ_sum_single]
  have h := genFun_range_sum_nsmul_mul_prod_one_sub_monomial R
    (α := fun i : σ => Pi.single i 1) (by rw [hb]; exact Function.injective_id)
  have he (i : σ) : Finsupp.equivFunOnFinite.symm (Pi.single i (1 : ℕ)) =
      Finsupp.single i 1 := by
    ext j
    simp [Finsupp.single_apply, eq_comm]
  rw [hb, Set.range_id] at h
  simp only [he, ← X_def] at h
  -- Rescale the unweighted identity and compare the two inverses of the denominator.
  have hs := congrArg (rescale a) h
  simp only [map_mul, map_prod, map_sub, map_one, rescale_X] at hs
  have hi : (∏ i, invOfUnit (1 - C (a i) * X i) 1) *
      ∏ i, (1 - C (a i) * X i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => invOfUnit_mul _ _ (by simp)
  have hprod := (IsUnit.of_mul_eq_one_right _ hs).mul_left_inj.mp (hi.trans hs.symm)
  rw [hprod, coeff_rescale, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [coeff_genFun]

end MvPowerSeries
