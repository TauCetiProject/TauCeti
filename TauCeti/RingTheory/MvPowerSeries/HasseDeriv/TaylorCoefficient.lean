/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.MvPowerSeries.HasseDeriv.Basic

/-!
# Taylor coefficients as divided partial derivatives

Over a characteristic-zero field, the coefficient of a power series at a multi-index is the
constant term of the corresponding iterated partial derivative divided by the product of the
factorials of the exponents.
-/

public section

namespace MvPowerSeries

variable {σ K : Type*} [Field K] [CharZero K]

/-- A Taylor coefficient is its mixed partial derivative at the origin divided by the
multi-index factorial. The partial derivatives commute. -/
theorem coeff_eq_constantCoeff_iterated_pderiv_div (d : σ →₀ ℕ) (f : MvPowerSeries σ K) :
    coeff d f = constantCoeff
      ((d.support.noncommProd
        (fun i ↦ (pderiv (R := K) i : Module.End K (MvPowerSeries σ K)) ^ d i)
        (fun i _ j _ _ ↦ (commute_pderiv i j).pow_pow _ _)) f) /
      (d.prod fun _ k ↦ k.factorial : ℕ) := by
  classical
  have hn : (d.prod fun _ k ↦ k.factorial : ℕ) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _
  rw [← prod_factorial_smul_hasseDeriv_eq_noncommProd (R := K) (d := d) Set.Subset.rfl]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hn)).mpr
  rw [LinearMap.smul_apply, map_nsmul, nsmul_eq_mul, mul_comm]
  congr 1
  -- The constant coefficient is the coefficient at the zero multi-index.
  change coeff d f = coeff 0 (hasseDeriv d f)
  rw [coeff_hasseDeriv]
  simp

end MvPowerSeries
