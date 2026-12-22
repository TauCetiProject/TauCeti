/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic

/-!
# Rescaling a homogeneous jet

A jet of degree `n` acquires the factor `a ^ n` when every variable of its series is
rescaled by `a`. This includes `a = 0` and the constant jet.

This identity is `New.jet_rescale` in `grh/src/New/Derivatives/Vacuum/Scale.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

namespace MvPolynomial

/-- A homogeneous differential operator of degree `n` reads only degree `n` coefficients.
Rescaling every variable of the series by `a` therefore rescales its jet by `a ^ n`. -/
theorem IsHomogeneous.jetPairing_rescale {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (a : R) (F : MvPowerSeries σ R) :
    jetPairing P (F.rescale fun _ ↦ a) = a ^ n * jetPairing P F := by
  rw [jetPairing_eq_sum, jetPairing_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hpow : (d.prod fun _ m ↦ a ^ m) = a ^ n := by
    have hdeg : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.mp hd)
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hdeg]
  rw [MvPowerSeries.coeff_rescale, hpow]
  ac_rfl

end MvPolynomial
