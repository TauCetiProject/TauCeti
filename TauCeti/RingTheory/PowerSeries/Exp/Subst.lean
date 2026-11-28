/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Data.Nat.Choose.Cast

/-!
# The functional equation of the exponential for substituted series

For substitutable series `a` and `b` (nilpotent constant terms) in any number of variables over a
`ℚ`-algebra, `exp (a + b) = exp a * exp b`, where `exp g` is the substitution
`(PowerSeries.exp A).subst g`.
The universal case `exp (X₀ + X₁) = exp X₀ * exp X₁` in two variables is the identity
`(m + n).choose m / (m + n)! = 1 / m! * 1 / n!` between coefficients; substituting `a` and `b` for
`X₀` and `X₁` gives the general case.

## Main declarations

* `PowerSeries.subst_exp_add`: `exp (a + b) = exp a * exp b`.
* `PowerSeries.subst_exp_sum`: the finite-sum formula for substitutable series.

## Provenance

Adapted from `New.expSubst_add` in `src/Lib/General/Algebra/IntegralPowerSeries.lean` of the Lean
proof of the Riemann hypothesis by Levent Alpöge with Claude, as published under Apache 2.0 at
https://github.com/leanprover-community/riemann-hypothesis (commit `3ad0b4b58709`), where the
coefficients are in `ℂ_[p]` and the series have no constant term. Here the coefficients are in any
commutative `ℚ`-algebra and the constant terms need only be nilpotent.
-/

public section

namespace PowerSeries

variable {A σ : Type*} [CommRing A] [Algebra ℚ A]

/-- **The functional equation of the exponential.** For multivariate series `a` and `b` that can
be substituted (their constant terms are nilpotent), `exp (a + b) = exp a * exp b`. -/
theorem subst_exp_add {a b : MvPowerSeries σ A} (ha : HasSubst a) (hb : HasSubst b) :
    (exp A).subst (a + b) = (exp A).subst a * (exp A).subst b := by
  -- The universal case in two variables, compared coefficient by coefficient.
  have h_univ : (exp A).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) A) =
      (exp A).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) *
        (exp A).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) A) := by
    ext e
    rw [coeff_subst_X_zero_add_X_one, coeff_subst_X_zero_subst_mul_X_one]
    simp only [coeff_exp, ← map_natCast (algebraMap ℚ A), ← map_mul]
    congr 1
    rw [Nat.cast_add_choose ℚ]
    field_simp
  have hab : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun s ↦ by fin_cases s; exacts [ha, hb]
  -- Substituting `a` for `X₀` and `b` for `X₁` commutes with the exponential.
  have h_comm (F : MvPowerSeries (Fin 2) A) (hF : MvPowerSeries.constantCoeff F = 0) :
      ((exp A).subst F).subst ![a, b] = (exp A).subst (F.subst ![a, b]) :=
    MvPowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hF).const hab _
  simpa [MvPowerSeries.subst_add hab, MvPowerSeries.subst_mul hab, h_comm,
    MvPowerSeries.subst_X hab] using congrArg (MvPowerSeries.subst ![a, b]) h_univ

/-- The exponential of a finite sum of substitutable series is the product of their
exponentials. -/
theorem subst_exp_sum {ι : Type*} {s : Finset ι} {f : ι → MvPowerSeries σ A}
    (hf : ∀ i ∈ s, HasSubst (f i)) :
    (exp A).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (exp A).subst (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [subst_zero_eq_C_constantCoeff]
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs j (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    have hsum : HasSubst (∑ j ∈ s, f j) := (HasSubst.ideal (S := A)).sum_mem hfs
    rw [Finset.sum_insert hi, Finset.prod_insert hi, subst_exp_add hfi hsum, ih hfs]

end PowerSeries
