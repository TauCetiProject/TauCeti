/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Two criteria for nontriviality of a restricted valuation

An integral extension preserves nontriviality on restriction. Without integrality the
restriction can be trivial. For example, the `t`-adic valuation on `K(t)` is trivial
on `K`. A different sufficient condition is that the source is an infinite field and
the target valuation has finite residue field.

Here restriction is along a ring homomorphism of the domains.
`Valuation.RankOne.isNontrivial_restrict` concerns a change of value group.

## Main results

* `Valuation.isNontrivial_comap_algebraMap` treats an integral extension.
* `Valuation.isNontrivial_comap_of_finite_residueField` treats an infinite source field
  and a finite residue field.

## Implementation notes

The proof for integral extensions adapts the vanishing-sum argument of Aaron Liu's
`Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic` in
`Mathlib.RingTheory.Valuation.Algebraic`. That lemma cannot be applied directly, since it needs
the base `K` to be a field, while here `K` is only a commutative ring.

## References

* [A. J. Engler and A. Prestel, *Valued Fields*][engler2005].
-/

public section

namespace Valuation

variable {K L Γ₀ : Type*} [CommRing K] [Ring L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **The restriction of a nontrivial valuation along an integral algebra is nontrivial.** -/
theorem isNontrivial_comap_algebraMap [Algebra.IsIntegral K L] (v : Valuation L Γ₀)
    [v.IsNontrivial] : (v.comap (algebraMap K L)).IsNontrivial := by
  by_contra hcon
  -- a trivial restriction gives every nonzero value on `K` the value `1`
  have htriv (k : K) (hk : v (algebraMap K L k) ≠ 0) : v (algebraMap K L k) = 1 :=
    of_not_not fun h ↦ hcon ⟨k, hk, h⟩
  obtain ⟨x, hx0, hx1⟩ := ‹v.IsNontrivial›.exists_val_nontrivial
  obtain ⟨p, hp, hpx⟩ := Algebra.IsIntegral.isIntegral (R := K) x
  -- in the vanishing sum `p(x) = 0`, two distinct terms share a nonzero value; their
  -- coefficients have value `1`, so two distinct powers of `v x` agree, impossible as
  -- `v x ≠ 0, 1` (adapted from `Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic`)
  rw [Polynomial.eval₂_eq_sum_range] at hpx
  obtain ⟨i, -, j, -, hij, hi, hj, heq⟩ := v.exists_map_eq_of_map_sum_eq_zero
    (Finset.self_mem_range_succ p.natDegree) (by simp [hp.coeff_natDegree, hx0])
    ((congrArg v hpx).trans (map_zero v))
  simp only [map_mul, map_pow] at hi hj heq
  rw [htriv _ (left_ne_zero_of_mul hi), htriv _ (left_ne_zero_of_mul hj), one_mul,
    one_mul] at heq
  exact hij (pow_right_injective₀ (pos_iff_ne_zero.mpr hx0) hx1 heq)

/-- Restricting a valuation with finite residue field along a homomorphism from an
infinite field gives a nontrivial valuation. Indeed, if the image lay in the valuation
ring, reduction would embed the source into the finite residue field. -/
theorem isNontrivial_comap_of_finite_residueField {K L : Type*} [Field K] [Infinite K] [Field L]
    (v : Valuation L Γ₀) [Finite (IsLocalRing.ResidueField v.integer)] (f : K →+* L) :
    (v.comap f).IsNontrivial := by
  apply IsNontrivial_iff_exists_one_lt.mpr
  by_contra! h
  let g : K →+* v.integer := f.codRestrict v.integer fun x ↦ (v.mem_integer_iff _).mpr (h x)
  have := Finite.of_injective _ ((IsLocalRing.residue v.integer).comp g).injective
  exact not_finite K

end Valuation

end
