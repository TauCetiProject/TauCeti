/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.RingTheory.HahnSeries.Addition

/-!
# Hahn series monomials

Mathlib's `HahnSeries.ofFinsuppLinearMap` views a finitely supported function `Γ →₀ V` as a Hahn
series. This file records that it sends `Finsupp.single a v` to the monomial
`HahnSeries.single a v`, which reduces computations with finitely supported series, such as
polynomial loops, to monomials.

The coefficientwise scalar action also commutes with formation of a monomial, truncation keeps the
monomials below the cutoff, and Hahn series over coefficients without additive torsion have no
additive torsion.

## Main results

* `HahnSeries.support_smul_of_ne_zero`: a nonzero scalar preserves support.
* `HahnSeries.orderTop_smul_of_ne_zero`: a nonzero scalar preserves order.
* `HahnSeries.instSMulDistribClass`: the coefficientwise action is semilinear when the action on the
  coefficients is.
-/

public section

/-- Scaling the coefficient of a Hahn monomial scales the whole monomial.
This generalizes the `map_smul'` law of Mathlib's `HahnSeries.single.linearMap`, using
`HahnSeries.map_single` for the zero-preserving coefficient action. -/
@[simp ←]
theorem TauCeti.hahnSeries_single_smul {Γ R V : Type*} [PartialOrder Γ] [Zero V]
    [SMulZeroClass R V] (a : Γ) (r : R) (v : V) :
    HahnSeries.single a (r • v) = r • HahnSeries.single a v := by
  let f := SMulZeroClass.toZeroHom V r
  calc
    HahnSeries.single a (r • v) = (HahnSeries.single a v).map f :=
      (HahnSeries.map_single (a := a) (r := v) f).symm
    _ = r • HahnSeries.single a v := by
      ext b
      simp only [HahnSeries.map_coeff, HahnSeries.coeff_smul, f,
        SMulZeroClass.toZeroHom_apply]

namespace HahnSeries

/-- The coefficientwise action on Hahn series is semilinear when the action on the coefficients
is. -/
instance instSMulDistribClass {Γ G R V : Type*} [PartialOrder Γ] [Zero V] [SMul G R]
    [SMulZeroClass G V] [SMulZeroClass R V] [SMulDistribClass G R V] :
    SMulDistribClass G R (HahnSeries Γ V) where
  smul_distrib_smul g r x := by
    ext a
    simp only [coeff_smul, smul_distrib_smul]

/-- Multiplication by a nonzero scalar preserves the support of a Hahn series. -/
@[simp]
theorem support_smul_of_ne_zero {Γ R V : Type*} [PartialOrder Γ] [Zero R] [Zero V]
    [SMulZeroClass R V] [NoZeroSMulDivisors R V] {c : R} (hc : c ≠ 0) (x : HahnSeries Γ V) :
    (c • x).support = x.support := by
  ext g
  simp only [mem_support, coeff_smul, ne_eq]
  constructor
  · intro h hx
    exact h (by rw [hx, smul_zero])
  · intro hx hcx
    exact hx ((eq_zero_or_eq_zero_of_smul_eq_zero hcx).resolve_left hc)

/-- Multiplication by a nonzero scalar preserves the order of a Hahn series. -/
@[simp]
theorem orderTop_smul_of_ne_zero {Γ R V : Type*} [PartialOrder Γ] [Zero R] [Zero V]
    [SMulZeroClass R V] [NoZeroSMulDivisors R V] {c : R} (hc : c ≠ 0)
    (x : HahnSeries Γ V) :
    (c • x).orderTop = x.orderTop := by
  have hs := support_smul_of_ne_zero hc x
  have hcx : c • x = 0 ↔ x = 0 := by
    rw [← support_eq_empty_iff, hs, support_eq_empty_iff]
  by_cases hx : x = 0
  · simp [hx]
  · rw [orderTop_of_ne_zero (hcx.not.mpr hx), orderTop_of_ne_zero hx]
    simp_rw [hs]

/-- Truncating below `c` leaves a monomial of exponent less than `c` unchanged. -/
theorem truncLT_single_of_lt {Γ R : Type*} [PartialOrder Γ] [DecidableLT Γ] [Zero R] {c i : Γ}
    (h : i < c) (r : R) : truncLT c (single i r) = single i r := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [h]
  · simp [coeff_single_of_ne hj]

variable {Γ R V : Type*} [PartialOrder Γ] [Semiring R] [AddCommMonoid V] [Module R V]

/-- A finitely supported function with a single nonzero value is a monomial. -/
@[simp]
theorem ofFinsuppLinearMap_single (a : Γ) (v : V) :
    ofFinsuppLinearMap R (Finsupp.single a v) = single a v := by
  ext b
  rcases eq_or_ne b a with rfl | h
  · simp
  · simp [h, coeff_single_of_ne]

/-- Hahn series over coefficients without additive torsion have no additive torsion. -/
instance instIsAddTorsionFree {R : Type*} [AddMonoid R] [IsAddTorsionFree R] :
    IsAddTorsionFree R⟦Γ⟧ :=
  Function.Injective.isAddTorsionFree (AddMonoidHom.pi fun g ↦ coeff.addMonoidHom g)
    coeff_injective

end HahnSeries
