/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Divisors of an element in an integral extension

Let `B` be a domain, integral and torsion-free over an integrally closed domain `A`, and let `d ∈ B`
divide an element `a ∈ A`. The constant coefficient `c` of the minimal polynomial of `d` over `A`
divides `a ^ n`, where `n` is the degree of that polynomial.

Up to sign, `c` is the norm of `d` from `K(d)` to the fraction field `K` of `A`. The cofactor
`a / d` is integral over `A`, so its norm lies in `A`, and `c` divides the norm `a ^ n` of `a`.

## Main results

* `minpoly.coeff_zero_dvd_pow_natDegree`: if `d ∣ a`, then the constant coefficient of
  `minpoly A d` divides `a ^ (minpoly A d).natDegree`.
-/

public section

open scoped IntermediateField

variable {A B : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B]
  [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]

attribute [local instance] FractionRing.liftAlgebra

/-- If `d` divides `a ∈ A` in an integral extension `B` of `A`, the constant coefficient of the
minimal polynomial of `d` over `A` divides `a ^ n` in `A`, where `n` is the degree of that
polynomial. -/
theorem minpoly.coeff_zero_dvd_pow_natDegree {a : A} {d : B} (h : d ∣ algebraMap A B a) :
    (minpoly A d).coeff 0 ∣ a ^ (minpoly A d).natDegree := by
  let K := FractionRing A
  let L := FractionRing B
  have hBL := IsFractionRing.injective B L
  have hdint : IsIntegral A d := Algebra.IsIntegral.isIntegral d
  obtain ⟨e, he⟩ := h
  rcases eq_or_ne d 0 with rfl | hd
  · have ha : a = 0 := FaithfulSMul.algebraMap_injective A B (by rw [he, zero_mul, map_zero])
    rw [ha, zero_pow (minpoly.natDegree_pos hdint).ne']
    exact dvd_zero _
  let x : L := algebraMap B L d
  have hx : IsIntegral K x := (hdint.map (IsScalarTower.toAlgHom A B L)).tower_top
  have hx0 : x ≠ 0 := (map_ne_zero_iff _ hBL).mpr hd
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  -- The cofactor `e` lies in `K(d)`, and is integral over `A` there.
  have hxe : algebraMap K L (algebraMap A K a) = x * algebraMap B L e := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B L, he, map_mul]
  let y : K⟮x⟯ := algebraMap K K⟮x⟯ (algebraMap A K a) / IntermediateField.AdjoinSimple.gen K x
  have hy : algebraMap K⟮x⟯ L y = algebraMap B L e := by
    rw [map_div₀, IntermediateField.AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
      hxe, mul_div_cancel_left₀ _ hx0]
  have := IsScalarTower.to₁₃₄ A K K⟮x⟯ L
  have hyint : IsIntegral A y := by
    rw [← isIntegral_algebraMap_iff (B := L), hy]
    exact (Algebra.IsIntegral.isIntegral e).map (IsScalarTower.toAlgHom A B L)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm K hyint)
  have hprod : IntermediateField.AdjoinSimple.gen K x * y =
      algebraMap K K⟮x⟯ (algebraMap A K a) := by
    refine mul_div_cancel₀ _ fun h0 ↦ hx0 ?_
    rw [← IntermediateField.AdjoinSimple.algebraMap_gen K x, h0, map_zero]
  -- Take norms from `K(d)` to `K`.
  have hnorm := congrArg (Algebra.norm K) hprod
  rw [map_mul, ← IntermediateField.adjoin.powerBasis_gen hx,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, IntermediateField.adjoin.powerBasis_gen hx,
    IntermediateField.minpoly_gen K x, minpoly.isIntegrallyClosed_eq_field_fractions K L hdint,
    Polynomial.coeff_map, ← hb, Algebra.norm_algebraMap] at hnorm
  have hdeg : Module.finrank K K⟮x⟯ = (minpoly A d).natDegree := by
    rw [IntermediateField.adjoin.finrank hx,
      minpoly.isIntegrallyClosed_eq_field_fractions K L hdint, (minpoly.monic hdint).natDegree_map]
  rw [hdeg] at hnorm
  refine ⟨(-1) ^ (IntermediateField.adjoin.powerBasis hx).dim * b, IsFractionRing.injective A K ?_⟩
  simp only [map_mul, map_pow, map_neg, map_one, ← hnorm]
  ring
