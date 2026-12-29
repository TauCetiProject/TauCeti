/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import TauCeti.RingTheory.UniqueFactorizationDomain.JointlyRelPrime
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Families without a common factor in an integral extension

Let `B` be a domain, integral and torsion-free over a unique factorization domain `A`; the second
condition says that `A → B` is injective. Elements of `A` without a common factor have no common
factor in `B` either. Geometrically, a finite dominant morphism to a factorial variety does not map
a hypersurface into a closed subset of codimension two.

Let `c` be the constant coefficient of the minimal polynomial over `A` of a common divisor `d ∈ B`
of the elements `f i ∈ A`. Up to sign, `c` is the norm of `d` from `K(d)` to the fraction field `K`
of `A`. The cofactors `f i / d` are integral over `A`, so `c` divides the norms `f i ^ [K(d) : K]`
of the `f i` in `A`, and hence it is a unit. It is also a multiple of `d` in `B`.

## Main results

* `TauCeti.IsJointlyRelPrime.algebraMap_of_isIntegral`: a family without a common factor in `A` has
  no common factor in `B`.
-/

public section

open scoped IntermediateField

namespace TauCeti

variable {ι A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B]
  [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]

attribute [local instance] FractionRing.liftAlgebra

/-- If `d` divides `a ∈ A` in an integral extension `B` of `A`, the constant coefficient of the
minimal polynomial of `d` divides a power of `a` in `A`. -/
private theorem exists_coeff_zero_minpoly_dvd_pow {a : A} {d : B} (h : d ∣ algebraMap A B a) :
    ∃ n, (minpoly A d).coeff 0 ∣ a ^ n := by
  let K := FractionRing A
  let L := FractionRing B
  have hBL := IsFractionRing.injective B L
  obtain ⟨e, he⟩ := h
  rcases eq_or_ne d 0 with rfl | hd
  · have ha : a = 0 := FaithfulSMul.algebraMap_injective A B (by rw [he, zero_mul, map_zero])
    exact ⟨1, by simp [ha]⟩
  have hdint : IsIntegral A d := Algebra.IsIntegral.isIntegral d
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
  refine ⟨Module.finrank K K⟮x⟯, (-1) ^ (IntermediateField.adjoin.powerBasis hx).dim * b,
    IsFractionRing.injective A K ?_⟩
  simp only [map_mul, map_pow, map_neg, map_one, ← hnorm]
  ring

/-- **An integral extension creates no common factors.** If elements of a unique factorization
domain `A` have no common factor, they have none in a domain `B` which is integral and torsion-free
over `A`. -/
theorem IsJointlyRelPrime.algebraMap_of_isIntegral {f : ι → A} (hf : IsJointlyRelPrime f) :
    IsJointlyRelPrime fun i ↦ algebraMap A B (f i) := by
  refine isJointlyRelPrime_iff.mpr fun d hd ↦ ?_
  have hu : IsUnit ((minpoly A d).coeff 0) :=
    hf.isUnit_of_forall_dvd_pow fun i ↦ exists_coeff_zero_minpoly_dvd_pow (hd i)
  refine isUnit_of_dvd_unit ?_ (hu.map (algebraMap A B))
  have hroot : ((minpoly A d).map (algebraMap A B)).IsRoot d := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  simpa only [Polynomial.coeff_map] using hroot.dvd_coeff_zero

end TauCeti
