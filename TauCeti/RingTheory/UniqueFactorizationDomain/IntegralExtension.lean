/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.UniqueFactorizationDomain.JointlyRelPrime
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-!
# Families without a common factor in a finite extension

Let `B` be an integrally closed domain, finite over a unique factorization domain `A`. Elements of
`A` without a common factor have no common factor in `B` either. Geometrically, a finite morphism
between normal varieties does not map a hypersurface into a closed subset of codimension two.

The norm of a common divisor `d ∈ B` of the elements `f i ∈ A` divides the powers `f i ^ [B : A]`,
so each prime factor of the norm is a common factor of the `f i`. Hence the norm is a unit, and it
is a multiple of `d`.

## Main results

* `TauCeti.IsJointlyRelPrime.algebraMap_of_finite`: a family without a common factor in `A` has no
  common factor in `B`.
-/

public section

namespace TauCeti

variable {ι A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B]
  [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]

attribute [local instance] FractionRing.liftAlgebra

/-- **A finite extension creates no common factors.** If elements of a unique factorization domain
`A` have no common factor, they have none in an integrally closed domain `B` finite over `A`. -/
theorem IsJointlyRelPrime.algebraMap_of_finite {f : ι → A} (hf : IsJointlyRelPrime f) :
    IsJointlyRelPrime fun i ↦ algebraMap A B (f i) := by
  refine isJointlyRelPrime_iff.mpr fun d hd ↦ ?_
  have : FiniteDimensional (FractionRing A) (FractionRing B) :=
    .of_isLocalization A B (nonZeroDivisors A)
  have hnorm (a : A) : Algebra.intNorm A B (algebraMap A B a) =
      a ^ Module.finrank (FractionRing A) (FractionRing B) := by
    apply FaithfulSMul.algebraMap_injective A (FractionRing A)
    rw [Algebra.algebraMap_intNorm_fractionRing, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A (FractionRing A), Algebra.norm_algebraMap, map_pow]
  have hdvd (i : ι) : Algebra.intNorm A B d ∣
      f i ^ Module.finrank (FractionRing A) (FractionRing B) :=
    hnorm (f i) ▸ map_dvd (Algebra.intNorm A B) (hd i)
  suffices IsUnit (Algebra.intNorm A B d) from
    isUnit_of_dvd_unit (Algebra.dvd_algebraMap_intNorm_self A B d) (this.map (algebraMap A B))
  by_contra hu
  obtain ⟨i, hi⟩ := hf.exists_ne_zero
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu
    (ne_zero_of_dvd_ne_zero (pow_ne_zero _ hi) (hdvd i))
  exact hp.not_isUnit <| hf.isUnit_of_forall_dvd fun j ↦
    hp.prime.dvd_of_dvd_pow (hpd.trans (hdvd j))

end TauCeti
