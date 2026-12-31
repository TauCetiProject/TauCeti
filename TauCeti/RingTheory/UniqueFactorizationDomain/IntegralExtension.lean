/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import TauCeti.RingTheory.UniqueFactorizationDomain.JointlyRelPrime
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.RingTheory.Norm.Minpoly.Dvd

/-!
# Families without a common factor in an integral extension

Let `B` be a domain, integral and torsion-free over a unique factorization domain `A`; the second
condition says that `A → B` is injective. Elements of `A` without a common factor have no common
factor in `B` either. Geometrically, a finite dominant morphism to a factorial variety does not map
a hypersurface into a closed subset of codimension two.

Let `c` be the constant coefficient of the minimal polynomial over `A` of a common divisor `d ∈ B`
of the elements `f i ∈ A`. It divides a power of each `f i` in `A`
(`minpoly.coeff_zero_dvd_pow_natDegree`), and hence it is a unit. It is also a multiple of `d` in
`B`.

## Main results

* `TauCeti.IsJointlyRelPrime.algebraMap_of_isIntegral`: a family without a common factor in `A` has
  no common factor in `B`.
-/

public section

namespace TauCeti

variable {ι A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B]
  [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]

/-- **An integral extension creates no common factors.** If elements of a unique factorization
domain `A` have no common factor, they have none in a domain `B` which is integral and torsion-free
over `A`. -/
theorem IsJointlyRelPrime.algebraMap_of_isIntegral {f : ι → A} (hf : IsJointlyRelPrime f) :
    IsJointlyRelPrime fun i ↦ algebraMap A B (f i) := by
  refine isJointlyRelPrime_iff.mpr fun d hd ↦ ?_
  have hu : IsUnit ((minpoly A d).coeff 0) :=
    hf.isUnit_of_forall_dvd_pow fun i ↦ ⟨_, minpoly.coeff_zero_dvd_pow_natDegree (hd i)⟩
  refine isUnit_of_dvd_unit ?_ (hu.map (algebraMap A B))
  have hroot : ((minpoly A d).map (algebraMap A B)).IsRoot d := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  simpa only [Polynomial.coeff_map] using hroot.dvd_coeff_zero

end TauCeti
