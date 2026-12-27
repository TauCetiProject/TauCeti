/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import TauCeti.RingTheory.Ideal.Operations

/-!
# The integral trace on extended ideals and at `1`

Mathlib's `Algebra.intTrace A B` is the trace of a finite extension of integrally closed domains
`B / A`, restricted from the fraction fields to the rings themselves. This file records that it
is compatible with the ideals of the base: the trace carries the extended ideal `p · B` of an
ideal `p` of `A` back into `p`. This is the case of the trace of the general fact
`LinearMap.apply_mem_of_mem_smul_top`, that an `A`-linear functional carries `p • B` into `p`,
since `p • B` is the extended ideal `p · B`. It also records the value of the trace at `1`, the
degree `[Frac B : Frac A]`.

This is the elementary half of the computation of the trace of an ideal of `B`. The other half,
which reads the exact image off the different ideal, is in
`TauCeti.RingTheory.DedekindDomain.Different.Trace`.

## Main results

* `Algebra.intTrace_mem_of_mem_map`: `Tr(p · B) ⊆ p`.
* `Algebra.intTrace_one`: `Tr(1) = [Frac B : Frac A]`.
-/

public section

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace Algebra

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [IsIntegrallyClosed B]
variable [Module.Finite A B] [Module.IsTorsionFree A B]

/-- The integral trace carries the extended ideal `p · B` of an ideal `p` of the base ring back
into `p`: it is an `A`-linear functional on `B`, and `p · B = p • B`. -/
theorem intTrace_mem_of_mem_map {p : Ideal A} {x : B} (hx : x ∈ p.map (algebraMap A B)) :
    intTrace A B x ∈ p :=
  (intTrace A B).apply_mem_of_mem_smul_top (by rwa [Ideal.smul_top_eq_map])

variable (A B) in
/-- **The integral trace of `1` is the degree**: `Tr_{B/A}(1) = [Frac B : Frac A]`. -/
@[simp]
theorem intTrace_one :
    intTrace A B 1 = (Module.finrank (FractionRing A) (FractionRing B) : A) := by
  apply IsFractionRing.injective A (FractionRing A)
  rw [algebraMap_intTrace_fractionRing, map_one, map_natCast,
    ← map_one (algebraMap (FractionRing A) (FractionRing B)), trace_algebraMap,
    nsmul_eq_mul, mul_one]

end Algebra
