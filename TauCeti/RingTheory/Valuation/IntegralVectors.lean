/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Vectors with integral coordinates over a valuation subring

A family of linear tests on a module over a valuation subring cuts out the submodule of
vectors whose test values belong to the subring. The tests need not be independent, so one
can use all coordinates of several maps at once.
-/

public section

namespace ValuationSubring

variable {K V : Type*} [Field K] (A : ValuationSubring K) [AddCommMonoid V] [Module A V]
  {I : Sort*}

/-- The submodule of vectors whose coordinates in the family `a` lie in `A`. -/
def integralVectors (a : I → V →ₗ[A] K) : Submodule A V :=
  ⨅ i, (LinearMap.range (Algebra.linearMap A K)).comap (a i)

/-- A vector is integral in a family of coordinates if every coordinate belongs to `A`. -/
@[simp] theorem mem_integralVectors_iff (a : I → V →ₗ[A] K) {v : V} :
    v ∈ A.integralVectors a ↔ ∀ i, a i v ∈ A := by
  simp only [integralVectors, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_range,
    Algebra.linearMap_apply, algebraMap_apply, ← Set.mem_range, Subtype.range_coe_subtype,
    Set.mem_ofPred_eq]

/-- Pulling back the integral submodule amounts to composing each coordinate with the map. -/
@[simp] theorem comap_integralVectors {U : Type*} [AddCommMonoid U] [Module A U]
    (a : I → U →ₗ[A] K) (f : V →ₗ[A] U) :
    (A.integralVectors a).comap f = A.integralVectors (fun i ↦ (a i).comp f) := by
  ext v
  simp

/-- Testing all coordinates of all blocks at once cuts out the intersection of the integral
submodules for the individual blocks. -/
theorem integralVectors_sigma {J : Type*} {ι : J → Type*} (a : (j : J) → ι j → V →ₗ[A] K) :
    A.integralVectors (fun i : Σ j, ι j ↦ a i.1 i.2) = ⨅ j, A.integralVectors (a j) := by
  ext v
  simp [Sigma.forall]

end ValuationSubring
