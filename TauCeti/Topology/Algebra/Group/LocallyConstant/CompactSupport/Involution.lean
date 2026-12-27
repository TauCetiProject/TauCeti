/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Star
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport.MapCoeff

/-!
# The star involution on locally constant functions with compact support

Let `G` be a group with a topology for which inversion is continuous, and `A` a commutative star
ring. The involution of `C_c^∞(G, A)` is the conjugate-linear map `f ↦ f^*`,
`f^*(x) = star (f x⁻¹)`.

## Main definitions

* `LocallyConstant.compactlySupported.involution A G`: the conjugate-linear map `f ↦ f^*`.

## Main results

* `LocallyConstant.compactlySupported.involution_apply`: `f^*(x) = star (f x⁻¹)`.
* `LocallyConstant.compactlySupported.involution_involution`: `f^** = f`.
-/

public section

namespace LocallyConstant.compactlySupported

variable (A G : Type*) [CommSemiring A] [StarRing A] [Group G] [TopologicalSpace G]
  [ContinuousInv G]

/-- The **involution** `f ↦ f^*`, `f^*(x) = star (f x⁻¹)`, of the locally constant functions with
compact support on a topological group, a conjugate-linear map. -/
noncomputable def involution : compactlySupported A G A →ₗ⋆[A] compactlySupported A G A :=
  (compactlySupported.map (starRingEnd A).toSemilinearMap).comp
    (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)).toLinearMap

variable {A G}

/-- The involution is inversion followed by the star operation on the values. -/
theorem involution_eq_map_congrLeftₗ (f : compactlySupported A G A) :
    involution A G f = compactlySupported.map (starRingEnd A).toSemilinearMap
      (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f) :=
  (rfl)

@[simp]
theorem involution_apply (f : compactlySupported A G A) (x : G) :
    (involution A G f : LocallyConstant G A) x =
      starRingEnd A ((f : LocallyConstant G A) x⁻¹) := by
  simp [involution_eq_map_congrLeftₗ]

@[simp]
theorem involution_involution (f : compactlySupported A G A) :
    involution A G (involution A G f) = f :=
  compactlySupported.ext fun x ↦ by simp

end LocallyConstant.compactlySupported
