/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Continuous families of linear maps out of a finite projective module

Let `M` be a finite projective module over a topological commutative semiring `R`, and `N` a module
with its module topology. The module topology on `M →ₗ[R] N` is the topology of pointwise
convergence: a family of linear maps is continuous exactly when its value on each vector is
(`IsModuleTopology.continuous_linearMap_iff_forall_apply`). No topology on `M` is involved. For
endomorphisms of a module with a finite basis it suffices to test the basis vectors, see
`Module.Basis.continuous_iff_apply`.

The joint continuity of `(x, m) ↦ f x m`, when `M` has its module topology, is tested in the same
way, see `IsModuleTopology.continuous_linearMap_apply_iff_of_projective`.
-/

public section

namespace IsModuleTopology

/-- **Continuity of a family of linear maps, on each vector.** Let `M` be a finite projective module
and `N` a module with its module topology. A family of linear maps `M → N` is continuous, for the
module topology on `M →ₗ[R] N`, exactly when its value on each vector is continuous. -/
theorem continuous_linearMap_iff_forall_apply {R M N X : Type*} [CommSemiring R]
    [TopologicalSpace R] [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]
    [TopologicalSpace (M →ₗ[R] N)] [IsModuleTopology R (M →ₗ[R] N)] [TopologicalSpace X]
    (f : X → M →ₗ[R] N) :
    Continuous f ↔ ∀ m, Continuous fun x ↦ f x m := by
  have : ContinuousAdd N := IsModuleTopology.toContinuousAdd R N
  have : ContinuousAdd (M →ₗ[R] N) := IsModuleTopology.toContinuousAdd R _
  refine ⟨fun hf m ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, LinearMap.applyₗ_apply_apply] using
      (IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ (R := R) (M₂ := N) m)).comp hf
  obtain ⟨n, v, φ, hv⟩ := TauCeti.exists_sum_dual_smul_eq (R := R) (M := M)
  -- A linear map `g` is `∑ j, φ j • g (v j)`, which depends linearly on the values `g (v j)`.
  refine (continuous_finsetSum Finset.univ fun j _ ↦ (IsModuleTopology.continuous_of_linearMap
    (LinearMap.smulRightₗ (φ j))).comp (h (v j))).congr fun x ↦ LinearMap.ext fun m ↦ ?_
  simpa using congrArg (f x) (hv m)

end IsModuleTopology
