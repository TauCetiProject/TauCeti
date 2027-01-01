/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Continuous families of endomorphisms of a finite projective module

The endomorphism algebra of a module `M` over a topological commutative semiring carries its module
topology. When `M` is finite projective with its module topology, this is the topology of pointwise
convergence: a family of endomorphisms is continuous exactly when its value on each vector is
(`TauCeti.continuous_moduleEnd_iff_forall_apply`). For a module with a finite basis it suffices to
test the basis vectors, see `Module.Basis.continuous_iff_apply`.
-/

public section

namespace TauCeti

/-- **Continuity of a family of endomorphisms, on each vector.** For a finite projective module `M`
with its module topology, a family of endomorphisms of `M` is continuous, for the module topology on
`Module.End A M`, exactly when its value on each vector is continuous. -/
theorem continuous_moduleEnd_iff_forall_apply {X A M : Type*} [TopologicalSpace X] [CommSemiring A]
    [TopologicalSpace A] [AddCommMonoid M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
    [Module.Finite A M] [Module.Projective A M] (f : X → Module.End A M) :
    Continuous f ↔ ∀ m, Continuous fun x ↦ f x m := by
  have : ContinuousAdd M := IsModuleTopology.toContinuousAdd A M
  have : ContinuousAdd (Module.End A M) := IsModuleTopology.toContinuousAdd A _
  refine ⟨fun hf m ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, LinearMap.applyₗ_apply_apply] using
      (IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ (R := A) (M₂ := M) m)).comp hf
  obtain ⟨n, v, φ, hv⟩ := exists_sum_dual_smul_eq (R := A) (M := M)
  -- An endomorphism `g` is `∑ j, φ j • g (v j)`, which depends linearly on the values `g (v j)`.
  refine (continuous_finsetSum Finset.univ fun j _ ↦ (IsModuleTopology.continuous_of_linearMap
    (LinearMap.smulRightₗ (φ j))).comp (h (v j))).congr fun x ↦ LinearMap.ext fun m ↦ ?_
  simpa using congrArg (f x) (hv m)

end TauCeti
