/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic

/-!
# Continuity of the action on a restricted representation

If a topological group `G` acts continuously on a representation `X`, then `H` acts continuously on
the restriction of `X` along a continuous homomorphism `H → G`.

## Main results

* `TopRep.continuousSMul_res`: the action of `H` on `TopRep.res φ X` is continuous.
-/

public section

namespace TopRep

attribute [local instance] distribMulAction

variable {R G H : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H]

/-- **The restriction of a continuous action along a continuous homomorphism is continuous.** This
is stated for the action `TopRep.distribMulAction`, which is not a global instance, so it is not a
global instance either. -/
theorem continuousSMul_res (φ : H →ₜ* G) (X : TopRep R G) [ContinuousSMul G X.V] :
    ContinuousSMul H (res (φ : H →* G) X).V :=
  -- the action of `h` on `res φ X` is that of `φ h` on `X`, by the definition of `TopRep.res`
  ⟨(continuous_smul (M := G) (X := X.V)).comp (φ.continuous.prodMap continuous_id)⟩

end TopRep
