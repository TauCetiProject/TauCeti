/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Pontryagin.CP2.Bundle
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.HyperplaneClass

/-!
# The first Pontryagin class of the native hyperplane sum on CP²

Here `H` is the actual bundle `twistCore (n := 2) 1`. The compatible metric retains
its native fibre and total-space topologies, and the tensor complexification uses the
native complexification topology. The two equal summands exhibit the Whitney cross-term.
-/

public section

noncomputable section

open Bundle Module CategoryTheory MonoidalCategory TauCeti
open scoped LinearAlgebra.Projectivization TauCeti.Complexification TauCeti.ComplexManifold

namespace Projectivization

attribute [local instance 1100] ModuleCat.instLinear
local notation "X" => ℙ ℂ (Fin 3 → ℂ)

/-- On the canonical complex fundamental class of native CP², the first Pontryagin class
of the actual underlying real bundle `H ⊕ H` evaluates to `+2`. -/
theorem evalFundamentalClass_hyperplaneSumCP2PontryaginULift :
    ((((complexManifoldOrientation (Fin (1 + 1) → ℂ) X).reindex
        (finCongr (by rw [finrank_fin_fun]))).toHomologicalOrientation (n := 2 * 1 + 1)
          (by rw [finrank_real_of_complex, finrank_fin_fun])).evalFundamentalClass
        (by rw [finrank_real_of_complex, finrank_fin_fun]) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id X) hyperplaneSumCP2PontryaginULift).down = 2 := by
  rw [hyperplaneSumCP2PontryaginULift_eq_firstChernClass, ← hyperplaneClass_def 2, map_add]
  change _ + _ = (2 : ℤ)
  rw [evalFundamentalClass_degreeTwoCupMultilinear_hyperplaneClass 1]
  norm_num

end Projectivization
