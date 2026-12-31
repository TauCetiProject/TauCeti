/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.Defs
import TauCeti.Algebra.Group.Action.End

/-!
# The action on functions out of a discrete space

A group `G` acting on `A` acts on the functions `A → B` by `(g • f) a = f (g⁻¹ • a)`, Mathlib's
`arrowAction`. When `A` is discrete and `G` acts on it continuously, this action is jointly
continuous for the topology of pointwise convergence on `A → B`. For finite discrete `B` the space
`A → B` is then a compact space of colourings of `A` on which `G` acts continuously.

## Main results

* `TauCeti.continuousSMul_arrowAction`: the joint continuity of the action.
-/

public section

namespace TauCeti

/-- If `G` acts continuously on a discrete space `A`, the action `(g • f) a = f (g⁻¹ • a)` of `G` on
`A → B` is jointly continuous. -/
theorem continuousSMul_arrowAction {G A B : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    [TopologicalSpace A] [DiscreteTopology A] [MulAction G A] [ContinuousSMul G A]
    [TopologicalSpace B] :
    letI := arrowAction (G := G) (A := A) (B := B)
    ContinuousSMul G (A → B) := by
  let := arrowAction (G := G) (A := A) (B := B)
  refine ⟨continuous_pi fun a => ?_⟩
  simp only [arrowAction_smul_apply]
  have heval : Continuous fun p : A × (A → B) => p.2 p.1 :=
    continuous_prod_of_discrete_left.2 continuous_apply
  exact heval.comp ((continuous_fst.inv.smul continuous_const).prodMk continuous_snd)

end TauCeti
