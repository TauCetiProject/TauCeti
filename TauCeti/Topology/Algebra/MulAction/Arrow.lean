/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.Defs

/-!
# The action on functions on a discrete space

If a group `G` acts on a set `E`, it acts on the functions `E → B` by `(g • c) a = c (g⁻¹ • a)`,
Mathlib's `arrowAction`. When `E` is discrete and `G` acts continuously on it, the action on
`E → B` with the product topology is jointly continuous, for every space `B`. For finite `B` this
makes the colourings of `E` a compact space with a continuous action of `G`.

## Main results

* `TauCeti.continuousSMul_arrowAction`: the action of `G` on `E → B` is jointly continuous.
-/

public section

namespace TauCeti

/-- If `G` acts continuously on a discrete space `E`, then its action `(g • c) a = c (g⁻¹ • a)` on
the functions `E → B` is jointly continuous for the product topology. -/
theorem continuousSMul_arrowAction {G E B : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    [MulAction G E] [TopologicalSpace E] [DiscreteTopology E] [ContinuousSMul G E]
    [TopologicalSpace B] :
    letI := arrowAction (G := G) (A := E) (B := B)
    ContinuousSMul G (E → B) := by
  let _ := arrowAction (G := G) (A := E) (B := B)
  refine ⟨continuous_pi fun a => ?_⟩
  -- the value at `a` is evaluation of `c` at the point `g⁻¹ • a` of the discrete space `E`
  have heval : Continuous fun p : E × (E → B) => p.2 p.1 :=
    continuous_prod_of_discrete_left.2 continuous_apply
  exact heval.comp ((continuous_fst.inv.smul continuous_const).prodMk continuous_snd)

end TauCeti
