/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.LevelTower.Limit
public import TauCeti.Topology.Covering.Quotient
import TauCeti.GroupTheory.DoubleCoset.Fiber
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Covering

/-!
# The transition maps of a level tower are finite coverings

Let a topological group `G` act continuously on a space `X`, and let `H ≤ K` be subgroups of `G`.
This file shows that the projection `X ⧸ H → X ⧸ K` of orbit spaces, a transition map of the tower
`TauCeti.levelTower`, is a covering map with `[K : H]` sheets when `K` is compact, `H` is open, `X`
is Hausdorff, and the stabilizers in `K` of the points of `X` lie in `H`. The last condition holds
for all levels when `G` acts freely (`IsCancelSMul.stabilizer_eq_bot`).

Compactness of `K` and the Hausdorff property of `X` only serve to make the continuous action of `K`
proper. The covering is an instance of `TauCeti.isFiniteCover_map_of_le_orbitRel`, for proper
actions. If moreover `H` is normal in `K`, then `X ⧸ H` is a torsor over `X ⧸ K` for the finite
group `K ⧸ H`, by `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le` for the action of
`K`.

Neither the Hausdorff property nor the condition on stabilizers can be dropped. For `H` trivial and
`K = X` the group with two elements, acting on itself by translation, the action is free, but if `X`
carries the indiscrete topology the projection from `X` to a point is not a covering map. For the
sign action of `K = {1, -1}` on `ℝ` and `H` trivial, the projection `ℝ → ℝ ⧸ {1, -1}` is not a
covering map at the fixed point `0`.

## Main results

* `TauCeti.isFiniteCover_levelTower_map`, `TauCeti.natCard_fiber_levelTower_map`: the transition
  maps of a level tower are finite covers, of degree the relative index.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326, for the towers of moduli of local shtukas, which have this shape.
-/

public section

open MulAction Topology

namespace TauCeti

section Tower

open CategoryTheory

universe u

variable {G ι : Type*} (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X] [Preorder ι]
  {H : ι → Subgroup G}

/-- **The transition maps of a level tower are finite covers.** This holds for a continuous action
on a Hausdorff space, from an open level `H i` to a compact level `H j` when `H i` contains the
stabilizers in `H j` of all points; for instance when the action is free. -/
theorem isFiniteCover_levelTower_map [TopologicalSpace G] [SeparatelyContinuousMul G]
    [ContinuousSMul G X] [T2Space X] (hmono : Monotone H) {i j : ι} (f : i ⟶ j)
    (hopen : IsOpen (H i : Set G)) (hcomp : IsCompact (H j : Set G))
    (hstab : ∀ x : X, stabilizer (H j) x ≤ (H i).subgroupOf (H j)) :
    IsFiniteCover ((levelTower X hmono).map f) := by
  have := isCompact_iff_compactSpace.1 hcomp
  have := properSMul_of_compactSpace (H j) X
  have := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hopen hcomp
  rw [coe_levelTower_map]
  exact isFiniteCover_map_of_le_orbitRel (hmono f.le) hopen hstab

/-- **The degree of a transition map of a level tower.** If `H i` contains the stabilizers in
`H j` of all points, then every fibre of the transition map from the level `i` to the level `j` has
`[H j : H i]` points. No topology is involved, and both sides are `0` when the index is
infinite. -/
theorem natCard_fiber_levelTower_map (hmono : Monotone H) {i j : ι} (f : i ⟶ j)
    (hstab : ∀ x : X, stabilizer (H j) x ≤ (H i).subgroupOf (H j))
    (q : (levelTower X hmono).obj j) :
    Nat.card ((levelTower X hmono).map f ⁻¹' {q}) = (H i).relIndex (H j) := by
  rw [coe_levelTower_map]
  exact natCard_preimage_map_of_le_orbitRel_of_stabilizer_le (hmono f.le) hstab q

end Tower

end TauCeti
