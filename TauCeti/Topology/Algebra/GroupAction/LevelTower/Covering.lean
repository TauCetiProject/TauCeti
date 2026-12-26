/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Topology.Algebra.GroupAction.LevelTower.Basic
public import TauCeti.Topology.Covering.IsFiniteCover
import TauCeti.GroupTheory.DoubleCoset.Fiber
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Covering

/-!
# The transition maps of a level tower are finite coverings

Let a group `G` with a topology act on a space `X`, and let `H ≤ K` be subgroups of `G`. This file
shows that the projection `X ⧸ H → X ⧸ K` of orbit spaces, a transition map of the tower
`TauCeti.levelTower`, is a covering map with `[K : H]` sheets when `K` is compact and acts
continuously on `X`, `H` is open in `K`, `X` is Hausdorff, and the stabilizers in `K` of the points
of `X` lie in `H`. The last condition holds for all levels when `G` acts freely
(`IsCancelSMul.stabilizer_eq_bot`). Nothing is asked of the action of the elements of `G` outside
`K`, and the multiplication of `K` need not be continuous.

Compactness of `K` and the Hausdorff property of `X` make the continuous action of `K` proper. If
`X` is nonempty, the open subgroup `H` then has finite index in `K`, because `K` is compact and `H`
contains a stabilizer (`ProperSMul.finiteIndex_of_isOpen_of_stabilizer_le`). The covering is an
instance of `TauCeti.isFiniteCover_map_of_le_orbitRel`, for proper actions and open subgroups of
finite index.
If moreover `H` is normal in `K`, then `X ⧸ H` is a torsor over `X ⧸ K` for the finite group
`K ⧸ H`, by `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel`.

Neither the Hausdorff property nor the condition on stabilizers can be dropped. For `H` trivial and
`K = X` the group with two elements, acting on itself by translation, the action is free, but if `X`
carries the indiscrete topology the projection from `X` to a point is not a covering map. For the
sign action of `K = {1, -1}` on `ℝ` and `H` trivial, the projection `ℝ → ℝ ⧸ {1, -1}` is not a
covering map at the fixed point `0`.

## Main results

* `TauCeti.isFiniteCover_levelTower_map`, `TauCeti.natCard_fiber_levelTower_map`: the transition
  maps of a level tower are finite covers, of degree the relative index.
* `TauCeti.isQuotientCoveringMap_levelTower_map`: a transition map from a normal level is a torsor
  for the quotient group.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326, for the towers of moduli of local shtukas, which have this shape.
* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), Lemma 10.13: for a torsor
  under a locally profinite group, the transition maps between the quotients by open subgroups are
  finite étale when the index is finite.
-/

public section

open MulAction Topology

namespace TauCeti

section Tower

open CategoryTheory

universe u

variable {G ι : Type*} (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X] [Preorder ι]
  {H : ι → Subgroup G}

/-- **The transition maps of a level tower are finite covers.** Let `H j` be a compact level
which acts continuously on the Hausdorff space `X`, and let `H i` be a level which is open in `H j`
and contains the stabilizers in `H j` of all points, as it does when the action is free. Then
`X ⧸ H i → X ⧸ H j` is a finite cover. -/
theorem isFiniteCover_levelTower_map [TopologicalSpace G] [T2Space X] (hmono : Monotone H)
    {i j : ι} (f : i ⟶ j) [ContinuousSMul (H j) X]
    (hopen : IsOpen ((H i).subgroupOf (H j) : Set (H j))) (hcomp : IsCompact (H j : Set G))
    (hstab : ∀ x : X, stabilizer (H j) x ≤ (H i).subgroupOf (H j)) :
    IsFiniteCover ((levelTower X hmono).map f) := by
  have := isCompact_iff_compactSpace.1 hcomp
  have := properSMul_of_compactSpace (H j) X
  rw [coe_levelTower_map]
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
  · have hempty (q : MulAction.orbitRel.Quotient (H j) X) : False := isEmptyElim q
    exact ⟨fun q ↦ (hempty q).elim, fun q ↦ (hempty q).elim, fun q ↦ (hempty q).elim⟩
  have := ProperSMul.finiteIndex_of_isOpen_of_stabilizer_le hopen (hstab x)
  have : (H i).IsFiniteRelIndex (H j) := ⟨Subgroup.FiniteIndex.index_ne_zero⟩
  exact isFiniteCover_map_of_le_orbitRel (hmono f.le) hopen hstab

/-- **A transition map from a normal level is a torsor.** Let `H j` be a compact level which acts
continuously on the Hausdorff space `X`, and let `H i` be a level which is open and normal in `H j`
and contains the stabilizers in `H j` of all points. Then `X ⧸ H i → X ⧸ H j` is a torsor for the
group `H j ⧸ H i`, which acts on `X ⧸ H i` by translating representatives
(`TauCeti.MulAction.orbitRelQuotientSubgroupOf_smul_mk`). -/
theorem isQuotientCoveringMap_levelTower_map [TopologicalSpace G] [T2Space X] (hmono : Monotone H)
    {i j : ι} (f : i ⟶ j) [ContinuousSMul (H j) X] [((H i).subgroupOf (H j)).Normal]
    (hopen : IsOpen ((H i).subgroupOf (H j) : Set (H j))) (hcomp : IsCompact (H j : Set G))
    (hstab : ∀ x : X, stabilizer (H j) x ≤ (H i).subgroupOf (H j)) :
    letI : MulAction (H j ⧸ (H i).subgroupOf (H j)) ((levelTower X hmono).obj i) :=
      MulAction.orbitRelQuotientSubgroupOfMulAction (X := X) (hmono f.le)
    IsQuotientCoveringMap ((levelTower X hmono).map f) (H j ⧸ (H i).subgroupOf (H j)) := by
  have := isCompact_iff_compactSpace.1 hcomp
  have := properSMul_of_compactSpace (H j) X
  rw [coe_levelTower_map]
  exact isQuotientCoveringMap_map_of_le_orbitRel (hmono f.le) hopen hstab

/-- **The degree of a transition map of a level tower.** If `H i` contains the stabilizers in
`H j` of the points of an `H j`-orbit `q`, then the fibre over `q` of the transition map from the
level `i` to the level `j` has `[H j : H i]` points. No topology is involved, and both sides are `0`
when the index is infinite. -/
theorem natCard_fiber_levelTower_map (hmono : Monotone H) {i j : ι} (f : i ⟶ j)
    (q : MulAction.orbitRel.Quotient (H j) X)
    (hstab : ∀ x ∈ q.orbit, stabilizer (H j) x ≤ (H i).subgroupOf (H j)) :
    Nat.card ((levelTower X hmono).map f ⁻¹' {q}) = (H i).relIndex (H j) := by
  rw [coe_levelTower_map]
  exact natCard_preimage_map_of_le_orbitRel_of_stabilizer_le (hmono f.le) q hstab

end Tower

end TauCeti
