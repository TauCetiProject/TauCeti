/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Fiber
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import TauCeti.Topology.Algebra.GroupAction.LevelTower.Limit
public import TauCeti.Topology.Algebra.ProperAction.Orbit
public import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The transition maps of a level tower are finite coverings

Let a group `G` act on a space `X`, and let `H ≤ K` be subgroups of `G`. This file shows that the
projection `X ⧸ H → X ⧸ K` of orbit spaces, a transition map of the tower `TauCeti.levelTower`, is a
covering map with `[K : H]` sheets when `K` is compact, `H` is open, `X` is Hausdorff, and the
stabilizers in `K` of the points of `X` lie in `H`. The last condition holds for all levels when `G`
acts freely (`IsCancelSMul.stabilizer_eq_bot`). If moreover `H` is normal in `K`, then `X ⧸ H` is a
torsor over `X ⧸ K` for the finite group `K ⧸ H`; this is the first main result below, for the
action of `K`.

Compactness of `K` and the Hausdorff property of `X` only serve to make the action proper, and the
results are first proved for proper actions. The torsor statement then holds for an open normal
subgroup of any index. The step from normal to general subgroups goes through the normal core `N`
of `H` in `K`: the space `X ⧸ N` is a torsor over `X ⧸ K` for `K ⧸ N`, of which `X ⧸ H` is an
intermediate quotient.

Neither the Hausdorff property nor the condition on stabilizers can be dropped. For `H` trivial and
`K = X` the group with two elements, acting on itself by translation, the action is free, but if `X`
carries the indiscrete topology the projection from `X` to a point is not a covering map. For the
sign action of `K = {1, -1}` on `ℝ` and `H` trivial, the projection `ℝ → ℝ ⧸ {1, -1}` is not a
covering map at the fixed point `0`.

## Main results

* `TauCeti.isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and an
  open normal subgroup `N` containing all stabilizers, `X ⧸ N → X ⧸ G` is a torsor for `G ⧸ N`.
* `TauCeti.isCoveringMap_map_of_le_orbitRel_subgroup_le`: for a proper action of `G` and a subgroup
  `H` with open normal core containing all stabilizers, `X ⧸ H → X ⧸ G` is a covering map.
* `TauCeti.isFiniteCover_map_of_le_orbitRel`: the version for subgroups `H ≤ K` of `G`, with `H`
  open and of finite index in `K`.
* `TauCeti.isFiniteCover_levelTower_map`, `TauCeti.natCard_fiber_levelTower_map`: the transition
  maps of a level tower are finite covers, of degree the relative index.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326, for the towers of moduli of local shtukas, which have this shape.
-/

public section

open MulAction Topology
open scoped Pointwise

namespace TauCeti

section Subgroup

variable {G : Type*} (X : Type*) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [TopologicalSpace X] [MulAction G X] [ProperSMul G X]

/-- **The quotient by a normal subgroup is a torsor over the full quotient.** Let `G` act properly
on `X`, and let `N` be an open normal subgroup containing the stabilizers of all points. Then the
projection `X ⧸ N → X ⧸ G` is a quotient covering map for the residual action of `G ⧸ N`. The index
of `N` may be infinite. -/
theorem isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le {N : Subgroup G} [N.Normal]
    (hN : IsOpen (N : Set G)) (hstab : ∀ x : X, stabilizer G x ≤ N) :
    IsQuotientCoveringMap (Setoid.map_of_le (orbitRel_subgroup_le (α := X) N)) (G ⧸ N) where
  toIsQuotientMap := .of_comp continuous_quot_mk (continuous_map_of_le _) isQuotientMap_quot_mk
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit {p q} := by
    induction p using Quotient.inductionOn with | h x => ?_
    induction q using Quotient.inductionOn with | h y => ?_
    -- `[g] • [y]` is the orbit of `g • y` by definition (`MulAction.orbitRel.Quotient.mk_smul_mk`).
    refine Quotient.eq.trans ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrArg (Quotient.mk _) hg⟩, fun ⟨γ, hγ⟩ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨n, hn⟩ := Quotient.exact hγ
    exact ⟨(n : G)⁻¹ * g, by
      simpa [mul_smul, inv_smul_eq_iff, Subgroup.smul_def] using hn.symm⟩
  disjoint q := by
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨W, hW, hWN⟩ := ProperSMul.mem_nhdsSet_stabilizer_iff.1 (hN.mem_nhdsSet.2 (hstab x))
    refine ⟨_, MulAction.isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hW, fun γ hγ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, w', hw', hww'⟩ := hγ
    obtain ⟨n, hn⟩ := Quotient.exact hww'
    have hng : (n : G) * g ∈ N := hWN ⟨w', ⟨w, hw, (mul_smul _ _ _).trans hn⟩, hw'⟩
    exact (QuotientGroup.eq_one_iff g).2 ((N.mul_mem_cancel_left n.property).1 hng)

/-- **The quotient by a subgroup covers the full quotient.** Let `G` act properly on `X`, and let
`H` be a subgroup containing the stabilizers of all points, whose normal core is open; for instance
an open subgroup of finite index (`OpenSubgroup.isOpen_normalCore`). Then the projection
`X ⧸ H → X ⧸ G` is a covering map. -/
theorem isCoveringMap_map_of_le_orbitRel_subgroup_le {H : Subgroup G}
    (hH : IsOpen (H.normalCore : Set G)) (hstab : ∀ x : X, stabilizer G x ≤ H) :
    IsCoveringMap (Setoid.map_of_le (orbitRel_subgroup_le (α := X) H)) := by
  have hcore := MulAction.forall_stabilizer_le_normalCore_iff.2 hstab
  let q := Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) H.normalCore_le)
  refine (isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le X hH hcore).isCoveringMap_of_comp
    (H := H.map (QuotientGroup.mk' H.normalCore)) (qH := q)
    (.subgroup (isQuotientCoveringMap_map_of_le_orbitRel_subgroup_le X hH hcore)
      (.of_comp continuous_quot_mk (continuous_map_of_le _) isQuotientMap_quot_mk)
      fun {p₁ p₂} ↦ ?_) ?_
  · induction p₁ using Quotient.inductionOn with | h x => ?_
    induction p₂ using Quotient.inductionOn with | h y => ?_
    refine Quotient.eq.trans ⟨fun ⟨h, hh⟩ ↦ ⟨⟨h, h, h.property, rfl⟩, congrArg _ hh⟩, ?_⟩
    rintro ⟨⟨_, h, hh, rfl⟩, hγ⟩
    obtain ⟨n, hn⟩ := Quotient.exact hγ
    refine ⟨⟨(n : G)⁻¹ * h, H.mul_mem (H.inv_mem (H.normalCore_le n.property)) hh⟩, ?_⟩
    simpa [Subgroup.smul_def, mul_smul, inv_smul_eq_iff] using hn.symm
  · ext ⟨x⟩
    rfl

end Subgroup

section Levels

variable {G X : Type*} [Group G] [MulAction G X] {H K : Subgroup G}

/-- **The projection between two levels is a finite cover.** Let `H ≤ K` be subgroups of `G`, with
`H` open and of finite index in `K`. If `K` acts properly on `X` and `H` contains the stabilizers in
`K` of all points, then the projection `X ⧸ H → X ⧸ K` is a finite cover. -/
theorem isFiniteCover_map_of_le_orbitRel [TopologicalSpace G] [SeparatelyContinuousMul G]
    [TopologicalSpace X] [ProperSMul K X] [H.IsFiniteRelIndex K] (hHK : H ≤ K)
    (hH : IsOpen (H : Set G)) (hstab : ∀ x : X, stabilizer K x ≤ H.subgroupOf K) :
    IsFiniteCover (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) hHK)) where
  isCoveringMap := by
    have := K.toSubmonoid.separatelyContinuousMul
    have hcover := isCoveringMap_map_of_le_orbitRel_subgroup_le X
      (OpenSubgroup.isOpen_normalCore ⟨H.subgroupOf K, Subgroup.subgroupOf_isOpen K H hH⟩) hstab
    -- The groups `H` and `H.subgroupOf K` have the same orbits.
    have horbit : orbitRel (H.subgroupOf K) X = orbitRel H X := by
      rw [orbitRel_subgroupOf, inf_eq_left.2 hHK]
    have key (s : Setoid X) (hs : s ≤ orbitRel K X) (h : orbitRel (H.subgroupOf K) X = s) :
        IsCoveringMap (Setoid.map_of_le hs) := by
      subst h
      exact hcover
    exact key _ _ horbit
  surjective := Setoid.map_of_le_surjective _
  finite_fiber q := by
    induction q using Quotient.inductionOn with | h x => ?_
    exact finite_fiber_orbitRel_map_of_isFiniteRelIndex hHK _

end Levels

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
  exact isFiniteCover_map_of_le_orbitRel (hmono f.le) hopen hstab

/-- **The degree of a transition map of a level tower.** If `H i` contains the stabilizers in
`H j` of all points, then every fibre of the transition map from the level `i` to the level `j` has
`[H j : H i]` points. No topology is involved, and both sides are `0` when the index is
infinite. -/
theorem natCard_fiber_levelTower_map (hmono : Monotone H) {i j : ι} (f : i ⟶ j)
    (hstab : ∀ x : X, stabilizer (H j) x ≤ (H i).subgroupOf (H j))
    (q : (levelTower X hmono).obj j) :
    Nat.card ((levelTower X hmono).map f ⁻¹' {q}) = (H i).relIndex (H j) := by
  induction q using Quotient.inductionOn with | h x => ?_
  exact card_fiber_orbitRel_map_of_stabilizer_le_normalCore (hmono f.le) x
    (MulAction.forall_stabilizer_le_normalCore_iff.2 hstab x)

end Tower

end TauCeti
