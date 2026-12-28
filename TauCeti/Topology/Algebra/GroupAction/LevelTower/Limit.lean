/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.GroupAction.LevelTower.Basic
import TauCeti.Topology.Algebra.GroupAction.Orbit.Limit

/-!
# A space with a group action as the limit of its orbit spaces

Let a topological group `G` act on a space `X`. A monotone family of subgroups `H i` of `G`, the
levels, gives a tower of orbit spaces `X ⧸ H i` with transition maps `X ⧸ H i → X ⧸ H j` for
`i ≤ j` (`TauCeti.levelTower`). This file shows that `X` is the inverse limit of the tower when the
action is continuous, `X` is a T0 space, any two indices have a common lower bound, and the levels
are open subgroups which form a neighbourhood basis of `1`, one of them being compact.

The statements about points and continuous maps behind this, which need no category theory, are in
`TauCeti.Topology.Algebra.GroupAction.Orbit.Limit`. The space `X` need not be Hausdorff.

Every locally profinite group has such levels: all of its compact open subgroups
(`TauCeti.isLimitLevelTowerConeCompactOpen`), or any codirected family of them which is a
neighbourhood basis of `1`. For the right translation action of `H i` on `X = G` the levels are the
coset spaces `G ⧸ H i`. A compatible family of continuous maps `S → G ⧸ H i` is then the same as a
continuous map `S → G`, which need not be locally constant even though each `G ⧸ H i` is discrete
(`TauCeti.existsUnique_continuousMap_forall_quotientGroupMk_eq`, in
`TauCeti.Topology.Algebra.Group.OpenSubgroup.Limit`).

## Main definitions

* `TauCeti.isLimitLevelTowerCone`: the cone `TauCeti.levelTowerCone` on the tower of orbit spaces,
  with point `X`, is a limit cone.
* `TauCeti.isLimitLevelTowerConeCompactOpen`: the case of all compact open subgroups of a locally
  profinite group.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326, for the towers of moduli of local shtukas, which have this shape.
* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), Lemma 10.13: a torsor for a
  locally profinite group is the limit of its quotients by the open subgroups.
-/

public section

open CategoryTheory Limits Topology

namespace TauCeti

universe u

section Tower

variable {G ι : Type*} (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X] [Preorder ι]
  {H : ι → Subgroup G}

/-- **A space with a continuous group action is the inverse limit of its orbit spaces.** Let `G`
have separately continuous multiplication and act continuously on a T0 space `X`, and let `H` be a
monotone codirected family of open subgroups of `G`, at least one of them compact, such that every
neighbourhood of `1` contains one. Then `X` is the limit of the tower of the orbit spaces
`X ⧸ H i`. -/
noncomputable def isLimitLevelTowerCone [IsCodirectedOrder ι] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [ContinuousSMul G X] [T0Space X] (hmono : Monotone H)
    (hopen : ∀ i, IsOpen (H i : Set G)) {i₀ : ι} (hcomp : IsCompact (H i₀ : Set G))
    (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s) : IsLimit (levelTowerCone X hmono) :=
  IsLimit.ofExistsUnique fun s ↦ by
    -- The levels, the transition maps and the projections of the cone are by definition the orbit
    -- spaces, `Setoid.map_of_le` and `Quotient.mk` (`levelTower_obj`, `coe_levelTower_map`,
    -- `levelTowerCone_π_app`), so equations of morphisms in `TopCat` are applied at points below.
    let φ (i : ι) : C(s.pt, MulAction.orbitRel.Quotient (H i) X) := (s.π.app i).hom
    obtain ⟨f, hf, huniq⟩ := MulAction.existsUnique_continuousMap_forall_mk_eq hmono hopen hcomp
      hbasis φ fun i j hij p ↦ ConcreteCategory.congr_hom (s.w (homOfLE hij)) p
    refine ⟨TopCat.ofHom f, fun i ↦ ?_, fun g hg ↦ ?_⟩
    · ext p
      exact hf i p
    · exact TopCat.hom_ext (huniq g.hom fun i p ↦ ConcreteCategory.congr_hom (hg i) p)

/-- **A space with a continuous action of a locally profinite group is the inverse limit of its
quotients by all compact open subgroups**, provided that it is T0. -/
noncomputable def isLimitLevelTowerConeCompactOpen [TopologicalSpace G] [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [ContinuousSMul G X] [T0Space X] :
    IsLimit (levelTowerCone X (H := fun K : CompactOpenSubgroup G ↦ K.toSubgroup)
      fun _ _ h ↦ (CompactOpenSubgroup.toSubgroup_le _ _).2 h) :=
  isLimitLevelTowerCone X _ (fun K ↦ K.isOpen)
    (Classical.arbitrary (CompactOpenSubgroup G)).isCompact fun _ hs ↦
    let ⟨K, _, hK⟩ := CompactOpenSubgroup.nhds_one_hasBasis.mem_iff.1 hs
    ⟨K, hK⟩

end Tower

end TauCeti
