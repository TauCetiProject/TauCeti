/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Quotient
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.Covering.SimplyConnected
import TauCeti.Topology.SeparatedMap

/-!
# Orbit maps that are covering maps

Let a topological group `G` act on a space `X` and fix `x : X`. The fibres of the orbit map
`g ↦ g • x` are the left cosets of the stabilizer of `x`, so the orbit map is the quotient of `G`
by the right translation action of the stabilizer whenever it is a quotient map. If the stabilizer
is moreover discrete, this quotient is a covering map.

Both hypotheses hold when the action is transitive and the orbit map is a local homeomorphism:
the stabilizer is the fibre over `x`, which is discrete because the orbit map is locally
injective, and a surjective local homeomorphism is an open quotient map. So a transitive orbit
map that is a local homeomorphism is a covering map.
If in addition `G` is path-connected and `X` is simply connected, the covering is a homeomorphism
by `IsCoveringMap.isHomeomorph`, and in particular the stabilizer of `x` is trivial.

This is the topological step in the proof that a path-connected group acting transitively on a
simply connected space, with an orbit map that is a local homeomorphism, acts simply transitively:
for instance the complex points of a product of unipotent subgroups acting by multiplication on
those of a unipotent group.

## Main results

* `IsLocallyInjective.isDiscrete_stabilizer`: the stabilizer of `x` is discrete when the orbit
  map of `x` is locally injective.
* `Topology.IsQuotientMap.isQuotientCoveringMap_smul_const`: an orbit map that is a quotient map and
  has discrete stabilizer is a quotient covering map for the right action of the stabilizer.
* `IsLocalHomeomorph.isCoveringMap_smul_const`: a transitive orbit map that is a local
  homeomorphism is a covering map.
* `IsLocalHomeomorph.isHomeomorph_smul_const`: it is a homeomorphism when the group is
  path-connected and the space is simply connected.
* `IsLocalHomeomorph.stabilizer_eq_bot`: in that case the stabilizer is trivial.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3.
* Mathlib's `Topology.IsQuotientMap.isQuotientCoveringMap_of_subgroupOp`.
-/

public section

open Topology MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X] {x : X}

/-- The stabilizer of a point whose orbit map is locally injective, for instance a local
homeomorphism, is discrete: it is the fibre of the orbit map over that point. No topology on the
space acted on is needed. -/
theorem IsLocallyInjective.isDiscrete_stabilizer (h : IsLocallyInjective fun g : G ↦ g • x) :
    IsDiscrete (stabilizer G x : Set G) := by
  have hfibre : (stabilizer G x : Set G) = (fun g : G ↦ g • x) ⁻¹' {x} := by ext; simp
  exact hfibre ▸ h.isDiscrete_preimage_singleton x

variable [TopologicalSpace X] [IsTopologicalGroup G]

/-- An orbit map that is a quotient map and has discrete stabilizer is a quotient covering map
for the right translation action of the stabilizer. -/
theorem Topology.IsQuotientMap.isQuotientCoveringMap_smul_const
    (hq : IsQuotientMap fun g : G ↦ g • x) (hd : IsDiscrete (stabilizer G x : Set G)) :
    IsQuotientCoveringMap (fun g : G ↦ g • x) (stabilizer G x).op :=
  hq.isQuotientCoveringMap_of_subgroupOp _ hd
    (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer x _ _)

namespace IsLocalHomeomorph

variable [IsPretransitive G X]

/-- **A transitive orbit map that is a local homeomorphism is a covering map.** -/
theorem isCoveringMap_smul_const (h : IsLocalHomeomorph fun g : G ↦ g • x) :
    IsCoveringMap fun g : G ↦ g • x :=
  have hq : IsOpenQuotientMap fun g : G ↦ g • x :=
    ⟨fun y ↦ exists_smul_eq G x y, h.continuous, h.isOpenMap⟩
  (hq.isQuotientMap.isQuotientCoveringMap_smul_const h.isLocallyInjective.isDiscrete_stabilizer)
    |>.isCoveringMap

variable [PathConnectedSpace G] [SimplyConnectedSpace X]

/-- **A transitive orbit map of a path-connected group on a simply connected space that is a
local homeomorphism is a homeomorphism.** -/
theorem isHomeomorph_smul_const (h : IsLocalHomeomorph fun g : G ↦ g • x) :
    IsHomeomorph fun g : G ↦ g • x :=
  h.isCoveringMap_smul_const.isHomeomorph

/-- **A path-connected group acting transitively on a simply connected space, with an orbit map
that is a local homeomorphism, has trivial stabilizers.** -/
theorem stabilizer_eq_bot (h : IsLocalHomeomorph fun g : G ↦ g • x) : stabilizer G x = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ hg ↦
    h.isHomeomorph_smul_const.injective ((mem_stabilizer_iff.1 hg).trans (one_smul G x).symm)

end IsLocalHomeomorph
