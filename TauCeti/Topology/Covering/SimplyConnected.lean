/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Homotopy.Covering
import TauCeti.Topology.SeparatedMap

/-!
# Coverings of simply connected spaces are homeomorphisms

A covering map `p : E → X` of a simply connected space `X` is a homeomorphism when its total
space `E` is path-connected, or when `E` is connected and `X` is locally path-connected. This file
proves these two forms, by the two classical arguments. Connectedness of `E` alone does not
suffice without the local hypothesis on `X`.

* *Path lifting.* If `E` is path-connected, `p` is injective, because a path joining two points
  of a fibre projects to a null-homotopic loop (`IsCoveringMap.injective`), and surjective, because
  its range is clopen (`IsCoveringMap.surjective`). A bijective covering map is a homeomorphism.
  This is `IsCoveringMap.isHomeomorph`; it needs no local hypothesis on `X`.
* *The lifting criterion.* If `X` is moreover locally path-connected, it is enough for `E` to be
  connected. By the lifting criterion `IsCoveringMap.existsUnique_continuousMap_lifts`, the
  identity of `X` lifts through `p` to a continuous map `s : X → E` with a prescribed value `e₀` at
  `p e₀`. Then `s` is a continuous section of `p`
  (`IsCoveringMap.exists_rightInverse_of_simplyConnectedSpace`), and `s ∘ p` and the identity of
  `E` are two lifts of `p` through `p` that agree at `e₀`, so they are equal by uniqueness of lifts
  (`IsSeparatedMap.leftInverse_of_rightInverse`): the section `s` is a two-sided inverse of `p`.
  This is `IsCoveringMap.isHomeomorph_of_connectedSpace`.

Neither form assumes the total space simply connected. They are how a connected covering group or
connected homogeneous covering of a simply connected space is shown to be trivial; see
`TauCeti.Topology.Algebra.GroupAction.Covering` for orbit maps.

## Main results

* `IsCoveringMap.exists_rightInverse_of_simplyConnectedSpace`: a covering map of a simply
  connected, locally path-connected space has a continuous section through every point of its total
  space.
* `IsCoveringMap.isHomeomorph`: a covering map from a path-connected space to a simply connected
  space is a homeomorphism.
* `IsCoveringMap.isHomeomorph_of_connectedSpace`: a covering map from a connected space to a
  simply connected, locally path-connected space is a homeomorphism.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3,
  Propositions 1.33 (the lifting criterion) and 1.34 (unique lifting).
-/

public section

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **A covering map from a path-connected space to a simply connected space is a
homeomorphism.** -/
protected theorem isHomeomorph [PathConnectedSpace E] [SimplyConnectedSpace X]
    (hp : IsCoveringMap p) : IsHomeomorph p :=
  ⟨hp.continuous, hp.isOpenMap, hp.injective, hp.surjective⟩

/-- A covering map of a simply connected, locally path-connected space has a continuous section
through every point of its total space. -/
theorem exists_rightInverse_of_simplyConnectedSpace [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) (e₀ : E) :
    ∃ s : X → E, Continuous s ∧ Function.RightInverse s p ∧ s (p e₀) = e₀ := by
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p e₀) e₀
    (ContinuousMap.id_apply _).symm
  exact ⟨s, s.continuous, congrFun (hs.trans (ContinuousMap.coe_id X)), hs₀⟩

/-- **A covering map from a connected space to a simply connected, locally path-connected space
is a homeomorphism.** Its inverse is the lift of the identity of the base through the covering
map. The total space need not be simply connected. -/
theorem isHomeomorph_of_connectedSpace [ConnectedSpace E] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) : IsHomeomorph p := by
  obtain ⟨e₀⟩ := ‹ConnectedSpace E›.toNonempty
  obtain ⟨s, hs, hsec, -⟩ := hp.exists_rightInverse_of_simplyConnectedSpace e₀
  exact hp.isSeparatedMap.isHomeomorph_of_rightInverse hp.isLocalHomeomorph.isLocallyInjective
    hp.continuous hs hsec

end IsCoveringMap
