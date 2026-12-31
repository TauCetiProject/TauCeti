/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.Connected.Unicoherent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.ZMod
import TauCeti.Topology.Covering.SimplyConnected

/-!
# Simply connected, locally path-connected spaces are unicoherent

A simply connected, locally path-connected space is unicoherent
(`TauCeti.instUnicoherentSpaceOfSimplyConnectedSpace`). No separation axiom is assumed. For example,
`ℝ` and `ℂ` are unicoherent.

This is the cocycle criterion `TauCeti.UnicoherentSpace.of_forall_exists_continuousOn_eq_add`,
applied to the splitting of continuous functions to a totally disconnected group
`IsOpen.exists_continuousOn_eq_add_of_simplyConnectedSpace`, which comes from covering spaces.

## Tags

unicoherent, simply connected, covering space
-/

public section

namespace TauCeti

/-- A simply connected, locally path-connected space is unicoherent. -/
instance (priority := 100) instUnicoherentSpaceOfSimplyConnectedSpace {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    UnicoherentSpace X :=
  .of_forall_exists_continuousOn_eq_add (A := ZMod 2) fun _ _ hU hV hUV _ hg ↦
    hU.exists_continuousOn_eq_add_of_simplyConnectedSpace hV hUV hg

end TauCeti
