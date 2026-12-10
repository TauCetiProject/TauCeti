/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Lattice
public import TauCeti.Order.MinCoord

/-!
# Continuity of the smallest and the largest coordinate

For a nonempty finite type `ι` and a linear order `α` with closed order relation, the smallest and
the largest coordinate `TauCeti.minCoord`, `TauCeti.maxCoord : (ι → α) → α` are continuous.
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α] [TopologicalSpace α]
  [OrderClosedTopology α]

@[fun_prop]
theorem continuous_minCoord : Continuous (minCoord : (ι → α) → α) := by
  rw [show (minCoord : (ι → α) → α) = fun a ↦ univ.inf' univ_nonempty a from funext minCoord_def]
  exact Continuous.finset_inf'_apply univ_nonempty fun i _ ↦ continuous_apply i

@[fun_prop]
theorem continuous_maxCoord : Continuous (maxCoord : (ι → α) → α) := by
  rw [show (maxCoord : (ι → α) → α) = fun a ↦ univ.sup' univ_nonempty a from funext maxCoord_def]
  exact Continuous.finset_sup'_apply univ_nonempty fun i _ ↦ continuous_apply i

end TauCeti
