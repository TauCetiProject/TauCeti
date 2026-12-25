/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.PathConnected

/-!
# Path-connected covers of punctured real intervals

The two sides of an interior point cover the punctured open interval by disjoint open
path-connected sets, as used in local covers at regular level curves.

## Main declarations

* `TauCeti.exists_isOpen_isPathConnected_cover_Ioo_sdiff_singleton`: the two-set cover.
-/

public section

open Set

namespace TauCeti

/-- A real open interval punctured at an interior point is covered by two disjoint open
path-connected subsets. -/
theorem exists_isOpen_isPathConnected_cover_Ioo_sdiff_singleton {a x b : ℝ}
    (hx : x ∈ Ioo a b) :
    ∃ U : Bool → Set ℝ, (∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) ∧
      Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = Ioo a b \ {x} := by
  let U : Bool → Set ℝ := fun i ↦ cond i (Ioo a x) (Ioo x b)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact ⟨isOpen_Ioo, (convex_Ioo x b).isPathConnected (nonempty_Ioo.mpr hx.2)⟩
    · exact ⟨isOpen_Ioo, (convex_Ioo a x).isPathConnected (nonempty_Ioo.mpr hx.1)⟩
  · exact pairwise_disjoint_on_bool.2
      (Ioo_disjoint_Ioo.2 ((min_le_left _ _).trans (le_max_right _ _)))
  · exact union_eq_iUnion.symm.trans (Ioo_union_Ioo_eq_Ioo_sdiff_singleton hx.1.le hx.2.le)

end TauCeti
