/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Defs.Filter
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.ContinuousOn

/-!
# Continuity on a cover with a closed parametrization

If the range of a closed map and a closed set cover a space, a function on that space is
continuous whenever its composition with the closed map is continuous and its restriction to
the closed set is continuous.
-/

public section

open Set

/-- A function on a space covered by the range of a closed map and a closed set is continuous
if its composition with the closed map is continuous and it is continuous on the closed set. -/
theorem IsClosedMap.continuous_of_range_union_eq_univ {K X Y : Type*}
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    {J : K → X} {F : X → Y} {s : Set X} (hJ : IsClosedMap J) (hs : IsClosed s)
    (hcover : range J ∪ s = univ) (hcomp : Continuous (F ∘ J)) (hFs : ContinuousOn F s) :
    Continuous F := by
  refine continuous_iff_isClosed.2 fun t ht ↦ ?_
  have hpre : IsClosed (range J ∩ F ⁻¹' t) := by
    rw [inter_comm, ← image_preimage_eq_inter_range, ← preimage_comp]
    exact hJ _ (ht.preimage hcomp)
  rw [← univ_inter (F ⁻¹' t), ← hcover, union_inter_distrib_right]
  exact hpre.union (hFs.preimage_isClosed_of_isClosed hs ht)
