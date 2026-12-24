/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.OpenCover

/-!
# Building open covers

A family of opens containing every point gives an open cover. Pairwise intersections of
two covers give another cover. Open sets that agree on every member of a cover are equal.
The supremum of a family of opens equals the whole space exactly when its members cover
every point.

## Main results

* `TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem`: a supremum of opens equals the
  whole space exactly when their members cover every point.

* `TopologicalSpace.IsOpenCover.of_forall_exists_mem`: a family of open sets is an open cover if
  every point lies in one of its members.
* `TopologicalSpace.IsOpenCover.inf`: the pairwise intersections `u i ⊓ v k` of the members of two
  open covers form an open cover.
* `TopologicalSpace.IsOpenCover.eq_of_forall_inf_eq`: two open sets with the same intersection
  with every member of an open cover are equal.
-/

public section

namespace TopologicalSpace.IsOpenCover

variable {ι κ X : Type*} [TopologicalSpace X] {u : ι → Opens X} {v : κ → Opens X}

/-- A family of open sets is an open cover if every point lies in one of its members. -/
theorem of_forall_exists_mem (h : ∀ x, ∃ i, x ∈ u i) : IsOpenCover u :=
  IsOpenCover.mk (top_unique fun x _ ↦ Opens.mem_iSup.2 (h x))

/-- The pairwise intersections of the members of two open covers form an open cover. -/
theorem inf (hu : IsOpenCover u) (hv : IsOpenCover v) :
    IsOpenCover fun p : ι × κ ↦ u p.1 ⊓ v p.2 :=
  of_forall_exists_mem fun x ↦
    have ⟨i, hi⟩ := hu.exists_mem x
    have ⟨k, hk⟩ := hv.exists_mem x
    ⟨(i, k), hi, hk⟩

/-- Two open sets that have the same intersection with every member of an open cover are equal. -/
theorem eq_of_forall_inf_eq (hu : IsOpenCover u) {V W : Opens X}
    (h : ∀ i, u i ⊓ V = u i ⊓ W) : V = W := by
  rw [← top_inf_eq V, ← top_inf_eq W, ← hu.iSup_eq_top, iSup_inf_eq, iSup_inf_eq]
  exact iSup_congr h

end TopologicalSpace.IsOpenCover

namespace TopologicalSpace.Opens

/-- The supremum of a family of opens is the whole space exactly when every point belongs
to some member of the family. -/
theorem iSup_eq_top_iff_forall_exists_mem {X ι : Type*} [TopologicalSpace X]
    (U : ι → Opens X) : (⨆ i, U i) = ⊤ ↔ ∀ x, ∃ i, x ∈ U i :=
  ⟨fun h ↦ (IsOpenCover.mk h).exists_mem,
    fun h ↦ (IsOpenCover.of_forall_exists_mem h).iSup_eq_top⟩

end TopologicalSpace.Opens
