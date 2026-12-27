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
* `TopologicalSpace.IsOpenCover.exists_finset_prod_subset`: an open cover of a product of two
  compact spaces is refined by the rectangles `u ×ˢ v` of two finite open covers of the factors.
* `IsCompact.exists_finset_subset_iSup_opens`: a compact set is covered by finitely many of any
  chosen open neighbourhoods of its points.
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

/-- **Rectangular refinements of covers of a product of compact spaces.** For compact `X` and `Y`,
every open cover `w` of `X × Y` is refined by rectangles: there are finite open covers `U` of `X`
and `V` of `Y` such that every rectangle `u ×ˢ v` with `u ∈ U` and `v ∈ V` lies in a member of `w`.
No separation axiom is needed. -/
theorem exists_finset_prod_subset {Y : Type*} [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] {w : ι → Opens (X × Y)} (hw : IsOpenCover w) :
    ∃ (U : Finset (Opens X)) (V : Finset (Opens Y)), IsOpenCover ((↑) : U → Opens X) ∧
      IsOpenCover ((↑) : V → Opens Y) ∧
        ∀ u ∈ U, ∀ v ∈ V, ∃ i, (u : Set X) ×ˢ (v : Set Y) ⊆ w i := by
  classical
  -- around each point `(x, y)` a box `A x y ×ˢ B x y` lies in a member `w (k x y)`
  have box (x : X) (y : Y) : ∃ (A : Opens X) (B : Opens Y) (i : ι),
      x ∈ A ∧ y ∈ B ∧ (A : Set X) ×ˢ (B : Set Y) ⊆ w i := by
    obtain ⟨i, hi⟩ := hw.exists_mem (x, y)
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := isOpen_prod_iff.1 (w i).isOpen x y hi
    exact ⟨⟨A, hA⟩, ⟨B, hB⟩, i, hxA, hyB, hAB⟩
  choose A B k hxA hyB hAB using box
  -- for each `x`, the `B x y` with `y` in a finite set `t x` cover `Y`, and the intersection
  -- `A' x` of the corresponding `A x y` is an open neighbourhood of `x`
  choose t ht using fun x ↦
    (of_forall_exists_mem fun y ↦ ⟨y, hyB x y⟩ : IsOpenCover (B x)).exists_finite_of_compactSpace
  let A' (x : X) : Opens X :=
    ⟨⋂ y ∈ t x, A x y, isOpen_biInter_finset fun y _ ↦ (A x y).isOpen⟩
  have hxA' (x : X) : x ∈ A' x := Set.mem_iInter₂.2 fun y _ ↦ hxA x y
  -- finitely many `A' x`, for `x ∈ s`, cover `X`
  obtain ⟨s, hs⟩ :=
    (of_forall_exists_mem fun x ↦ ⟨x, hxA' x⟩ : IsOpenCover A').exists_finite_of_compactSpace
  -- the intersections `⋂_{x ∈ s} B x (c x)`, over the choices `c x ∈ t x`, cover `Y`
  let V (c : ∀ x : s, t x) : Opens Y :=
    ⟨⋂ x : s, B x (c x), isOpen_iInter_of_finite fun x ↦ (B x (c x)).isOpen⟩
  refine ⟨s.image A', Finset.univ.image V, of_forall_exists_mem fun x ↦ ?_,
    of_forall_exists_mem fun y ↦ ?_, ?_⟩
  · obtain ⟨x', hx'⟩ := hs.exists_mem x
    exact ⟨⟨A' x', Finset.mem_image_of_mem _ x'.property⟩, hx'⟩
  · choose c hc using fun x : s ↦ (ht x).exists_mem y
    exact ⟨⟨V c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩, Set.mem_iInter.2 hc⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, and_imp]
    rintro _ x hx rfl _ c rfl
    exact ⟨k x (c ⟨x, hx⟩), (Set.prod_mono (Set.biInter_subset_of_mem (c ⟨x, hx⟩).property)
      (Set.iInter_subset _ ⟨x, hx⟩)).trans (hAB _ _)⟩

end TopologicalSpace.IsOpenCover

namespace TopologicalSpace.Opens

/-- The supremum of a family of opens is the whole space exactly when every point belongs
to some member of the family. -/
theorem iSup_eq_top_iff_forall_exists_mem {X ι : Type*} [TopologicalSpace X]
    (U : ι → Opens X) : (⨆ i, U i) = ⊤ ↔ ∀ x, ∃ i, x ∈ U i :=
  ⟨fun h ↦ (IsOpenCover.mk h).exists_mem,
    fun h ↦ (IsOpenCover.of_forall_exists_mem h).iSup_eq_top⟩

end TopologicalSpace.Opens

open TopologicalSpace in
/-- **Finite subcovers by neighbourhoods.** If every point `x` of a compact set `K` lies in the open
set `V x`, then `K` is covered by the sets `V x` for finitely many points `x` of `K`. -/
theorem IsCompact.exists_finset_subset_iSup_opens {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {V : X → Opens X} (hV : ∀ x ∈ K, x ∈ V x) :
    ∃ t : Finset X, (∀ x ∈ t, x ∈ K) ∧ K ⊆ (⨆ x : t, V x : Opens X) := by
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x ↦ (V x : Set X)) fun x hx ↦
    (V x).isOpen.mem_nhds (hV x hx)
  exact ⟨t, htK, by simpa only [Opens.coe_iSup, Set.iUnion_subtype] using ht⟩
