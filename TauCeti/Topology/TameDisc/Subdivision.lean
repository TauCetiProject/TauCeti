/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Arc.Subdivision
public import TauCeti.Topology.TameDisc.Basic
import TauCeti.Topology.Frontier

/-!
# Subdividing a tame disc along arcs

A *subdivision* of a set `D` into tame discs is a finite family `𝓕` of tame discs with disjoint
interiors and union `D` (`TauCeti.IsDiscSubdivision`). Its *grid* is the union of the frontiers of
its members (`TauCeti.discGrid`), a closed set that contains the frontier of `D`.

An arc in `D` that meets the grid exactly in its two endpoints runs through the interior of a single
member, and divides that member into two tame discs. So the subdivision can be refined to have the
arc in its grid. Repeating this, we refine it to have in its grid the part in `D` of any curve that
is cut into arcs by the grid, and of finitely many such curves.

We also keep track of the relation of the frontiers of the discs to an ambient set `G` that contains
all the curves: these frontiers are relatively open in `G` apart from finitely many points
(`TauCeti.IsRelOpenExceptFinite`) if the curves are. In this case the grid is a finite graph. This
is what allows one to compare the subdivisions of two overlapping discs of a surface.

## Main definitions

* `TauCeti.IsDiscSubdivision`: finite families of tame discs with disjoint interiors and given
  union.
* `TauCeti.discGrid`: the union of the frontiers of a family of discs.

## Main results

* `TauCeti.IsDiscSubdivision.exists_discGrid_eq_union`: refining a subdivision along one arc.
* `TauCeti.IsDiscSubdivision.exists_forall_inter_subset_discGrid`: refining a subdivision along
  finitely many curves that are cut into arcs by the grid.
* `TauCeti.IsDiscSubdivision.restrict`: restricting a subdivision to a subset that is the closure of
  its interior and whose frontier does not meet the interiors of the discs.
* `TauCeti.IsDiscSubdivision.exists_isDiscSubdivision_union`: combining the subdivisions of two
  overlapping sets.
* `TauCeti.exists_isDiscSubdivision_sUnion_of_forall`: subdividing the union of a finite family of
  sets that have subdivisions whose grids contain the parts of the frontiers of all the members.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The finite family `𝓕` of tame discs with disjoint interiors has union `D`. -/
structure IsDiscSubdivision (𝓕 : Set (Set X)) (D : Set X) : Prop where
  /-- There are finitely many discs. -/
  finite : 𝓕.Finite
  /-- The members are tame discs. -/
  isTameDisc : ∀ A ∈ 𝓕, IsTameDisc A
  /-- The members cover exactly `D`. -/
  sUnion_eq : ⋃₀ 𝓕 = D
  /-- Different members have disjoint interiors. -/
  pairwise_disjoint_interior : 𝓕.Pairwise fun A B ↦ Disjoint (interior A) (interior B)

/-- The **grid** of a family of discs is the union of their frontiers. -/
def discGrid (𝓕 : Set (Set X)) : Set X :=
  ⋃ A ∈ 𝓕, frontier A

variable {𝓕 𝓑 𝒯 : Set (Set X)} {A B D σ : Set X} {a b x : X}

/-- A point lies in the grid when it lies in the frontier of one of the discs. -/
@[simp]
theorem mem_discGrid_iff : x ∈ discGrid 𝓕 ↔ ∃ A ∈ 𝓕, x ∈ frontier A := by
  simp [discGrid]

/-- The frontier of a member lies in the grid. -/
theorem frontier_subset_discGrid (hA : A ∈ 𝓕) : frontier A ⊆ discGrid 𝓕 :=
  fun _ hx ↦ mem_discGrid_iff.2 ⟨A, hA, hx⟩

/-- The grid of a single disc is its frontier. -/
@[simp]
theorem discGrid_singleton (D : Set X) : discGrid {D} = frontier D :=
  biUnion_singleton D _

/-- The grid after adding a disc to the family. -/
@[simp]
theorem discGrid_insert (A : Set X) (𝓕 : Set (Set X)) :
    discGrid (insert A 𝓕) = frontier A ∪ discGrid 𝓕 :=
  biUnion_insert A 𝓕 _

/-- A tame disc is subdivided by the family consisting of itself. -/
theorem IsTameDisc.isDiscSubdivision_singleton (hD : IsTameDisc D) : IsDiscSubdivision {D} D where
  finite := finite_singleton D
  isTameDisc _ h := h ▸ hD
  sUnion_eq := sUnion_singleton D
  pairwise_disjoint_interior := pairwise_singleton _ _

namespace IsDiscSubdivision

/-- A member of a subdivision of `D` lies in `D`. -/
theorem subset (h : IsDiscSubdivision 𝓕 D) (hA : A ∈ 𝓕) : A ⊆ D :=
  h.sUnion_eq ▸ subset_sUnion_of_mem hA

variable [T2Space X]

/-- A set that is subdivided into tame discs is closed. -/
theorem isClosed (h : IsDiscSubdivision 𝓕 D) : IsClosed D :=
  h.sUnion_eq ▸ h.finite.isClosed_sUnion fun A hA ↦ (h.isTameDisc A hA).isClosed

/-- The interior of a member of a subdivision does not meet the frontier of a member. -/
theorem disjoint_interior_frontier (h : IsDiscSubdivision 𝓕 D) (hA : A ∈ 𝓕) (hB : B ∈ 𝓕) :
    Disjoint (interior A) (frontier B) := by
  rcases eq_or_ne A B with rfl | hAB
  · exact _root_.disjoint_interior_frontier
  · have := (h.pairwise_disjoint_interior hA hB hAB).closure_right isOpen_interior
    rw [(h.isTameDisc B hB).closure_interior] at this
    exact this.mono_right (h.isTameDisc B hB).frontier_subset

/-- The interior of a member of a subdivision does not meet the grid. -/
theorem disjoint_interior_discGrid (h : IsDiscSubdivision 𝓕 D) (hA : A ∈ 𝓕) :
    Disjoint (interior A) (discGrid 𝓕) :=
  disjoint_iUnion₂_right.2 fun _ hB ↦ h.disjoint_interior_frontier hA hB

/-- If the part in `D` of a set `J` lies in the grid of a subdivision of `D`, then `J` does not meet
the interiors of the discs of the subdivision. -/
theorem disjoint_interior_of_inter_subset {J : Set X} (h : IsDiscSubdivision 𝓕 D) (hA : A ∈ 𝓕)
    (hJ : J ∩ D ⊆ discGrid 𝓕) : Disjoint (interior A) J :=
  disjoint_left.2 fun _ hy hyJ ↦ disjoint_left.1 (h.disjoint_interior_discGrid hA) hy
    (hJ ⟨hyJ, h.subset hA (interior_subset hy)⟩)

/-- No member of a subdivision lies in the grid. -/
theorem not_subset_discGrid (h : IsDiscSubdivision 𝓕 D) (hA : A ∈ 𝓕) : ¬ A ⊆ discGrid 𝓕 := by
  obtain ⟨x, hx⟩ := (h.isTameDisc A hA).isConnected_interior.nonempty
  exact fun hAg ↦ disjoint_left.1 (h.disjoint_interior_discGrid hA) hx (hAg (interior_subset hx))

/-- The grid of a subdivision of `D` lies in `D`. -/
theorem discGrid_subset (h : IsDiscSubdivision 𝓕 D) : discGrid 𝓕 ⊆ D :=
  iUnion₂_subset fun A hA ↦ (h.isTameDisc A hA).frontier_subset.trans (h.subset hA)

omit [T2Space X] in
/-- A point of `D` outside the grid lies in the interior of a member of the subdivision. -/
theorem exists_mem_interior (h : IsDiscSubdivision 𝓕 D) (hx : x ∈ D) (hxg : x ∉ discGrid 𝓕) :
    ∃ A ∈ 𝓕, x ∈ interior A := by
  obtain ⟨A, hA, hxA⟩ := h.sUnion_eq.symm ▸ hx
  exact ⟨A, hA, (mem_interior_iff_notMem_frontier hxA).2
    fun hxf ↦ hxg (frontier_subset_discGrid hA hxf)⟩

/-- The grid of a subdivision of `D` contains the frontier of `D`. -/
protected theorem frontier_subset_discGrid (h : IsDiscSubdivision 𝓕 D) :
    frontier D ⊆ discGrid 𝓕 := by
  intro x hx
  by_contra hxg
  obtain ⟨A, hA, hxA⟩ := h.exists_mem_interior (h.isClosed.frontier_subset hx) hxg
  exact disjoint_left.1 _root_.disjoint_interior_frontier (interior_mono (h.subset hA) hxA) hx

/-- An arc in `D` that meets the grid of a subdivision of `D` exactly in its two endpoints runs
through the interior of a single member, from frontier point to frontier point. -/
theorem exists_sdiff_subset_interior (h : IsDiscSubdivision 𝓕 D) (hσ : IsArcBetween a b σ)
    (hσD : σ ⊆ D) (hσg : σ ∩ discGrid 𝓕 = {a, b}) :
    ∃ A ∈ 𝓕, σ \ {a, b} ⊆ interior A ∧ ∀ x ∈ ({a, b} : Set X), x ∈ frontier A := by
  have hoff : ∀ x ∈ σ \ {a, b}, x ∉ discGrid 𝓕 := fun x hx hxg ↦ hx.2 (hσg.subset ⟨hx.1, hxg⟩)
  obtain ⟨z, hz⟩ := hσ.isConnected_sdiff.nonempty
  obtain ⟨A, hA, hzA⟩ := h.exists_mem_interior (hσD hz.1) (hoff z hz)
  have hint : σ \ {a, b} ⊆ interior A := by
    refine IsPreconnected.subset_left_of_subset_union (v := ⋃ B ∈ 𝓕 \ {A}, interior B)
      isOpen_interior (isOpen_biUnion fun _ _ ↦ isOpen_interior) ?_ ?_ ⟨z, hz, hzA⟩
      hσ.isConnected_sdiff.isPreconnected
    · exact disjoint_iUnion₂_right.2 fun B hB ↦
        h.pairwise_disjoint_interior hA hB.1 (Ne.symm hB.2)
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := h.exists_mem_interior (hσD hx.1) (hoff x hx)
      by_cases hBA : B = A
      · exact Or.inl (hBA ▸ hxB)
      · exact Or.inr (mem_iUnion₂.2 ⟨B, ⟨hB, hBA⟩, hxB⟩)
  have hAt := h.isTameDisc A hA
  have hσA : σ ⊆ A := hσ.closure_sdiff ▸ hAt.closure_interior ▸ closure_mono hint
  have hend : ∀ x ∈ ({a, b} : Set X), x ∈ frontier A := by
    intro x hx
    obtain ⟨hxσ, hxg⟩ := hσg.symm.subset hx
    by_contra hxA
    exact disjoint_left.1 (h.disjoint_interior_discGrid hA)
      ((mem_interior_iff_notMem_frontier (hσA hxσ)).2 hxA) hxg
  exact ⟨A, hA, hint, hend⟩

/-- **Refining a subdivision along an arc.** If an arc `σ` in `D` meets the grid of a subdivision of
`D` exactly in its two endpoints, then some subdivision of `D` has the grid enlarged by `σ`. If `σ`
and the frontiers of the discs are relatively open in a set `G` apart from finitely many points, so
are the frontiers of the new discs. -/
theorem exists_discGrid_eq_union (h : IsDiscSubdivision 𝓕 D) (hσ : IsArcBetween a b σ)
    (hσD : σ ⊆ D) (hσg : σ ∩ discGrid 𝓕 = {a, b}) :
    ∃ 𝓕', IsDiscSubdivision 𝓕' D ∧ discGrid 𝓕' = discGrid 𝓕 ∪ σ ∧
      ∀ G, IsRelOpenExceptFinite σ G → (∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) →
        ∀ A ∈ 𝓕', IsRelOpenExceptFinite (frontier A) G := by
  obtain ⟨A, hA, hint, hend⟩ := h.exists_sdiff_subset_interior hσ hσD hσg
  have hAt := h.isTameDisc A hA
  -- Divide this member along the arc.
  obtain ⟨A₁, A₂, h₁, h₂, hcup, hcap, hfr, hσ₁, hσ₂⟩ :=
    hAt.exists_split hσ (hend a (Or.inl rfl)) (hend b (Or.inr rfl)) hint
  have hA₁ : interior A₁ ⊆ interior A := interior_mono (hcup ▸ subset_union_left)
  have hA₂ : interior A₂ ⊆ interior A := interior_mono (hcup ▸ subset_union_right)
  have hsub : insert A (𝓕 \ {A}) = 𝓕 := by rw [insert_sdiff_singleton, insert_eq_of_mem hA]
  refine ⟨insert A₁ (insert A₂ (𝓕 \ {A})), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (h.finite.sdiff.insert A₂).insert A₁
  · rintro B (rfl | rfl | hB)
    exacts [h₁, h₂, h.isTameDisc B hB.1]
  · rw [sUnion_insert, sUnion_insert, ← union_assoc, hcup, ← sUnion_insert, hsub, h.sUnion_eq]
  · have hsymm : Std.Symm fun B C : Set X ↦ Disjoint (interior B) (interior C) :=
      ⟨fun _ _ h ↦ h.symm⟩
    refine (pairwise_insert_of_symm.2 ⟨pairwise_insert_of_symm.2
      ⟨h.pairwise_disjoint_interior.mono sdiff_subset, fun B hB _ ↦ ?_⟩, fun B hB _ ↦ ?_⟩)
    · exact (h.pairwise_disjoint_interior hA hB.1 (Ne.symm hB.2)).mono_left hA₂
    rcases hB with rfl | hB
    · refine disjoint_left.2 fun x hx hx' ↦ ?_
      exact disjoint_left.1 _root_.disjoint_interior_frontier hx
        (hσ₁ (hcap.subset ⟨interior_subset hx, interior_subset hx'⟩))
    · exact (h.pairwise_disjoint_interior hA hB.1 (Ne.symm hB.2)).mono_left hA₁
  · rw [discGrid_insert, discGrid_insert, ← union_assoc, hfr, union_right_comm, ← discGrid_insert,
      hsub]
  -- The new frontiers are relatively open in the union of the old frontier and the arc, apart from
  -- finitely many points.
  · have hAσ : (frontier A ∩ σ).Finite := (toFinite ({a, b} : Set X)).subset fun x hx ↦
      hσg.subset ⟨hx.2, frontier_subset_discGrid hA hx.1⟩
    have key : ∀ J₁ J₂ : Set X, J₁ ∪ J₂ = frontier A ∪ σ → σ ⊆ J₁ → J₁ ∩ J₂ ⊆ σ → IsClosed J₂ →
        IsRelOpenExceptFinite J₁ (frontier A ∪ σ) := fun J₁ J₂ hJ hσJ hJσ hcl ↦
      isRelOpenExceptFinite_of_union_eq hJ hσJ hJσ isClosed_frontier hcl hAσ
    have hJσ : frontier A₁ ∩ frontier A₂ ⊆ σ :=
      hcap ▸ inter_subset_inter h₁.frontier_subset h₂.frontier_subset
    intro G hσG hG
    rintro B (rfl | rfl | hB)
    · exact (key _ _ hfr hσ₁ hJσ isClosed_frontier).trans ((hG A hA).union hσG)
    · exact (key _ _ (union_comm _ _ ▸ hfr) hσ₂ (inter_comm _ _ ▸ hJσ) isClosed_frontier).trans
        ((hG A hA).union hσG)
    · exact hG B hB.1

/-- Refining a subdivision along finitely many arcs, each of which meets the grid exactly in its two
endpoints, and which meet each other only in the grid. -/
private theorem exists_discGrid_eq_union_sUnion (h𝒯 : 𝒯.Finite) (h : IsDiscSubdivision 𝓕 D)
    (hD : ∀ τ ∈ 𝒯, τ ⊆ D)
    (harc : ∀ τ ∈ 𝒯, ∃ a b, IsArcBetween a b τ ∧ τ ∩ discGrid 𝓕 = {a, b})
    (hpw : 𝒯.Pairwise fun τ τ' ↦ τ ∩ τ' ⊆ discGrid 𝓕) :
    ∃ 𝓕', IsDiscSubdivision 𝓕' D ∧ discGrid 𝓕' = discGrid 𝓕 ∪ ⋃₀ 𝒯 ∧
      ∀ G, (∀ τ ∈ 𝒯, IsRelOpenExceptFinite τ G) → (∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) →
        ∀ A ∈ 𝓕', IsRelOpenExceptFinite (frontier A) G := by
  induction 𝒯, h𝒯 using Set.Finite.induction_on generalizing 𝓕 with
  | empty => exact ⟨𝓕, h, by simp, fun _ _ h ↦ h⟩
  | @insert τ 𝒯 hτ _ ih =>
    obtain ⟨a, b, hab, hg⟩ := harc τ (mem_insert τ 𝒯)
    obtain ⟨𝓕₁, h₁, hg₁, hG₁⟩ := h.exists_discGrid_eq_union hab (hD τ (mem_insert τ 𝒯)) hg
    have harc₁ : ∀ τ' ∈ 𝒯, ∃ a b, IsArcBetween a b τ' ∧ τ' ∩ discGrid 𝓕₁ = {a, b} := fun τ' hτ' ↦ by
      obtain ⟨c, d, hcd, hg'⟩ := harc τ' (mem_insert_of_mem τ hτ')
      have : τ' ∩ τ ⊆ discGrid 𝓕 := hpw (mem_insert_of_mem τ hτ') (mem_insert τ 𝒯)
        fun h ↦ hτ (h ▸ hτ')
      refine ⟨c, d, hcd, ?_⟩
      rw [hg₁, inter_union_distrib_left, ← hg']
      exact union_eq_left.2 fun x hx ↦ ⟨hx.1, this hx⟩
    obtain ⟨𝓕₂, h₂, hg₂, hG₂⟩ := ih h₁ (fun τ' hτ' ↦ hD τ' (mem_insert_of_mem τ hτ')) harc₁
      fun τ' hτ' τ'' hτ'' hne ↦ (hpw (mem_insert_of_mem τ hτ') (mem_insert_of_mem τ hτ'')
        hne).trans (hg₁ ▸ subset_union_left)
    refine ⟨𝓕₂, h₂, by rw [hg₂, hg₁, sUnion_insert, union_assoc], fun G h𝒯G hG ↦ ?_⟩
    exact hG₂ G (fun τ' hτ' ↦ h𝒯G τ' (mem_insert_of_mem τ hτ'))
      (hG₁ G (h𝒯G τ (mem_insert τ 𝒯)) hG)

/-- Refining a subdivision of `D` along a curve `B` that is cut into arcs by the grid: the new grid
contains the part of `B` in `D`. -/
private theorem exists_inter_subset_discGrid (h : IsDiscSubdivision 𝓕 D)
    (hfin : (B ∩ discGrid 𝓕).Finite) (hB : IsArcSubdivision 𝒯 B (discGrid 𝓕)) :
    ∃ 𝓕', IsDiscSubdivision 𝓕' D ∧ discGrid 𝓕 ⊆ discGrid 𝓕' ∧ discGrid 𝓕' ⊆ discGrid 𝓕 ∪ B ∧
      B ∩ D ⊆ discGrid 𝓕' ∧
      ∀ G, IsRelOpenExceptFinite B G → (∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) →
        ∀ A ∈ 𝓕', IsRelOpenExceptFinite (frontier A) G := by
  -- Only the arcs inside `D` are used.
  obtain ⟨𝓕', h', hg, hG⟩ := exists_discGrid_eq_union_sUnion
    (hB.finite.subset (sep_subset 𝒯 (· ⊆ D))) h (fun τ hτ ↦ hτ.2)
    (fun τ hτ ↦ hB.exists_isArcBetween τ hτ.1) (hB.pairwise_inter_subset.mono (sep_subset 𝒯 _))
  refine ⟨𝓕', h', hg ▸ subset_union_left, ?_, ?_, fun G hBG ↦ hG G fun τ hτ ↦
    (hB.isRelOpenExceptFinite hfin hτ.1).trans hBG⟩
  · exact hg ▸ union_subset_union_right _ (sUnion_subset fun τ hτ ↦ hB.subset hτ.1)
  rintro x ⟨hxB, hxD⟩
  rw [hg]
  by_cases hxg : x ∈ discGrid 𝓕
  · exact Or.inl hxg
  obtain ⟨τ, hτ, hxτ⟩ := hB.sUnion_eq.symm ▸ hxB
  refine Or.inr ⟨τ, ⟨hτ, ?_⟩, hxτ⟩
  -- The arc through `x` does not meet the frontier of `D` except in its endpoints.
  obtain ⟨a, b, hab, hτg⟩ := hB.exists_isArcBetween τ hτ
  have hin : τ \ {a, b} ⊆ D := by
    refine hab.isConnected_sdiff.isPreconnected.subset_of_disjoint_frontier
      (disjoint_left.2 fun y hy hyD ↦ hy.2 (hτg.subset ⟨hy.1, h.frontier_subset_discGrid hyD⟩))
      ⟨x, ⟨hxτ, fun hx ↦ hxg (hτg.symm.subset hx).2⟩, hxD⟩
  exact hab.closure_sdiff ▸ closure_minimal hin h.isClosed

/-- **Refining a subdivision along finitely many curves.** Let `𝓑` be a finite family of sets with
finite pairwise intersections that also have finite intersection with the grid of a subdivision
of `D`. Suppose that every `B ∈ 𝓑` is cut into arcs by every set that contains the points of `B` in
the grid and meets `B` in finitely many points. Then the subdivision can be refined so that its grid
contains the parts in `D` of all these sets. -/
theorem exists_forall_inter_subset_discGrid (h𝓑 : 𝓑.Finite) (h : IsDiscSubdivision 𝓕 D)
    (hfin : ∀ B ∈ 𝓑, (B ∩ discGrid 𝓕).Finite) (hpw : 𝓑.Pairwise fun B B' ↦ (B ∩ B').Finite)
    (hcut : ∀ B ∈ 𝓑, ∀ F, (B ∩ F).Finite → B ∩ discGrid 𝓕 ⊆ F → ∃ 𝒯, IsArcSubdivision 𝒯 B F) :
    ∃ 𝓕', IsDiscSubdivision 𝓕' D ∧ discGrid 𝓕 ⊆ discGrid 𝓕' ∧ discGrid 𝓕' ⊆ discGrid 𝓕 ∪ ⋃₀ 𝓑 ∧
      (∀ B ∈ 𝓑, B ∩ D ⊆ discGrid 𝓕') ∧
      ∀ G, (∀ B ∈ 𝓑, IsRelOpenExceptFinite B G) → (∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) →
        ∀ A ∈ 𝓕', IsRelOpenExceptFinite (frontier A) G := by
  induction 𝓑, h𝓑 using Set.Finite.induction_on generalizing 𝓕 with
  | empty => exact ⟨𝓕, h, subset_rfl, by simp, by simp, fun _ _ h ↦ h⟩
  | @insert B 𝓑 hB _ ih =>
    have hB' := mem_insert B 𝓑
    obtain ⟨𝒯, h𝒯⟩ := hcut B hB' _ (hfin B hB') inter_subset_right
    obtain ⟨𝓕₁, h₁, hg₁, hg₁', hB₁, hG₁⟩ := h.exists_inter_subset_discGrid (hfin B hB') h𝒯
    have hfin₁ : ∀ C ∈ 𝓑, (C ∩ discGrid 𝓕₁).Finite := fun C hC ↦ by
      refine ((hfin C (mem_insert_of_mem B hC)).union
        (hpw (mem_insert_of_mem B hC) hB' fun h ↦ hB (h ▸ hC))).subset ?_
      exact (inter_subset_inter_right C hg₁').trans (inter_union_distrib_left C _ B).subset
    obtain ⟨𝓕₂, h₂, hg₂, hg₂', hB₂, hG₂⟩ := ih h₁ hfin₁ (hpw.mono (subset_insert B 𝓑))
      fun C hC F hF hCF ↦ hcut C (mem_insert_of_mem B hC) F hF
        ((inter_subset_inter_right C hg₁).trans hCF)
    refine ⟨𝓕₂, h₂, hg₁.trans hg₂, ?_, ?_, fun G h𝓑G hG ↦ ?_⟩
    · rw [sUnion_insert, ← union_assoc]
      exact hg₂'.trans (union_subset_union_left _ hg₁')
    · rintro C (rfl | hC)
      exacts [hB₁.trans hg₂, hB₂ C hC]
    · exact hG₂ G (fun C hC ↦ h𝓑G C (mem_insert_of_mem B hC)) (hG₁ G (h𝓑G B hB') hG)

/-- **Restricting a subdivision.** Let `D` be subdivided into tame discs, and let `S ⊆ D` be the
closure of its interior. If no interior of a member meets the frontier of `S`, then the members that
lie in `S` subdivide `S`. -/
theorem restrict (h : IsDiscSubdivision 𝓕 D) {S : Set X} (hS : closure (interior S) = S)
    (hSD : S ⊆ D) (hfr : ∀ A ∈ 𝓕, Disjoint (interior A) (frontier S)) :
    IsDiscSubdivision {A ∈ 𝓕 | A ⊆ S} S where
  finite := h.finite.subset (sep_subset _ _)
  isTameDisc A hA := h.isTameDisc A hA.1
  pairwise_disjoint_interior := h.pairwise_disjoint_interior.mono (sep_subset _ _)
  sUnion_eq := by
    have hcl : IsClosed (⋃₀ {A ∈ 𝓕 | A ⊆ S}) :=
      (h.finite.subset (sep_subset _ _)).isClosed_sUnion fun A hA ↦ (h.isTameDisc A hA.1).isClosed
    refine Subset.antisymm (sUnion_subset fun A (hA : A ∈ {A ∈ 𝓕 | A ⊆ S}) ↦ hA.2)
      (hS.symm.subset.trans (closure_minimal ?_ hcl))
    intro x hx
    by_contra hxn
    -- A member through `x` has interior points in `S` near `x`, so it lies in `S`.
    obtain ⟨A, hA, hxA⟩ := h.sUnion_eq.symm.subset (hSD (interior_subset hx))
    have hAt := h.isTameDisc A hA
    obtain ⟨y, hy, hyA⟩ := mem_closure_iff.1 (hAt.closure_interior.symm.subset hxA) (interior S)
      isOpen_interior hx
    have hAS : interior A ⊆ S := hAt.isConnected_interior.isPreconnected.subset_of_disjoint_frontier
      (hfr A hA) ⟨y, hyA, interior_subset hy⟩
    have hSc : IsClosed S := hS ▸ isClosed_closure
    exact hxn ⟨A, ⟨hA, hAt.closure_interior ▸ closure_minimal hAS hSc⟩, hxA⟩

/-- **Combining subdivisions.** Let `D` and `T` be subdivided into tame discs, and suppose that the
interior of every member of the subdivision of `D` lies in `T` or is disjoint from `T`. Then some of
the discs of the two families subdivide `D ∪ T`. -/
theorem exists_isDiscSubdivision_union {𝓖 : Set (Set X)} {T : Set X} (h : IsDiscSubdivision 𝓕 D)
    (hT : IsDiscSubdivision 𝓖 T)
    (hside : ∀ A ∈ 𝓕, interior A ⊆ T ∨ Disjoint (interior A) T) :
    ∃ 𝓗 ⊆ 𝓕 ∪ 𝓖, IsDiscSubdivision 𝓗 (D ∪ T) := by
  let 𝓕' : Set (Set X) := {A | A ∈ 𝓕 ∧ Disjoint (interior A) T}
  have h𝓕' : 𝓕' ⊆ 𝓕 := fun A hA ↦ hA.1
  refine ⟨𝓕' ∪ 𝓖, union_subset_union_left 𝓖 h𝓕', (h.finite.subset h𝓕').union hT.finite, ?_, ?_, ?_⟩
  · rintro A (hA | hA)
    exacts [h.isTameDisc A hA.1, hT.isTameDisc A hA]
  · rw [sUnion_union, hT.sUnion_eq]
    refine Subset.antisymm (union_subset_union_left T (sUnion_subset fun A hA ↦ h.subset hA.1))
      (union_subset (fun x hx ↦ ?_) subset_union_right)
    by_cases hxT : x ∈ T
    · exact Or.inr hxT
    obtain ⟨A, hA, hxA⟩ := h.sUnion_eq.symm ▸ hx
    refine Or.inl ⟨A, ⟨hA, (hside A hA).resolve_left fun hAT ↦ hxT ?_⟩, hxA⟩
    exact closure_minimal hAT hT.isClosed ((h.isTameDisc A hA).closure_interior.symm ▸ hxA)
  · have hdisj : ∀ A ∈ 𝓕', ∀ B ∈ 𝓖, Disjoint (interior A) (interior B) := fun A hA B hB ↦
      hA.2.mono_right (interior_subset.trans (hT.subset hB))
    exact pairwise_union.2 ⟨h.pairwise_disjoint_interior.mono h𝓕', hT.pairwise_disjoint_interior,
      fun A hA B hB _ ↦ ⟨hdisj A hA B hB, (hdisj A hA B hB).symm⟩⟩

end IsDiscSubdivision

/-- **Subdividing a union.** Let every member `D` of a finite family `𝓓` have a subdivision into
tame discs with a property `p`, whose grid contains the parts in `D` of the frontiers of all the
members of `𝓓`. Then the union of `𝓓` has a subdivision into tame discs with the property `p`. -/
theorem exists_isDiscSubdivision_sUnion_of_forall [T2Space X] {𝓓 : Set (Set X)}
    {p : Set X → Prop} (h𝓓 : 𝓓.Finite)
    (h : ∀ D ∈ 𝓓, ∃ 𝓕, IsDiscSubdivision 𝓕 D ∧ (∀ D' ∈ 𝓓, frontier D' ∩ D ⊆ discGrid 𝓕) ∧
      ∀ A ∈ 𝓕, p A) :
    ∃ 𝓕, IsDiscSubdivision 𝓕 (⋃₀ 𝓓) ∧ ∀ A ∈ 𝓕, p A := by
  -- Add the members of the family one after the other.
  induction 𝓓, h𝓓 using Set.Finite.induction_on with
  | empty => exact ⟨∅, ⟨finite_empty, by simp, by simp, pairwise_empty _⟩, by simp⟩
  | @insert D 𝓓 _ _ ih =>
    obtain ⟨𝓖, h𝓖, hp𝓖⟩ := ih fun D' hD' ↦ by
      obtain ⟨𝓕, h𝓕, hg, hp⟩ := h D' (mem_insert_of_mem D hD')
      exact ⟨𝓕, h𝓕, fun E hE ↦ hg E (mem_insert_of_mem D hE), hp⟩
    obtain ⟨𝓕, h𝓕, hg𝓕, hp𝓕⟩ := h D (mem_insert D 𝓓)
    -- The interior of a piece of `D` lies either inside or outside of every previous member.
    obtain ⟨𝓗, h𝓗, h𝓗D⟩ := h𝓕.exists_isDiscSubdivision_union h𝓖 fun A hA ↦ by
      rw [or_iff_not_imp_right, not_disjoint_iff]
      rintro ⟨x, hxA, D', hD', hxD'⟩
      refine subset_sUnion_of_subset 𝓓 D' ?_ hD'
      exact (h𝓕.isTameDisc A hA).isConnected_interior.isPreconnected.subset_of_disjoint_frontier
        (h𝓕.disjoint_interior_of_inter_subset hA (hg𝓕 D' (mem_insert_of_mem D hD')))
        ⟨x, hxA, hxD'⟩
    exact ⟨𝓗, (sUnion_insert D 𝓓).symm ▸ h𝓗D, fun A hA ↦ (h𝓗 hA).elim (hp𝓕 A) (hp𝓖 A)⟩

end TauCeti
