/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.TameDisc.Cover
public import TauCeti.Topology.TameDisc.Subdivision
import TauCeti.Topology.Frontier
import TauCeti.Topology.TameDisc.Crosscut

/-!
# Subdividing a compact surface into discs

Every compact Hausdorff surface without boundary is the union of finitely many tame closed discs
with disjoint interiors (`TauCeti.IsLocallyPlanar.exists_isDiscSubdivision_univ`). Moreover, there
is a set `G` that contains the frontiers of all these discs, such that each frontier is relatively
open in `G` apart from finitely many points. So the frontiers overlap in a controlled way: they form
a finite graph.

We start with a covering by finitely many tame discs whose frontiers have finite pairwise
intersections (`TauCeti.IsLocallyPlanar.exists_finite_isTameDisc_cover`), together with crosscuts of
these discs (`TauCeti.IsLocallyPlanar.exists_crosscuts`). Each disc `D` of the covering is first
subdivided along its crosscuts. After that the frontier of every other disc `D'` that enters the
interior of `D` meets the grid in at least two points, so the grid cuts it into arcs, and `D` can be
subdivided further along these arcs. In the end the grid in `D` contains the parts in `D` of all the
frontiers. So the interior of a piece of `D` lies either inside or outside of every other disc `D'`
of the covering. The pieces for the whole surface are selected by going through the covering: from
each disc we take the pieces that lie outside the previous discs.

The grid can also be made to contain finitely many given Jordan curves
(`TauCeti.IsLocallyPlanar.exists_isDiscSubdivision_sUnion`), if the discs of the covering are so
small that none of them contains one of the curves. Such a curve meets the frontier of every disc
that it enters in at least two points, so no crosscuts are needed for it. If the curves bound a
compact subset `S` of a surface, the pieces inside `S` form a subdivision of `S`
(`TauCeti.IsLocallyPlanar.exists_isDiscSubdivision_of_isCompact`).
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] {𝓓 𝓑 𝒞 𝓙 : Set (Set X)} {D J : Set X}

omit [T2Space X] in
/-- A Jordan curve that has points in the interior of a closed set `D` and points outside `D` meets
the frontier of `D` in at least two points, one on each of the two arcs between such points. -/
theorem IsJordanCurve.nontrivial_inter_frontier (hJ : IsJordanCurve J) (hD : IsClosed D)
    (h : (J ∩ interior D).Nonempty) (h' : ¬ J ⊆ D) : (J ∩ frontier D).Nontrivial := by
  obtain ⟨x, hx, hxD⟩ := h
  obtain ⟨y, hy, hyD⟩ := not_subset.1 h'
  obtain ⟨σ, τ, hσ, hτ, rfl, hi⟩ :=
    hJ.exists_isArcBetween hx hy fun h ↦ hyD (h ▸ interior_subset hxD)
  obtain ⟨p, hp, hpD⟩ := hσ.isConnected.isPreconnected.inter_frontier_nonempty
    ⟨x, hσ.left_mem, interior_subset hxD⟩ ⟨y, hσ.right_mem, hyD⟩
  obtain ⟨q, hq, hqD⟩ := hτ.isConnected.isPreconnected.inter_frontier_nonempty
    ⟨x, hτ.left_mem, interior_subset hxD⟩ ⟨y, hτ.right_mem, hyD⟩
  refine ⟨p, ⟨Or.inl hp, hpD⟩, q, ⟨Or.inr hq, hqD⟩, ?_⟩
  rintro rfl
  rcases hi.subset ⟨hp, hq⟩ with rfl | rfl
  exacts [disjoint_left.1 disjoint_interior_frontier hxD hpD, hyD (hD.frontier_subset hpD)]

/-- Let `𝓙` be a finite family of Jordan curves with finite pairwise intersections, such that every
member that enters the interior of a tame disc `D` meets its frontier or one of the given crosscuts
of `D` in at least two points. Then `D` can be subdivided such that its grid contains the parts in
`D` of all these curves. -/
private theorem exists_isDiscSubdivision_of_crosscuts (hD : IsTameDisc D) (h𝓙 : 𝓙.Finite)
    (hJ : ∀ J ∈ 𝓙, IsJordanCurve J) (hpw : 𝓙.Pairwise fun J J' ↦ (J ∩ J').Finite)
    (hJD : ∀ J ∈ 𝓙, (J ∩ interior D).Nonempty → (J ∩ frontier D).Finite) (h𝒞 : 𝒞.Finite)
    (h𝒞pw : 𝒞.Pairwise fun σ τ ↦ (σ ∩ τ).Finite) (h𝒞𝓙 : ∀ σ ∈ 𝒞, ∀ J ∈ 𝓙, (σ ∩ J).Finite)
    (h𝒞D : ∀ σ ∈ 𝒞, (σ ∩ frontier D).Finite)
    (hcross : ∀ J ∈ 𝓙, (J ∩ interior D).Nonempty → (J ∩ frontier D).Nontrivial ∨
      ∃ σ ∈ 𝒞, (∃ a ∈ frontier D, ∃ b ∈ frontier D, IsArcBetween a b σ) ∧ σ ⊆ D ∧
        (σ ∩ J).Nontrivial) :
    ∃ 𝓕, IsDiscSubdivision 𝓕 D ∧ (∀ J ∈ 𝓙, J ∩ D ⊆ discGrid 𝓕) ∧
      ∀ G, IsRelOpenExceptFinite (frontier D) G → (∀ J ∈ 𝓙, IsRelOpenExceptFinite J G) →
        (∀ σ ∈ 𝒞, IsRelOpenExceptFinite σ G) → ∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G := by
  -- First subdivide `D` along its crosscuts.
  let 𝒞' : Set (Set X) :=
    {σ | σ ∈ 𝒞 ∧ (∃ a ∈ frontier D, ∃ b ∈ frontier D, IsArcBetween a b σ) ∧ σ ⊆ D}
  have h𝒞' : 𝒞' ⊆ 𝒞 := fun σ hσ ↦ hσ.1
  obtain ⟨𝓕₁, h₁, hg₁, hg₁', hB₁, hG₁⟩ :=
    hD.isDiscSubdivision_singleton.exists_forall_inter_subset_discGrid
      (h𝒞.subset h𝒞') (fun σ hσ ↦ by simpa using h𝒞D σ hσ.1) (h𝒞pw.mono h𝒞') (by
        rintro σ ⟨-, ⟨a, ha, b, hb, hab⟩, -⟩ F hF hσF
        rw [discGrid_singleton] at hσF
        exact hab.exists_isArcSubdivision hF (hσF ⟨hab.left_mem, ha⟩) (hσF ⟨hab.right_mem, hb⟩))
  rw [discGrid_singleton] at hg₁ hg₁'
  -- Then subdivide along the curves that enter the interior of `D`.
  let 𝓙' : Set (Set X) := {J | J ∈ 𝓙 ∧ (J ∩ interior D).Nonempty}
  have h𝓙' : 𝓙' ⊆ 𝓙 := fun J hJ ↦ hJ.1
  obtain ⟨𝓕₂, h₂, -, -, hB₂, hG₂⟩ :=
    h₁.exists_forall_inter_subset_discGrid (𝓑 := 𝓙') (h𝓙.subset h𝓙') (by
        rintro J hJ'
        refine ((hJD J hJ'.1 hJ'.2).union
          ((h𝒞.subset h𝒞').biUnion fun σ hσ ↦ h𝒞𝓙 σ hσ.1 J hJ'.1)).subset ?_
        rintro x ⟨hx, hxg⟩
        rcases hg₁' hxg with h | ⟨σ, hσ, hxσ⟩
        exacts [Or.inl ⟨hx, h⟩, Or.inr (mem_iUnion₂.2 ⟨σ, hσ, hxσ, hx⟩)]) (hpw.mono h𝓙') (by
        rintro J hJ' F hF hF'
        refine (hJ J hJ'.1).exists_isArcSubdivision hF ?_
        rcases hcross J hJ'.1 hJ'.2 with h | ⟨σ, hσ, hab, hσD, h⟩
        · exact h.mono fun x hx ↦ ⟨hx.1, hF' ⟨hx.1, hg₁ hx.2⟩⟩
        · exact h.mono fun x hx ↦ ⟨hx.2, hF' ⟨hx.2, hB₁ σ ⟨hσ, hab, hσD⟩ ⟨hx.1, hσD hx.1⟩⟩⟩)
  refine ⟨𝓕₂, h₂, fun J hJ' ↦ ?_, fun G hGD hG𝓙 hG𝒞 ↦ hG₂ G (fun J hJ' ↦ hG𝓙 J hJ'.1)
    (hG₁ G (fun σ hσ ↦ hG𝒞 σ hσ.1) (by simpa using hGD))⟩
  by_cases h : (J ∩ interior D).Nonempty
  · exact hB₂ J ⟨hJ', h⟩
  · rintro x ⟨hx, hxD⟩
    refine h₂.frontier_subset_discGrid (by_contra fun hxf ↦ h ⟨x, hx, ?_⟩)
    exact (mem_interior_iff_notMem_frontier hxD).2 hxf

/-- If the part in `D` of a set `J` lies in the grid of a subdivision of `D`, then `J` does not meet
the interiors of the discs of the subdivision. -/
theorem IsDiscSubdivision.disjoint_interior_of_inter_subset {𝓕 : Set (Set X)} {A : Set X}
    (h : IsDiscSubdivision 𝓕 D) (hA : A ∈ 𝓕) (hJ : J ∩ D ⊆ discGrid 𝓕) :
    Disjoint (interior A) J :=
  disjoint_left.2 fun _ hy hyJ ↦ disjoint_left.1 (h.disjoint_interior_discGrid hA) hy
    (hJ ⟨hyJ, h.subset hA (interior_subset hy)⟩)

/-- **Subdividing a union.** Let every member `D` of a finite family `𝓓` have a subdivision into
tame discs with a property `p`, whose grid contains the parts in `D` of the frontiers of all the
members of `𝓓`. Then the union of `𝓓` has a subdivision into tame discs with the property `p`. -/
theorem exists_isDiscSubdivision_sUnion_of_forall {p : Set X → Prop} (h𝓓 : 𝓓.Finite)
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

/-- **Finitely many discs and curves in general position.** Let `𝓓` be a finite family of tame discs
in a surface, and `𝓑` a finite family of Jordan curves that can be crossed finitely often. Suppose
that the members of `𝓑` and the frontiers of the discs have finite pairwise intersections, and that
no member of `𝓑` lies in one of the discs. Then the union of the discs is subdivided into finitely
many tame discs whose interiors do not meet the curves. The frontiers of these discs, and the union
of the curves, are relatively open in a set `G` apart from finitely many points, in the sense of
`TauCeti.IsRelOpenExceptFinite`. -/
theorem IsLocallyPlanar.exists_isDiscSubdivision_sUnion (hX : IsLocallyPlanar X) (h𝓓 : 𝓓.Finite)
    (htame : ∀ D ∈ 𝓓, IsTameDisc D)
    (hpw : 𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite) (h𝓑 : 𝓑.Finite)
    (h𝓑J : ∀ B ∈ 𝓑, IsJordanCurve B) (h𝓑f : ∀ B ∈ 𝓑, HasFiniteCrossings B)
    (h𝓑pw : 𝓑.Pairwise fun B B' ↦ (B ∩ B').Finite)
    (h𝓑𝓓 : ∀ B ∈ 𝓑, ∀ D ∈ 𝓓, (B ∩ frontier D).Finite) (hsub : ∀ B ∈ 𝓑, ∀ D ∈ 𝓓, ¬ B ⊆ D) :
    ∃ (𝓕 : Set (Set X)) (G : Set X), IsDiscSubdivision 𝓕 (⋃₀ 𝓓) ∧
      (∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) ∧ IsRelOpenExceptFinite (⋃₀ 𝓑) G ∧
      ∀ A ∈ 𝓕, Disjoint (interior A) (⋃₀ 𝓑) := by
  have h𝓑c : ∀ B ∈ 𝓑, IsClosed B := fun B hB ↦ (h𝓑J B hB).isClosed
  obtain ⟨𝒞, h𝒞, h𝒞c, h𝒞pw, h𝒞𝓑, h𝒞𝓓, hcross⟩ :=
    hX.exists_crosscuts h𝓓 htame hpw h𝓑 h𝓑c h𝓑f h𝓑pw h𝓑𝓓
  -- The curves are the frontiers and the members of `𝓑`; the ambient graph also has the crosscuts.
  let 𝓙 : Set (Set X) := frontier '' 𝓓 ∪ 𝓑
  let 𝒜 : Set (Set X) := frontier '' 𝓓 ∪ (𝓑 ∪ 𝒞)
  have h𝒜 : ∀ A ∈ 𝒜, IsRelOpenExceptFinite A (⋃₀ 𝒜) := fun A hA ↦ isRelOpenExceptFinite_sUnion
    ((h𝓓.image _).union (h𝓑.union h𝒞))
    (isClosed_of_mem_image_frontier_union fun σ hσ ↦ hσ.elim (h𝓑c σ) (h𝒞c σ))
    (pairwise_finite_inter_image_frontier_union hpw
      (pairwise_union.2 ⟨h𝓑pw, h𝒞pw, fun B hB σ hσ _ ↦
        ⟨inter_comm σ B ▸ h𝒞𝓑 σ hσ B hB, h𝒞𝓑 σ hσ B hB⟩⟩)
      fun σ hσ ↦ hσ.elim (h𝓑𝓓 σ) (h𝒞𝓓 σ)) hA
  have hsubdiv : ∀ D ∈ 𝓓, ∃ 𝓕, IsDiscSubdivision 𝓕 D ∧ (∀ J ∈ 𝓙, J ∩ D ⊆ discGrid 𝓕) ∧
      ∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) (⋃₀ 𝒜) := by
    intro D hD
    obtain ⟨𝓕, h, hg, hG⟩ := exists_isDiscSubdivision_of_crosscuts (𝓙 := 𝓙) (htame D hD)
      ((h𝓓.image _).union h𝓑)
      (by
        rintro _ (⟨D', hD', rfl⟩ | hB)
        exacts [(htame D' hD').isJordanCurve_frontier, h𝓑J _ hB])
      (pairwise_finite_inter_image_frontier_union hpw h𝓑pw h𝓑𝓓)
      (by
        rintro _ (⟨D', hD', rfl⟩ | hB) ⟨x, hx, hxD⟩
        · refine hpw hD' hD ?_
          rintro rfl
          exact disjoint_left.1 disjoint_interior_frontier hxD hx
        · exact h𝓑𝓓 _ hB D hD) h𝒞 h𝒞pw
      (by
        rintro σ hσ _ (⟨D', hD', rfl⟩ | hB)
        exacts [h𝒞𝓓 σ hσ D' hD', h𝒞𝓑 σ hσ _ hB]) (fun σ hσ ↦ h𝒞𝓓 σ hσ D hD)
      (by
        rintro _ (⟨D', hD', rfl⟩ | hB) hne
        · exact hcross D hD D' hD' hne
        · exact Or.inl ((h𝓑J _ hB).nontrivial_inter_frontier (htame D hD).isClosed hne
            (hsub _ hB D hD)))
    exact ⟨𝓕, h, hg, hG _ (h𝒜 _ (Or.inl ⟨D, hD, rfl⟩))
      (fun J hJ ↦ h𝒜 J (hJ.imp_right Or.inl)) fun σ hσ ↦ h𝒜 σ (Or.inr (Or.inr hσ))⟩
  -- The interiors of the pieces do not meet the curves, since these lie in the grids.
  obtain ⟨𝓕, h𝓕, hG⟩ := exists_isDiscSubdivision_sUnion_of_forall
    (p := fun A ↦ IsRelOpenExceptFinite (frontier A) (⋃₀ 𝒜) ∧ Disjoint (interior A) (⋃₀ 𝓑)) h𝓓
    fun D hD ↦ by
      obtain ⟨𝓕, h, hg, hG⟩ := hsubdiv D hD
      exact ⟨𝓕, h, fun D' hD' ↦ hg _ (Or.inl ⟨D', hD', rfl⟩), fun A hA ↦ ⟨hG A hA,
        disjoint_sUnion_right.2 fun B hB ↦ h.disjoint_interior_of_inter_subset hA
          (hg B (Or.inr hB))⟩⟩
  exact ⟨𝓕, _, h𝓕, fun A hA ↦ (hG A hA).1, .sUnion h𝓑 fun B hB ↦ h𝒜 B (Or.inr (Or.inl hB)),
    fun A hA ↦ (hG A hA).2⟩

/-- **A compact surface is subdivided into finitely many discs.** A compact Hausdorff space `X` that
is locally planar is the union of finitely many tame discs with disjoint interiors, whose frontiers
are relatively open in a set `G` apart from finitely many points, in the sense of
`TauCeti.IsRelOpenExceptFinite`. -/
theorem IsLocallyPlanar.exists_isDiscSubdivision_univ [CompactSpace X] (hX : IsLocallyPlanar X) :
    ∃ (𝓕 : Set (Set X)) (G : Set X), IsDiscSubdivision 𝓕 univ ∧
      ∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G := by
  obtain ⟨𝓓, h𝓓, htame, hpw, hcov⟩ := hX.exists_finite_isTameDisc_cover
  obtain ⟨𝓕, G, h𝓕, hG, -⟩ := hX.exists_isDiscSubdivision_sUnion (𝓑 := ∅) h𝓓 htame hpw
    finite_empty (by simp) (by simp) (pairwise_empty _) (by simp) (by simp)
  have : ⋃₀ 𝓓 = univ := univ_subset_iff.1 <| by
    rw [← hcov, sUnion_eq_biUnion]
    exact iUnion₂_mono fun D _ ↦ interior_subset
  exact ⟨𝓕, G, this ▸ h𝓕, hG⟩

/-- **A compact subsurface is subdivided into finitely many discs.** Let `S` be a compact subset of
a locally planar Hausdorff space that is the closure of its interior and whose frontier is the union
of finitely many Jordan curves that can be crossed finitely often and have finite pairwise
intersections. Then `S` is the union of finitely many tame discs with disjoint interiors. The
frontiers of these discs, and the frontier of `S`, are relatively open in a set `G` apart from
finitely many points, in the sense of `TauCeti.IsRelOpenExceptFinite`. -/
theorem IsLocallyPlanar.exists_isDiscSubdivision_of_isCompact (hX : IsLocallyPlanar X) {S : Set X}
    (hS : IsCompact S) (hSc : closure (interior S) = S) (h𝓑 : 𝓑.Finite)
    (h𝓑J : ∀ B ∈ 𝓑, IsJordanCurve B) (h𝓑f : ∀ B ∈ 𝓑, HasFiniteCrossings B)
    (h𝓑pw : 𝓑.Pairwise fun B B' ↦ (B ∩ B').Finite) (hfr : frontier S = ⋃₀ 𝓑) :
    ∃ (𝓕 : Set (Set X)) (G : Set X), IsDiscSubdivision 𝓕 S ∧
      (∀ A ∈ 𝓕, IsRelOpenExceptFinite (frontier A) G) ∧ IsRelOpenExceptFinite (frontier S) G := by
  have h𝓑c : ∀ B ∈ 𝓑, IsClosed B := fun B hB ↦ (h𝓑J B hB).isClosed
  -- Every point has a neighbourhood that contains none of the curves.
  have hU : ∀ x : X, ∃ U ∈ nhds x, ∀ B ∈ 𝓑, ¬ B ⊆ U := by
    intro x
    have : Nonempty X := ⟨x⟩
    have hb : ∀ B ∈ 𝓑, ∃ b ∈ B, b ≠ x := fun B hB ↦
      (not_subsingleton_iff.1 (h𝓑J B hB).not_subsingleton).exists_ne x
    choose! b hbB hbx using hb
    refine ⟨(b '' 𝓑)ᶜ, (h𝓑.image b).isClosed.isOpen_compl.mem_nhds ?_,
      fun B hB h ↦ h (hbB B hB) (mem_image_of_mem b hB)⟩
    rintro ⟨B, hB, h⟩
    exact hbx B hB h
  choose U hU h𝓑U using hU
  obtain ⟨𝓓, h𝓓, htame, h𝓓U, h𝓓𝓑, hpw, hcov⟩ := hX.exists_finite_isTameDisc_cover_of_isCompact hS
    (h𝓑.isClosed_sUnion h𝓑c) (.sUnion h𝓑 hX.hasFiniteCrossings_empty h𝓑c h𝓑pw h𝓑f)
    fun x _ ↦ hU x
  obtain ⟨𝓕, G, h𝓕, hG, h𝓑G, hdisj⟩ := hX.exists_isDiscSubdivision_sUnion h𝓓 htame hpw h𝓑 h𝓑J h𝓑f
    h𝓑pw (fun B hB D hD ↦ (h𝓓𝓑 D hD).subset fun x hx ↦ ⟨hx.2, B, hB, hx.1⟩)
    fun B hB D hD hBD ↦ by
      obtain ⟨x, -, hxD⟩ := h𝓓U D hD
      exact h𝓑U x B hB (hBD.trans hxD)
  refine ⟨_, G, h𝓕.restrict hSc (hcov.trans ?_) (hfr.symm ▸ hdisj), fun A hA ↦ hG A hA.1,
    hfr.symm ▸ h𝓑G⟩
  rw [sUnion_eq_biUnion]
  exact iUnion₂_mono fun D _ ↦ interior_subset

end TauCeti
