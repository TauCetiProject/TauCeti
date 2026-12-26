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

## Main results

* `TauCeti.IsLocallyPlanar.exists_isDiscSubdivision_univ`: a subdivision of a compact surface into
  tame discs.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [T2Space X] {𝓓 𝒞 : Set (Set X)} {D : Set X}

/-- A disc of a finite family, for which all necessary crosscuts are given, can be subdivided such
that its grid contains the parts in the disc of the frontiers of all discs of the family. -/
private theorem exists_isDiscSubdivision_of_crosscuts (h𝓓 : 𝓓.Finite)
    (htame : ∀ D ∈ 𝓓, IsTameDisc D)
    (hpw : 𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite) (h𝒞 : 𝒞.Finite)
    (h𝒞pw : 𝒞.Pairwise fun σ τ ↦ (σ ∩ τ).Finite)
    (h𝒞𝓓 : ∀ σ ∈ 𝒞, ∀ D ∈ 𝓓, (σ ∩ frontier D).Finite) (hD : D ∈ 𝓓)
    (hcross : ∀ D' ∈ 𝓓, (frontier D' ∩ interior D).Nonempty →
      (frontier D' ∩ frontier D).Nontrivial ∨
        ∃ σ ∈ 𝒞, (∃ a ∈ frontier D, ∃ b ∈ frontier D, IsArcBetween a b σ) ∧ σ ⊆ D ∧
          (σ ∩ frontier D').Nontrivial) :
    ∃ 𝓕, IsDiscSubdivision 𝓕 D ∧ (∀ D' ∈ 𝓓, frontier D' ∩ D ⊆ discGrid 𝓕) ∧
      ∀ G, (∀ D' ∈ 𝓓, HasFiniteBoundaryIn (frontier D') G) →
        (∀ σ ∈ 𝒞, HasFiniteBoundaryIn σ G) → ∀ A ∈ 𝓕, HasFiniteBoundaryIn (frontier A) G := by
  -- First subdivide along the crosscuts.
  let 𝓑 : Set (Set X) :=
    {σ | σ ∈ 𝒞 ∧ (∃ a ∈ frontier D, ∃ b ∈ frontier D, IsArcBetween a b σ) ∧ σ ⊆ D}
  have h𝓑𝒞 : 𝓑 ⊆ 𝒞 := fun σ hσ ↦ hσ.1
  obtain ⟨𝓕₁, h₁, hg₁, hg₁', hB₁, hG₁⟩ :=
    (htame D hD).isDiscSubdivision_singleton.exists_insert_curves (h𝒞.subset h𝓑𝒞)
      (fun σ hσ ↦ by simpa using h𝒞𝓓 σ hσ.1 D hD) (h𝒞pw.mono h𝓑𝒞) (by
        rintro σ ⟨-, ⟨a, ha, b, hb, hab⟩, -⟩ F hF hσF
        rw [discGrid_singleton] at hσF
        exact hab.exists_isArcSubdivision hF (hσF ⟨hab.left_mem, ha⟩) (hσF ⟨hab.right_mem, hb⟩))
  rw [discGrid_singleton] at hg₁ hg₁'
  -- Then subdivide along the frontiers of the other discs that enter the interior of `D`.
  let 𝓓' : Set (Set X) := {D' | D' ∈ 𝓓 ∧ (frontier D' ∩ interior D).Nonempty}
  have h𝓓' : 𝓓' ⊆ 𝓓 := fun D' hD' ↦ hD'.1
  have hne : ∀ D' ∈ 𝓓', D' ≠ D := by
    rintro _ ⟨-, x, hx, hx'⟩ rfl
    exact disjoint_left.1 disjoint_interior_frontier hx' hx
  obtain ⟨𝓕₂, h₂, hg₂, -, hB₂, hG₂⟩ :=
    h₁.exists_insert_curves (𝓑 := frontier '' 𝓓') ((h𝓓.subset h𝓓').image _) (by
        rintro _ ⟨D', hD', rfl⟩
        refine ((hpw hD'.1 hD (hne D' hD')).union
          ((h𝒞.subset h𝓑𝒞).biUnion fun σ hσ ↦ h𝒞𝓓 σ hσ.1 D' hD'.1)).subset ?_
        rintro x ⟨hx, hxg⟩
        rcases hg₁' hxg with h | ⟨σ, hσ, hxσ⟩
        exacts [Or.inl ⟨hx, h⟩, Or.inr (mem_iUnion₂.2 ⟨σ, hσ, hxσ, hx⟩)]) (by
        rintro _ ⟨D', hD', rfl⟩ _ ⟨E, hE, rfl⟩ hDE
        exact hpw hD'.1 hE.1 fun h ↦ hDE (h ▸ rfl)) (by
        rintro _ ⟨D', hD', rfl⟩ F hF hF'
        refine (htame D' hD'.1).isJordanCurve_frontier.exists_isArcSubdivision hF ?_
        rcases hcross D' hD'.1 hD'.2 with h | ⟨σ, hσ, hab, hσD, h⟩
        · exact h.mono fun x hx ↦ ⟨hx.1, hF' ⟨hx.1, hg₁ hx.2⟩⟩
        · exact h.mono fun x hx ↦ ⟨hx.2, hF' ⟨hx.2, hB₁ σ ⟨hσ, hab, hσD⟩ ⟨hx.1, hσD hx.1⟩⟩⟩)
  refine ⟨𝓕₂, h₂, fun D' hD' ↦ ?_, fun G hG𝓓 hG𝒞 ↦ hG₂ G ?_ (hG₁ G (fun σ hσ ↦ hG𝒞 σ hσ.1) ?_)⟩
  · by_cases h : (frontier D' ∩ interior D).Nonempty
    · exact hB₂ _ ⟨D', ⟨hD', h⟩, rfl⟩
    · rintro x ⟨hx, hxD⟩
      refine h₂.frontier_subset (by_contra fun hxf ↦ h ⟨x, hx, ?_⟩)
      exact (htame D hD).mem_interior_of_notMem_frontier hxD hxf
  · rintro _ ⟨D', hD', rfl⟩
    exact hG𝓓 D' hD'.1
  · rintro _ rfl
    exact hG𝓓 _ hD

/-- **A compact surface is subdivided into finitely many discs.** A compact Hausdorff space `X` that
is locally planar is the union of finitely many tame discs with disjoint interiors, whose frontiers
lie in a set `G` and have finite boundary in `G` in the sense of `TauCeti.HasFiniteBoundaryIn`. -/
theorem IsLocallyPlanar.exists_isDiscSubdivision_univ [CompactSpace X] (hX : IsLocallyPlanar X) :
    ∃ (𝓕 : Set (Set X)) (G : Set X), IsDiscSubdivision 𝓕 univ ∧
      ∀ A ∈ 𝓕, HasFiniteBoundaryIn (frontier A) G := by
  obtain ⟨𝓓, h𝓓, htame, hpw, hcov⟩ := hX.exists_finite_isTameDisc_cover
  obtain ⟨𝒞, h𝒞, h𝒞c, h𝒞pw, h𝒞𝓓, hcross⟩ := hX.exists_crosscuts h𝓓 htame hpw
  -- The ambient graph consists of all frontiers and all crosscuts.
  let 𝒜 : Set (Set X) := frontier '' 𝓓 ∪ 𝒞
  have h𝒜 : ∀ A ∈ 𝒜, HasFiniteBoundaryIn A (⋃₀ 𝒜) := by
    refine fun A hA ↦ hasFiniteBoundaryIn_sUnion ((h𝓓.image _).union h𝒞) ?_ ?_ hA
    · rintro _ (⟨D, -, rfl⟩ | hσ)
      exacts [isClosed_frontier, h𝒞c _ hσ]
    · rintro _ (⟨D, hD, rfl⟩ | hσ) _ (⟨D', hD', rfl⟩ | hτ) hne
      · exact hpw hD hD' fun h ↦ hne (h ▸ rfl)
      · exact inter_comm _ (frontier D) ▸ h𝒞𝓓 _ hτ D hD
      · exact h𝒞𝓓 _ hσ D' hD'
      · exact h𝒞pw hσ hτ hne
  have hsub : ∀ D ∈ 𝓓, ∃ 𝓕, IsDiscSubdivision 𝓕 D ∧ (∀ D' ∈ 𝓓, frontier D' ∩ D ⊆ discGrid 𝓕) ∧
      ∀ A ∈ 𝓕, HasFiniteBoundaryIn (frontier A) (⋃₀ 𝒜) := by
    intro D hD
    obtain ⟨𝓕, h, hg, hG⟩ := exists_isDiscSubdivision_of_crosscuts h𝓓 htame hpw h𝒞 h𝒞pw h𝒞𝓓 hD
      (hcross D hD)
    exact ⟨𝓕, h, hg, hG _ (fun D' hD' ↦ h𝒜 _ (Or.inl ⟨D', hD', rfl⟩)) fun σ hσ ↦ h𝒜 σ (Or.inr hσ)⟩
  -- Add the discs of the covering one after the other.
  suffices h : ∀ 𝓢 : Set (Set X), 𝓢.Finite → 𝓢 ⊆ 𝓓 → ∃ 𝓕, IsDiscSubdivision 𝓕 (⋃₀ 𝓢) ∧
      ∀ A ∈ 𝓕, HasFiniteBoundaryIn (frontier A) (⋃₀ 𝒜) by
    obtain ⟨𝓕, h𝓕, hG⟩ := h 𝓓 h𝓓 subset_rfl
    have : ⋃₀ 𝓓 = univ := univ_subset_iff.1 <| by
      rw [← hcov, sUnion_eq_biUnion]
      exact iUnion₂_mono fun D _ ↦ interior_subset
    exact ⟨𝓕, _, this ▸ h𝓕, hG⟩
  intro 𝓢 h𝓢
  induction 𝓢, h𝓢 using Set.Finite.induction_on with
  | empty =>
    exact fun _ ↦ ⟨∅, ⟨finite_empty, by simp, by simp, pairwise_empty _⟩, by simp⟩
  | @insert D 𝓢 _ h𝓢fin ih =>
    intro hsub𝓓
    have h𝓢 : 𝓢 ⊆ 𝓓 := (subset_insert D 𝓢).trans hsub𝓓
    obtain ⟨𝓖, h𝓖, hG𝓖⟩ := ih h𝓢
    obtain ⟨𝓕, h𝓕, hg𝓕, hG𝓕⟩ := hsub D (hsub𝓓 (mem_insert D 𝓢))
    -- The interior of a piece of `D` does not meet the frontiers of the previous discs.
    obtain ⟨𝓗, h𝓗, h𝓗D⟩ := h𝓕.exists_union h𝓖 fun A hA ↦ by
      rw [or_iff_not_imp_right, not_disjoint_iff]
      rintro ⟨x, hxA, D', hD', hxD'⟩
      refine subset_sUnion_of_subset 𝓢 D' ?_ hD'
      refine (h𝓕.isTameDisc A hA).isConnected_interior.isPreconnected.subset_of_disjoint_frontier
        (disjoint_left.2 fun y hy hyD' ↦ ?_) ⟨x, hxA, hxD'⟩
      exact disjoint_left.1 (h𝓕.disjoint_interior_discGrid hA) hy
        (hg𝓕 D' (h𝓢 hD') ⟨hyD', h𝓕.subset hA (interior_subset hy)⟩)
    exact ⟨𝓗, (sUnion_insert D 𝓢).symm ▸ h𝓗D, fun A hA ↦ (h𝓗 hA).elim (hG𝓕 A) (hG𝓖 A)⟩

end TauCeti
