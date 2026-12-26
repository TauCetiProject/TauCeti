/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import TauCeti.Topology.Arc.Basic
import Mathlib.Data.Set.Card

/-!
# Cutting arcs and Jordan curves at finitely many points

A finite set `F` containing the endpoints of an arc `σ` cuts `σ` into finitely many arcs, each of
which meets `F` exactly in its own two endpoints, and any two of which meet only in `F`. The same
holds for a Jordan curve with at least two points in `F`. The predicate
`TauCeti.IsArcSubdivision 𝒯 B F` says that the family `𝒯` of arcs cuts the set `B` in this way.

The pieces are used as edges of finite graphs `G` in a surface. What matters there is that a piece
`S`, or a union of pieces, is relatively open in `G` apart from finitely many points; this is the
predicate `TauCeti.HasFiniteBoundaryIn S G`. It is transitive and passes to unions of two sets.

## Main definitions

* `TauCeti.IsArcSubdivision`: a finite family of arcs cutting a set at a set of points.
* `TauCeti.HasFiniteBoundaryIn`: `S ⊆ G`, and only finitely many points of `S` are limits of
  `G \ S`.

## Main results

* `TauCeti.IsArcBetween.exists_isArcSubdivision` and
  `TauCeti.IsJordanCurve.exists_isArcSubdivision`: cutting an arc or a Jordan curve at finitely many
  points.
* `TauCeti.IsArcSubdivision.hasFiniteBoundaryIn`: a piece has finite boundary in the whole set.
* `TauCeti.hasFiniteBoundaryIn_sUnion`: a member of a finite family of closed sets with finite
  pairwise intersections has finite boundary in the union.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-! ### Subdivisions into arcs -/

/-- The finite family `𝒯` of arcs **cuts the set `B` at `F`**: its union is `B`, every member meets
`F` exactly in its two endpoints, and two different members meet only in `F`. -/
structure IsArcSubdivision (𝒯 : Set (Set X)) (B F : Set X) : Prop where
  /-- There are finitely many pieces. -/
  finite : 𝒯.Finite
  /-- The pieces cover exactly `B`. -/
  sUnion_eq : ⋃₀ 𝒯 = B
  /-- Every piece is an arc that meets `F` exactly in its endpoints. -/
  exists_isArcBetween : ∀ τ ∈ 𝒯, ∃ x y, IsArcBetween x y τ ∧ τ ∩ F = {x, y}
  /-- Two pieces meet only in `F`. -/
  pairwise_inter_subset : 𝒯.Pairwise fun τ τ' ↦ τ ∩ τ' ⊆ F

variable {𝒯 𝒯₁ 𝒯₂ : Set (Set X)} {B B₁ B₂ F S T G C σ τ : Set X} {x y : X}

namespace IsArcSubdivision

/-- A piece of a subdivision lies in the subdivided set. -/
theorem subset (h : IsArcSubdivision 𝒯 B F) (hτ : τ ∈ 𝒯) : τ ⊆ B :=
  h.sUnion_eq ▸ subset_sUnion_of_mem hτ

/-- Subdivisions of two sets that meet only in `F` combine to a subdivision of the union. -/
theorem union (h₁ : IsArcSubdivision 𝒯₁ B₁ F) (h₂ : IsArcSubdivision 𝒯₂ B₂ F)
    (h : B₁ ∩ B₂ ⊆ F) : IsArcSubdivision (𝒯₁ ∪ 𝒯₂) (B₁ ∪ B₂) F where
  finite := h₁.finite.union h₂.finite
  sUnion_eq := by rw [sUnion_union, h₁.sUnion_eq, h₂.sUnion_eq]
  exists_isArcBetween := by
    rintro τ (hτ | hτ)
    exacts [h₁.exists_isArcBetween τ hτ, h₂.exists_isArcBetween τ hτ]
  pairwise_inter_subset := by
    refine pairwise_union.2 ⟨h₁.pairwise_inter_subset, h₂.pairwise_inter_subset,
      fun τ hτ τ' hτ' _ ↦ ⟨?_, ?_⟩⟩
    · exact (inter_subset_inter (h₁.subset hτ) (h₂.subset hτ')).trans h
    · exact (inter_comm τ' τ ▸ inter_subset_inter (h₁.subset hτ) (h₂.subset hτ')).trans h

/-- A piece of a subdivision contains only points of `F` that are limits of the other pieces. -/
theorem closure_sdiff_inter_subset [T2Space X] (h : IsArcSubdivision 𝒯 B F) (hτ : τ ∈ 𝒯) :
    closure (B \ τ) ∩ τ ⊆ F := by
  have hcl : IsClosed (⋃₀ (𝒯 \ {τ})) := by
    rw [sUnion_eq_biUnion]
    refine (h.finite.subset sdiff_subset).isClosed_biUnion fun ρ hρ ↦ ?_
    obtain ⟨x, y, hxy, -⟩ := h.exists_isArcBetween ρ hρ.1
    exact hxy.isClosed
  have hsub : B \ τ ⊆ ⋃₀ (𝒯 \ {τ}) := by
    rintro z ⟨hz, hzτ⟩
    obtain ⟨ρ, hρ, hzρ⟩ := h.sUnion_eq.symm ▸ hz
    exact ⟨ρ, ⟨hρ, fun hρτ ↦ hzτ (hρτ ▸ hzρ)⟩, hzρ⟩
  rintro z ⟨hz, hzτ⟩
  obtain ⟨ρ, hρ, hzρ⟩ := closure_minimal hsub hcl hz
  exact h.pairwise_inter_subset hρ.1 hτ hρ.2 ⟨hzρ, hzτ⟩

end IsArcSubdivision

/-- **An arc is cut into arcs by a finite set of points** containing its endpoints. -/
theorem IsArcBetween.exists_isArcSubdivision (h : IsArcBetween x y σ) (hF : F.Finite)
    (hx : x ∈ F) (hy : y ∈ F) : ∃ 𝒯, IsArcSubdivision 𝒯 σ F := by
  -- Induction on the number of points of `F` in the interior of the arc.
  induction hn : ((σ ∩ F) \ {x, y}).ncard using Nat.strong_induction_on generalizing σ x y with
  | ind n ih =>
  by_cases H : σ ∩ F ⊆ {x, y}
  · refine ⟨{σ}, finite_singleton σ, sUnion_singleton σ, ?_, pairwise_singleton _ _⟩
    rintro _ rfl
    exact ⟨x, y, h, H.antisymm (Set.pair_subset ⟨h.left_mem, hx⟩ ⟨h.right_mem, hy⟩)⟩
  obtain ⟨z, ⟨hzσ, hzF⟩, hz⟩ := not_subset.1 H
  obtain ⟨hzx, hzy⟩ := not_or.1 hz
  obtain ⟨σ₁, σ₂, h₁, h₂, rfl, hi⟩ := h.exists_split hzσ hzx hzy
  have hfin : (((σ₁ ∪ σ₂) ∩ F) \ {x, y}).Finite := (hF.subset inter_subset_right).sdiff
  have hy₁ : y ∉ σ₁ := fun hy₁ ↦ hzy (hi.subset ⟨hy₁, h₂.right_mem⟩).symm
  have hx₂ : x ∉ σ₂ := fun hx₂ ↦ hzx (hi.subset ⟨h₁.left_mem, hx₂⟩).symm
  have hlt₁ : ((σ₁ ∩ F) \ {x, z}).ncard < n := by
    refine hn ▸ ncard_lt_ncard ⟨?_, fun hsub ↦ ?_⟩ hfin
    · rintro w ⟨⟨hw, hwF⟩, hwn⟩
      refine ⟨⟨Or.inl hw, hwF⟩, ?_⟩
      rintro (rfl | rfl)
      exacts [hwn (Or.inl rfl), hy₁ hw]
    · exact (hsub ⟨⟨hzσ, hzF⟩, hz⟩).2 (Or.inr rfl)
  have hlt₂ : ((σ₂ ∩ F) \ {z, y}).ncard < n := by
    refine hn ▸ ncard_lt_ncard ⟨?_, fun hsub ↦ ?_⟩ hfin
    · rintro w ⟨⟨hw, hwF⟩, hwn⟩
      refine ⟨⟨Or.inr hw, hwF⟩, ?_⟩
      rintro (rfl | rfl)
      exacts [hx₂ hw, hwn (Or.inr rfl)]
    · exact (hsub ⟨⟨hzσ, hzF⟩, hz⟩).2 (Or.inl rfl)
  obtain ⟨𝒯₁, h𝒯₁⟩ := ih _ hlt₁ h₁ hx hzF rfl
  obtain ⟨𝒯₂, h𝒯₂⟩ := ih _ hlt₂ h₂ hzF hy rfl
  exact ⟨_, h𝒯₁.union h𝒯₂ (hi ▸ singleton_subset_iff.2 hzF)⟩

/-- **A Jordan curve is cut into arcs by a finite set of points** containing at least two points of
the curve. -/
theorem IsJordanCurve.exists_isArcSubdivision (hC : IsJordanCurve C) (hF : F.Finite)
    (h : (C ∩ F).Nontrivial) : ∃ 𝒯, IsArcSubdivision 𝒯 C F := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨σ, τ, hσ, hτ, rfl, hi⟩ := hC.exists_isArcBetween hx.1 hy.1 hxy
  obtain ⟨𝒯₁, h₁⟩ := hσ.exists_isArcSubdivision hF hx.2 hy.2
  obtain ⟨𝒯₂, h₂⟩ := hτ.exists_isArcSubdivision hF hx.2 hy.2
  exact ⟨_, h₁.union h₂ (hi ▸ Set.pair_subset hx.2 hy.2)⟩

/-! ### Subsets with finite relative boundary -/

/-- The subset `S` of `G` **has finite boundary in `G`**: only finitely many points of `S` are
limits of points of `G \ S`. Apart from these points, `S` is relatively open in `G`. -/
def HasFiniteBoundaryIn (S G : Set X) : Prop :=
  S ⊆ G ∧ (closure (G \ S) ∩ S).Finite

/-- The definition of having finite boundary, as an equivalence. -/
theorem hasFiniteBoundaryIn_iff :
    HasFiniteBoundaryIn S G ↔ S ⊆ G ∧ (closure (G \ S) ∩ S).Finite :=
  Iff.rfl

namespace HasFiniteBoundaryIn

/-- A set with finite boundary in `G` is a subset of `G`. -/
theorem subset (h : HasFiniteBoundaryIn S G) : S ⊆ G :=
  h.1

/-- Only finitely many points of `S` are limits of points of `G \ S`. -/
theorem finite (h : HasFiniteBoundaryIn S G) : (closure (G \ S) ∩ S).Finite :=
  h.2

/-- Having finite boundary is transitive. -/
theorem trans (hST : HasFiniteBoundaryIn S T) (hTG : HasFiniteBoundaryIn T G) :
    HasFiniteBoundaryIn S G := by
  refine ⟨hST.1.trans hTG.1, (hTG.2.union hST.2).subset ?_⟩
  rintro z ⟨hz, hzS⟩
  have hsub : G \ S ⊆ G \ T ∪ T \ S := fun w hw ↦
    (em (w ∈ T)).elim (fun h ↦ Or.inr ⟨h, hw.2⟩) fun h ↦ Or.inl ⟨hw.1, h⟩
  rcases closure_union.subset (closure_mono hsub hz) with h | h
  exacts [Or.inl ⟨h, hST.1 hzS⟩, Or.inr ⟨h, hzS⟩]

/-- The union of two sets with finite boundary has finite boundary. -/
theorem union (hS : HasFiniteBoundaryIn S G) (hT : HasFiniteBoundaryIn T G) :
    HasFiniteBoundaryIn (S ∪ T) G := by
  refine ⟨union_subset hS.1 hT.1, (hS.2.union hT.2).subset ?_⟩
  rintro z ⟨hz, h | h⟩
  · exact Or.inl ⟨closure_mono (sdiff_subset_sdiff_right subset_union_left) hz, h⟩
  · exact Or.inr ⟨closure_mono (sdiff_subset_sdiff_right subset_union_right) hz, h⟩

end HasFiniteBoundaryIn

/-- A piece of a subdivision at a finite set of points has finite boundary in the whole set. -/
theorem IsArcSubdivision.hasFiniteBoundaryIn [T2Space X] (h : IsArcSubdivision 𝒯 B F)
    (hF : F.Finite) (hτ : τ ∈ 𝒯) : HasFiniteBoundaryIn τ B :=
  ⟨h.subset hτ, hF.subset (h.closure_sdiff_inter_subset hτ)⟩

/-- Let `S ∪ σ` be the union of two sets `J₁` and `J₂` that meet only in `σ ⊆ J₁`, where `S` and
`J₂` are closed. If `S ∩ σ` is finite, then `J₁` has finite boundary in the union. -/
theorem hasFiniteBoundaryIn_of_union_eq {J₁ J₂ : Set X} (hJ : J₁ ∪ J₂ = S ∪ σ) (hσJ : σ ⊆ J₁)
    (hJσ : J₁ ∩ J₂ ⊆ σ) (hS : IsClosed S) (hcl : IsClosed J₂) (hfin : (S ∩ σ).Finite) :
    HasFiniteBoundaryIn J₁ (S ∪ σ) := by
  refine ⟨hJ ▸ subset_union_left, hfin.subset ?_⟩
  rintro x ⟨hx, hx₁⟩
  have hsub : (S ∪ σ) \ J₁ ⊆ S ∩ J₂ := fun y hy ↦
    ⟨hy.1.resolve_right fun h ↦ hy.2 (hσJ h), (hJ.symm.subset hy.1).resolve_left hy.2⟩
  obtain ⟨hxS, hx₂⟩ := closure_minimal hsub (hS.inter hcl) hx
  exact ⟨hxS, hJσ ⟨hx₁, hx₂⟩⟩

/-- Let the closed set `B ⊆ G` have only points of `F` as limits of `G \ B`, and let `𝒯` be a family
of arcs that cuts `B` at `F`. If another arc `τ` in `G` meets `F` at most in its endpoints and has a
point outside `F` in common with a member `τ'` of `𝒯`, then `τ ⊆ τ'`. -/
theorem IsArcSubdivision.subset_of_mem_of_mem [T2Space X] {τ' : Set X}
    (h : IsArcSubdivision 𝒯 B F) (hB : closure (G \ B) ∩ B ⊆ F) (hτ : IsArcBetween x y τ)
    (hτF : τ ∩ F ⊆ {x, y}) (hxy : {x, y} ⊆ F) (hτG : τ ⊆ G) (hτ' : τ' ∈ 𝒯) {z : X} (hz : z ∈ τ)
    (hz' : z ∈ τ') (hzF : z ∉ F) : τ ⊆ τ' := by
  have hclosed : ∀ ρ ∈ 𝒯, IsClosed ρ := fun ρ hρ ↦ by
    obtain ⟨_, _, hρ, -⟩ := h.exists_isArcBetween ρ hρ
    exact hρ.isClosed
  suffices hsub : τ \ {x, y} ⊆ τ' from hτ.closure_sdiff ▸ closure_minimal hsub (hclosed τ' hτ')
  -- The rest of the set `G` lies in a closed set that meets `τ'` only in `F`.
  intro w hw
  by_contra hwτ'
  have hcover : τ \ {x, y} ⊆ τ' ∪ (closure (G \ B) ∪ ⋃₀ (𝒯 \ {τ'})) := by
    intro v hv
    by_cases hvB : v ∈ B
    · obtain ⟨ρ, hρ, hvρ⟩ := h.sUnion_eq.symm ▸ hvB
      by_cases hρτ' : ρ = τ'
      · exact Or.inl (hρτ' ▸ hvρ)
      · exact Or.inr (Or.inr ⟨ρ, ⟨hρ, hρτ'⟩, hvρ⟩)
    · exact Or.inr (Or.inl (subset_closure ⟨hτG hv.1, hvB⟩))
  obtain ⟨v, hv, hvτ', hv'⟩ := isPreconnected_closed_iff.1 hτ.isConnected_sdiff.isPreconnected
    _ _ (hclosed τ' hτ')
    (isClosed_closure.union (h.finite.sdiff.isClosed_sUnion fun ρ hρ ↦ hclosed ρ hρ.1)) hcover
    ⟨z, ⟨hz, fun h ↦ hzF (hxy h)⟩, hz'⟩ ⟨w, hw, (hcover hw).resolve_left hwτ'⟩
  refine hv.2 (hτF ⟨hv.1, ?_⟩)
  rcases hv' with hv' | ⟨ρ, hρ, hvρ⟩
  · exact hB ⟨hv', h.subset hτ' hvτ'⟩
  · exact h.pairwise_inter_subset hρ.1 hτ' hρ.2 ⟨hvρ, hvτ'⟩

/-- In a finite family of closed sets with finite pairwise intersections, every member has finite
boundary in the union of the family. -/
theorem hasFiniteBoundaryIn_sUnion {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite)
    (hcl : ∀ A ∈ 𝒜, IsClosed A) (hpw : 𝒜.Pairwise fun A B ↦ (A ∩ B).Finite) (hS : S ∈ 𝒜) :
    HasFiniteBoundaryIn S (⋃₀ 𝒜) := by
  refine ⟨subset_sUnion_of_mem hS, ((h𝒜.sdiff (t := {S})).biUnion
    (t := fun A ↦ A ∩ S) fun A hA ↦ hpw hA.1 hS hA.2).subset ?_⟩
  have hclosed : IsClosed (⋃ A ∈ 𝒜 \ {S}, A) := h𝒜.sdiff.isClosed_biUnion fun A hA ↦ hcl A hA.1
  have hsub : ⋃₀ 𝒜 \ S ⊆ ⋃ A ∈ 𝒜 \ {S}, A := by
    rintro z ⟨⟨A, hA, hzA⟩, hzS⟩
    exact mem_iUnion₂.2 ⟨A, ⟨hA, fun h ↦ hzS (h ▸ hzA)⟩, hzA⟩
  rintro z ⟨hz, hzS⟩
  obtain ⟨A, hA, hzA⟩ := mem_iUnion₂.1 (closure_minimal hsub hclosed hz)
  exact mem_iUnion₂.2 ⟨A, hA, hzA, hzS⟩

end TauCeti
