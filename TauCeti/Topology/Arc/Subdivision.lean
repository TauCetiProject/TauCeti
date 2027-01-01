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

A set `F` that contains the endpoints of an arc `σ` and meets `σ` in finitely many points cuts `σ`
into finitely many arcs, each of which meets `F` exactly in its own two endpoints, and any two of
which meet only in `F`. The same holds for a Jordan curve that meets `F` in finitely many points,
but at least two. The predicate `TauCeti.IsArcSubdivision 𝒯 B F` says that the family `𝒯` of arcs
cuts the set `B` in this way.

The pieces are used as edges of finite graphs `G` in a surface. What matters there is that a piece
`S`, or a union of pieces, is relatively open in `G` apart from finitely many points; this is the
predicate `TauCeti.IsRelOpenExceptFinite S G`. It is reflexive and transitive, and passes to unions
of two sets.

## Main definitions

* `TauCeti.IsArcSubdivision`: a finite family of arcs cutting a set at a set of points.
* `TauCeti.IsRelOpenExceptFinite`: `S ⊆ G`, and only finitely many points of `S` are limits of
  `G \ S`.

## Main results

* `TauCeti.IsArcBetween.exists_isArcSubdivision` and
  `TauCeti.IsJordanCurve.exists_isArcSubdivision`: cutting an arc or a Jordan curve at finitely many
  points.
* `TauCeti.IsArcSubdivision.isRelOpenExceptFinite`: a piece is relatively open in the
  whole set apart from finitely many points.
* `TauCeti.isRelOpenExceptFinite_sUnion`: a member of a finite family of closed sets with
  finite pairwise intersections is relatively open in the union apart from finitely many points.
* `TauCeti.IsArcBetween.subset_of_mem_of_notMem`: an arc in `G` that has a point other than its
  endpoints in common with a closed set `Γ` lies in `Γ`, if apart from its endpoints it avoids the
  limits of `G \ Γ` in `Γ`.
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

/-- A piece of a subdivision in a Hausdorff space is closed. -/
theorem isClosed [T2Space X] (h : IsArcSubdivision 𝒯 B F) (hτ : τ ∈ 𝒯) : IsClosed τ := by
  obtain ⟨_, _, hτ, -⟩ := h.exists_isArcBetween τ hτ
  exact hτ.isClosed

end IsArcSubdivision

/-- **An arc is cut into arcs by finitely many of its points**: by any set `F` that contains its
endpoints and meets it in finitely many points. -/
theorem IsArcBetween.exists_isArcSubdivision (h : IsArcBetween x y σ) (hF : (σ ∩ F).Finite)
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
  have hfin : (((σ₁ ∪ σ₂) ∩ F) \ {x, y}).Finite := hF.sdiff
  have hz' : z ∈ ((σ₁ ∪ σ₂) ∩ F) \ {x, y} := ⟨⟨hzσ, hzF⟩, hz⟩
  have hy₁ : y ∉ σ₁ := fun hy₁ ↦ hzy (hi.subset ⟨hy₁, h₂.right_mem⟩).symm
  have hx₂ : x ∉ σ₂ := fun hx₂ ↦ hzx (hi.subset ⟨h₁.left_mem, hx₂⟩).symm
  -- A piece that misses one of the endpoints has fewer points of `F` in its interior.
  have hlt : ∀ ρ ⊆ σ₁ ∪ σ₂, ∀ p q, ({x, y} : Set X) = {p, q} → q ∉ ρ →
      ((ρ ∩ F) \ {p, z}).ncard < n := by
    intro ρ hρ p q hpq hq
    rw [hpq] at hn hfin hz'
    refine hn ▸ ncard_lt_ncard ⟨?_, fun hsub ↦ (hsub hz').2 (Or.inr rfl)⟩ hfin
    rintro w ⟨⟨hw, hwF⟩, hwn⟩
    refine ⟨⟨hρ hw, hwF⟩, ?_⟩
    rintro (rfl | rfl)
    exacts [hwn (Or.inl rfl), hq hw]
  have hlt₁ := hlt σ₁ subset_union_left x y rfl hy₁
  have hlt₂ := pair_comm y z ▸ hlt σ₂ subset_union_right y x (pair_comm x y) hx₂
  rw [union_inter_distrib_right, finite_union] at hF
  obtain ⟨𝒯₁, h𝒯₁⟩ := ih _ hlt₁ h₁ hF.1 hx hzF rfl
  obtain ⟨𝒯₂, h𝒯₂⟩ := ih _ hlt₂ h₂ hF.2 hzF hy rfl
  exact ⟨_, h𝒯₁.union h𝒯₂ (hi ▸ singleton_subset_iff.2 hzF)⟩

/-- **A Jordan curve is cut into arcs by finitely many of its points**: by any set `F` that meets it
in finitely many points, but at least two. -/
theorem IsJordanCurve.exists_isArcSubdivision (hC : IsJordanCurve C) (hF : (C ∩ F).Finite)
    (h : (C ∩ F).Nontrivial) : ∃ 𝒯, IsArcSubdivision 𝒯 C F := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  obtain ⟨σ, τ, hσ, hτ, rfl, hi⟩ := hC.exists_isArcBetween hx.1 hy.1 hxy
  rw [union_inter_distrib_right, finite_union] at hF
  obtain ⟨𝒯₁, h₁⟩ := hσ.exists_isArcSubdivision hF.1 hx.2 hy.2
  obtain ⟨𝒯₂, h₂⟩ := hτ.exists_isArcSubdivision hF.2 hx.2 hy.2
  exact ⟨_, h₁.union h₂ (hi ▸ Set.pair_subset hx.2 hy.2)⟩

/-! ### Subsets that are relatively open apart from finitely many points -/

/-- The subset `S` of `G` is **relatively open in `G` apart from finitely many points**: only
finitely many points of `S` are limits of points of `G \ S`. -/
def IsRelOpenExceptFinite (S G : Set X) : Prop :=
  S ⊆ G ∧ (closure (G \ S) ∩ S).Finite

/-- The definition of being relatively open apart from finitely many points, as an equivalence. -/
theorem isRelOpenExceptFinite_iff :
    IsRelOpenExceptFinite S G ↔ S ⊆ G ∧ (closure (G \ S) ∩ S).Finite :=
  Iff.rfl

/-- The empty set is relatively open in every set. -/
@[simp]
theorem isRelOpenExceptFinite_empty (G : Set X) : IsRelOpenExceptFinite ∅ G :=
  ⟨empty_subset G, by simp⟩

namespace IsRelOpenExceptFinite

/-- A set that is relatively open in `G` apart from finitely many points is a subset of `G`. -/
theorem subset (h : IsRelOpenExceptFinite S G) : S ⊆ G :=
  h.1

/-- Only finitely many points of `S` are limits of points of `G \ S`. -/
theorem finite (h : IsRelOpenExceptFinite S G) : (closure (G \ S) ∩ S).Finite :=
  h.2

/-- Every set is relatively open in itself. -/
@[refl]
theorem refl (G : Set X) : IsRelOpenExceptFinite G G :=
  ⟨subset_rfl, by simp⟩

/-- Being relatively open apart from finitely many points is transitive. -/
@[trans]
theorem trans (hST : IsRelOpenExceptFinite S T) (hTG : IsRelOpenExceptFinite T G) :
    IsRelOpenExceptFinite S G := by
  refine ⟨hST.1.trans hTG.1, (hTG.2.union hST.2).subset ?_⟩
  rintro z ⟨hz, hzS⟩
  have hsub : G \ S ⊆ G \ T ∪ T \ S := fun w hw ↦
    (em (w ∈ T)).elim (fun h ↦ Or.inr ⟨h, hw.2⟩) fun h ↦ Or.inl ⟨hw.1, h⟩
  rcases closure_union.subset (closure_mono hsub hz) with h | h
  exacts [Or.inl ⟨h, hST.1 hzS⟩, Or.inr ⟨h, hzS⟩]

/-- The union of two sets that are relatively open in `G` apart from finitely many points has the
same property. -/
theorem union (hS : IsRelOpenExceptFinite S G) (hT : IsRelOpenExceptFinite T G) :
    IsRelOpenExceptFinite (S ∪ T) G := by
  refine ⟨union_subset hS.1 hT.1, (hS.2.union hT.2).subset ?_⟩
  rintro z ⟨hz, h | h⟩
  · exact Or.inl ⟨closure_mono (sdiff_subset_sdiff_right subset_union_left) hz, h⟩
  · exact Or.inr ⟨closure_mono (sdiff_subset_sdiff_right subset_union_right) hz, h⟩

/-- The union of a finite family of sets that are relatively open in `G` apart from finitely many
points has the same property. -/
theorem sUnion {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite) (h : ∀ A ∈ 𝒜, IsRelOpenExceptFinite A G) :
    IsRelOpenExceptFinite (⋃₀ 𝒜) G := by
  induction 𝒜, h𝒜 using Set.Finite.induction_on with
  | empty => simp
  | @insert A 𝒜 _ _ ih =>
    rw [sUnion_insert]
    exact (h A (mem_insert A 𝒜)).union (ih fun B hB ↦ h B (mem_insert_of_mem A hB))

end IsRelOpenExceptFinite

/-- In a finite family of closed sets with finite pairwise intersections, every member is relatively
open in the union of the family apart from finitely many points. -/
theorem isRelOpenExceptFinite_sUnion {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite)
    (hcl : ∀ A ∈ 𝒜, IsClosed A) (hpw : 𝒜.Pairwise fun A B ↦ (A ∩ B).Finite) (hS : S ∈ 𝒜) :
    IsRelOpenExceptFinite S (⋃₀ 𝒜) := by
  refine ⟨subset_sUnion_of_mem hS, ((h𝒜.sdiff (t := {S})).biUnion
    (t := fun A ↦ A ∩ S) fun A hA ↦ hpw hA.1 hS hA.2).subset ?_⟩
  have hclosed : IsClosed (⋃ A ∈ 𝒜 \ {S}, A) := h𝒜.sdiff.isClosed_biUnion fun A hA ↦ hcl A hA.1
  have hsub : ⋃₀ 𝒜 \ S ⊆ ⋃ A ∈ 𝒜 \ {S}, A := by
    rintro z ⟨⟨A, hA, hzA⟩, hzS⟩
    exact mem_iUnion₂.2 ⟨A, ⟨hA, fun h ↦ hzS (h ▸ hzA)⟩, hzA⟩
  rintro z ⟨hz, hzS⟩
  obtain ⟨A, hA, hzA⟩ := mem_iUnion₂.1 (closure_minimal hsub hclosed hz)
  exact mem_iUnion₂.2 ⟨A, hA, hzA, hzS⟩

/-- If `B` is cut at a set `F` that meets `B` in finitely many points, then every piece is
relatively open in `B` apart from finitely many points. -/
theorem IsArcSubdivision.isRelOpenExceptFinite [T2Space X] (h : IsArcSubdivision 𝒯 B F)
    (hF : (B ∩ F).Finite) (hτ : τ ∈ 𝒯) : IsRelOpenExceptFinite τ B :=
  h.sUnion_eq ▸ isRelOpenExceptFinite_sUnion h.finite (fun _ ↦ h.isClosed)
    (fun _ hρ _ hρ' hne ↦ hF.subset fun _ hz ↦
      ⟨h.subset hρ hz.1, h.pairwise_inter_subset hρ hρ' hne hz⟩) hτ

/-- Let `S ∪ σ` be the union of two sets `J₁` and `J₂` that meet only in `σ ⊆ J₁`, where `S` and
`J₂` are closed. If `S ∩ σ` is finite, then `J₁` is relatively open in the union apart from finitely
many points. -/
theorem isRelOpenExceptFinite_of_union_eq {J₁ J₂ : Set X} (hJ : J₁ ∪ J₂ = S ∪ σ) (hσJ : σ ⊆ J₁)
    (hJσ : J₁ ∩ J₂ ⊆ σ) (hS : IsClosed S) (hcl : IsClosed J₂) (hfin : (S ∩ σ).Finite) :
    IsRelOpenExceptFinite J₁ (S ∪ σ) := by
  refine ⟨hJ ▸ subset_union_left, hfin.subset ?_⟩
  rintro x ⟨hx, hx₁⟩
  have hsub : (S ∪ σ) \ J₁ ⊆ S ∩ J₂ := fun y hy ↦
    ⟨hy.1.resolve_right fun h ↦ hy.2 (hσJ h), (hJ.symm.subset hy.1).resolve_left hy.2⟩
  obtain ⟨hxS, hx₂⟩ := closure_minimal hsub (hS.inter hcl) hx
  exact ⟨hxS, hJσ ⟨hx₁, hx₂⟩⟩

/-- Let `Γ` be a closed set such that all limits of points of `G \ Γ` in `Γ` belong to `F`. If an
arc `τ` in `G` meets `F` exactly in its two endpoints and has a point outside `F` in common with
`Γ`, then `τ ⊆ Γ`. -/
theorem IsArcBetween.subset_of_mem_of_notMem [T2Space X] {Γ : Set X} (hτ : IsArcBetween x y τ)
    (hτF : τ ∩ F ⊆ {x, y}) (hxy : {x, y} ⊆ F) (hτG : τ ⊆ G) (hΓ : IsClosed Γ)
    (hΓF : closure (G \ Γ) ∩ Γ ⊆ F) {z : X} (hz : z ∈ τ) (hzΓ : z ∈ Γ) (hzF : z ∉ F) : τ ⊆ Γ := by
  suffices hsub : τ \ {x, y} ⊆ Γ from hτ.closure_sdiff ▸ closure_minimal hsub hΓ
  -- Otherwise the connected set `τ \ {x, y}` contains a limit of points of `G \ Γ` in `Γ`.
  intro w hw
  by_contra hwΓ
  obtain ⟨v, hv, hvΓ, hvG⟩ := isPreconnected_closed_iff.1 hτ.isConnected_sdiff.isPreconnected Γ
    (closure (G \ Γ)) hΓ isClosed_closure
    (fun v hv ↦ or_iff_not_imp_left.2 fun h ↦ subset_closure ⟨hτG hv.1, h⟩)
    ⟨z, ⟨hz, fun h ↦ hzF (hxy h)⟩, hzΓ⟩ ⟨w, hw, subset_closure ⟨hτG hw.1, hwΓ⟩⟩
  exact hv.2 (hτF ⟨hv.1, hΓF ⟨hvG, hvΓ⟩⟩)

/-- Let the closed set `B ⊆ G` have only points of `F` as limits of `G \ B`, and let `𝒯` be a family
of arcs that cuts `B` at `F`. If another arc `τ` in `G` meets `F` exactly in its two endpoints and
has a point outside `F` in common with a member `τ'` of `𝒯`, then `τ ⊆ τ'`. -/
theorem IsArcSubdivision.subset_of_mem_of_mem [T2Space X] {τ' : Set X}
    (h : IsArcSubdivision 𝒯 B F) (hB : closure (G \ B) ∩ B ⊆ F) (hτ : IsArcBetween x y τ)
    (hτF : τ ∩ F ⊆ {x, y}) (hxy : {x, y} ⊆ F) (hτG : τ ⊆ G) (hτ' : τ' ∈ 𝒯) {z : X} (hz : z ∈ τ)
    (hz' : z ∈ τ') (hzF : z ∉ F) : τ ⊆ τ' := by
  refine hτ.subset_of_mem_of_notMem hτF hxy hτG (h.isClosed hτ') ?_ hz hz' hzF
  -- The rest of the set `G` lies in a closed set that meets `τ'` only in `F`.
  have hsub : G \ τ' ⊆ closure (G \ B) ∪ ⋃₀ (𝒯 \ {τ'}) := by
    rintro v ⟨hvG, hvτ'⟩
    by_cases hvB : v ∈ B
    · obtain ⟨ρ, hρ, hvρ⟩ := h.sUnion_eq.symm ▸ hvB
      exact Or.inr ⟨ρ, ⟨hρ, fun hρτ' ↦ hvτ' (hρτ' ▸ hvρ)⟩, hvρ⟩
    · exact Or.inl (subset_closure ⟨hvG, hvB⟩)
  rintro v ⟨hv, hvτ'⟩
  rcases closure_minimal hsub (isClosed_closure.union
    (h.finite.sdiff.isClosed_sUnion fun ρ hρ ↦ h.isClosed hρ.1)) hv with hv | ⟨ρ, hρ, hvρ⟩
  · exact hB ⟨hv, h.subset hτ' hvτ'⟩
  · exact h.pairwise_inter_subset hρ.1 hτ' hρ.2 ⟨hvρ, hvτ'⟩

end TauCeti
