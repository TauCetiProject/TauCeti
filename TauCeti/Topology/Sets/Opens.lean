/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.Compactness.Compact

/-!
# Carrying a basis from families of sets to families of opens

A basis of a topological space is presented in two ways in Mathlib, and neither is canonical:
`TopologicalSpace.IsTopologicalBasis` takes a `Set (Set X)`, while `TopologicalSpace.Opens.IsBasis`
takes a `Set (Opens X)`. This file bridges the first form to the second, for consumers stated in
terms of `Opens` — the sheaf-theoretic ones, since `Opens X` is the category a presheaf on `X` is
indexed by.

## Main results

* `TopologicalSpace.Opens.infLELeftContinuousMap` and
  `TopologicalSpace.Opens.infLERightContinuousMap`: the bundled continuous inclusions of an
  open intersection into its two open sets.
* `TopologicalSpace.IsTopologicalBasis.isBasis_opens` : a basis presented as a family of sets
  yields one presented as a family of `Opens`.
* `TopologicalSpace.Opens.isClosed_setOf_not_exists` : the points with no open neighbourhood
  satisfying a given predicate form a closed set.
* `TopologicalSpace.Opens.exists_le_preimage_coe_eq` : every open subset of an open set `Ω`,
  viewed as a subspace, is the trace of an open set contained in `Ω`.
* `TopologicalSpace.Opens.exists_between_and_isCompact_closure` : in a locally compact regular
  space, a compact subset of an open set `U` lies in an open set with compact closure inside `U`;
  `TopologicalSpace.Opens.exists_mem_and_isCompact_closure` is the case of a point.
* `TopologicalSpace.Opens.le_iSup_iff_subset_iUnion` : an open set lies below the supremum of a
  family of open sets exactly when their underlying sets cover it.
* `TopologicalSpace.Opens.isBasis_setOf_exists_mem_subset` : the open sets contained in a member
  of an open cover form a basis.
* `TopologicalSpace.Opens.isEmpty_of_iSup_eq_top` : an empty family of open sets covers only the
  empty space.
* `TopologicalSpace.Opens.eq_bot_of_not_nonempty` : an open set with no points is the empty open
  set.
* `TopologicalSpace.Opens.isEmpty_bot` : the empty open set has no points.
* `TauCeti.TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top` : every member of a
  pairwise-disjoint open cover is clopen.
* `TopologicalSpace.Opens.isCompl_comap_iff` : the preimages of two open sets under a continuous
  map are complementary exactly when the range lies in their union and misses their intersection.
* `TopologicalSpace.Opens.coe_comap_prodSwap` : pulling back an open set `s ×ˢ t` along the swap
  of factors gives `t ×ˢ s`.
* `TopologicalSpace.Opens.instLocallyCompactSpace` : an open subset of a locally compact space is
  locally compact.
* `TopologicalSpace.Opens.sigmaCompactSpace_top` : the open subset `⊤` of a σ-compact space is
  σ-compact.
* `TopologicalSpace.Opens.IsBasis.exists_finset_sup_le_of_isCompact` : a compact subset of an
  open set has a neighbourhood inside it which is a finite union of basis members.
* `IsCompact.preimage_val_of_pairwise_disjoint` : a compact set covered by open sets meeting it in
  pairwise disjoint sets has compact preimage in each of them.
* `TopologicalSpace.Opens.IsBasis.insert_bot` : adjoining `⊥` to a basis gives a basis.
* `TopologicalSpace.Opens.coe_piObj` : a finite categorical product of open sets is their
  intersection.
-/

public section

namespace TopologicalSpace.IsTopologicalBasis

variable {X : Type*} [TopologicalSpace X]

/-- **A basis of sets is a basis of opens.** A basis presented as a `Set (Set X)`, the form
`TopologicalSpace.IsTopologicalBasis` takes, yields one presented as a `Set (Opens X)`, the form
`Opens.IsBasis` takes: keep the opens whose underlying set is a member. Nothing is lost, since
every member of a topological basis is open. -/
theorem isBasis_opens {S : Set (Set X)} (hS : IsTopologicalBasis S) :
    Opens.IsBasis {U : Opens X | (U : Set X) ∈ S} := by
  rwa [Opens.IsBasis, ← Set.preimage_ofPred_eq, Set.ofPred_mem_eq,
    Set.image_preimage_eq_of_subset fun s hs ↦ ⟨⟨s, hS.isOpen hs⟩, rfl⟩]

end TopologicalSpace.IsTopologicalBasis

namespace TopologicalSpace.Opens

variable {X : Type*} [TopologicalSpace X]

/-- The inclusion of an open intersection into its first open set. -/
abbrev infLELeftContinuousMap (U V : Opens X) : C(↥(U ⊓ V), U) :=
  ContinuousMap.inclusion Set.inter_subset_left

/-- The inclusion of an open intersection into its second open set. -/
abbrev infLERightContinuousMap (U V : Opens X) : C(↥(U ⊓ V), V) :=
  ContinuousMap.inclusion Set.inter_subset_right

/-- The interior of the underlying set of an open set is that open set. -/
@[simp]
theorem interior_coe (U : Opens X) : Opens.interior (U : Set X) = U :=
  Opens.ext U.isOpen.interior_eq

/-- A set of the form `{x | ¬ ∃ U : Opens X, x ∈ U ∧ P U}` is closed: its complement is the union
of the open sets `U` with `P U`. -/
theorem isClosed_setOf_not_exists (P : Opens X → Prop) :
    IsClosed {x : X | ¬ ∃ U : Opens X, x ∈ U ∧ P U} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hxU, hU⟩ := not_not.mp hx
  exact ⟨U, fun y hy ↦ not_not.mpr ⟨U, hy, hU⟩, U.isOpen, hxU⟩

/-- Every open subset `W` of the subspace `Ω` is the trace on `Ω` of an open set `U ≤ Ω`, namely
its image in `X`. -/
theorem exists_le_preimage_coe_eq (Ω : Opens X) {W : Set Ω} (hW : IsOpen W) :
    ∃ U : Opens X, U ≤ Ω ∧ ((↑) : Ω → X) ⁻¹' (U : Set X) = W :=
  ⟨⟨(↑) '' W, Ω.isOpen.isOpenMap_subtypeVal W hW⟩, Subtype.coe_image_subset _ _,
    Set.preimage_image_eq W Subtype.val_injective⟩

/-- In a locally compact regular space, every compact subset `K` of an open set `U` lies in an
open set whose closure is compact and contained in `U`. This is
`exists_open_between_and_isCompact_closure` with the open sets bundled as `Opens`. -/
theorem exists_between_and_isCompact_closure [LocallyCompactSpace X] [RegularSpace X]
    {K : Set X} (hK : IsCompact K) {U : Opens X} (hKU : K ⊆ U) :
    ∃ V : Opens X, K ⊆ V ∧ closure (V : Set X) ⊆ U ∧ IsCompact (closure (V : Set X)) := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK U.isOpen hKU
  exact ⟨⟨V, hVo⟩, hKV, hVU, hVc⟩

/-- In a locally compact regular space, every point `x` of an open set `U` lies in an open set
whose closure is compact and contained in `U`. This is the case `K = {x}` of
`TopologicalSpace.Opens.exists_between_and_isCompact_closure`. -/
theorem exists_mem_and_isCompact_closure [LocallyCompactSpace X] [RegularSpace X] {x : X}
    {U : Opens X} (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ closure (V : Set X) ⊆ U ∧ IsCompact (closure (V : Set X)) := by
  obtain ⟨V, hxV, hVU, hVc⟩ :=
    exists_between_and_isCompact_closure isCompact_singleton (Set.singleton_subset_iff.2 hx)
  exact ⟨V, hxV rfl, hVU, hVc⟩

/-- An open set lies below the supremum of a family of open sets exactly when their underlying
sets cover it. -/
theorem le_iSup_iff_subset_iUnion {ι : Sort*} {U : Opens X} {V : ι → Opens X} :
    U ≤ ⨆ i, V i ↔ (U : Set X) ⊆ ⋃ i, (V i : Set X) := by
  rw [← SetLike.coe_subset_coe, coe_iSup]

/-- The open sets contained in a member of an open cover `𝒰` form a basis of the topology. -/
theorem isBasis_setOf_exists_mem_subset {𝒰 : Set (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : ⋃₀ 𝒰 = Set.univ) : Opens.IsBasis {V : Opens X | ∃ U ∈ 𝒰, (V : Set X) ⊆ U} := by
  refine Opens.isBasis_iff_nbhd.2 fun {O x} hx ↦ ?_
  obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.1 (h𝒰c.symm ▸ Set.mem_univ x)
  exact ⟨O ⊓ ⟨U, h𝒰o U hU⟩, ⟨U, hU, Set.inter_subset_right⟩, ⟨hx, hxU⟩, inf_le_left⟩

/-- An empty family of open sets covers only the empty space. -/
theorem isEmpty_of_iSup_eq_top {ι : Sort*} [IsEmpty ι] {U : ι → Opens X}
    (hcover : ⨆ i, U i = ⊤) : IsEmpty X :=
  ⟨fun x ↦ isEmptyElim (Opens.mem_iSup.1 (hcover ▸ Opens.mem_top x)).choose⟩

/-- An open set with no points is the empty open set. -/
theorem eq_bot_of_not_nonempty {U : Opens X} (h : ¬ Nonempty U) : U = ⊥ :=
  (not_nonempty_iff_eq_bot U).mp fun hne ↦ h (Set.nonempty_coe_sort.mpr hne)

/-- The empty open set has no points. -/
instance isEmpty_bot : IsEmpty (⊥ : Opens X) :=
  ⟨fun x ↦ x.property⟩

/-- Every member of a pairwise-disjoint open cover is clopen, without a finiteness assumption
on the indexing type. -/
theorem _root_.TauCeti.TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top
    {ι : Type*} (U : ι → Opens X)
    (hcover : ⨆ i, U i = ⊤) (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) (j : ι) :
    IsClopen (U j : Set X) := by
  classical
  let V : Opens X := ⨆ i : {i : ι // i ≠ j}, U i.val
  apply isClopen_of_disjoint_cover_open (b := (V : Set X)) ?_ (U j).isOpen V.isOpen ?_
  · intro x _
    have hxcover : x ∈ ⨆ i, U i := hcover.symm ▸ trivial
    obtain ⟨i, hi⟩ := mem_iSup.mp hxcover
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (mem_iSup.mpr ⟨⟨i, hij⟩, hi⟩)
  · apply Set.disjoint_left.mpr
    intro x hxj hxV
    obtain ⟨i, hi⟩ := mem_iSup.mp hxV
    exact (hdisj i.property).le_bot ⟨hi, hxj⟩

/-- The preimages of two open sets under a continuous map are complementary exactly when the
range of the map lies in their union and misses their intersection. -/
theorem isCompl_comap_iff {Y : Type*} [TopologicalSpace Y] {f : C(X, Y)} (U V : Opens Y) :
    IsCompl (comap f U) (comap f V) ↔
      Set.range f ⊆ (U : Set Y) ∪ V ∧ Disjoint (Set.range f) ((U : Set Y) ∩ V) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← coe_eq_empty, ← coe_eq_univ]
  simp only [coe_inf, coe_sup, coe_comap, ← Set.preimage_inter, ← Set.preimage_union,
    Set.preimage_eq_empty_iff, Set.preimage_eq_univ_iff]
  exact and_comm.trans (and_congr_right' disjoint_comm)

/-- Pulling back an open set `V = s ×ˢ t` of `X × Y` along the swap `Y × X → X × Y` gives
`t ×ˢ s`. -/
theorem coe_comap_prodSwap {Y : Type*} [TopologicalSpace Y] {V : Opens (X × Y)} {s : Set X}
    {t : Set Y} (hV : (V : Set (X × Y)) = s ×ˢ t) :
    (comap ContinuousMap.prodSwap V : Set (Y × X)) = t ×ˢ s := by
  ext ⟨y, x⟩
  simp [hV, and_comm]

/-- An open subset of a locally compact space is locally compact. -/
instance instLocallyCompactSpace [LocallyCompactSpace X] (U : Opens X) : LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace

/-- The open subset `⊤` of a σ-compact space is σ-compact, being a closed subspace. -/
instance sigmaCompactSpace_top [SigmaCompactSpace X] : SigmaCompactSpace (⊤ : Opens X) :=
  IsClosed.sigmaCompactSpace (by simp)

open CategoryTheory Limits in
/-- A finite product of open sets, in the category of open sets, is their intersection. -/
@[simp, norm_cast]
theorem coe_piObj {J : Type*} [Finite J] (U : J → Opens X) :
    ((∏ᶜ U : Opens X) : Set X) = ⋂ j, (U j : Set X) := by
  let W : Opens X := ⟨⋂ j, (U j : Set X), isOpen_iInter_of_finite fun j ↦ (U j).isOpen⟩
  exact (Set.subset_iInter fun j ↦ leOfHom (Pi.π U j)).antisymm
    (leOfHom (Pi.lift fun j ↦ homOfLE (Set.iInter_subset _ j) : W ⟶ ∏ᶜ U))

end TopologicalSpace.Opens

namespace TopologicalSpace.Opens.IsBasis

variable {X : Type*} [TopologicalSpace X] {B : Set (Opens X)}

/-- The opens contained in a member of an open cover form a basis. -/
theorem of_iSup_eq_top {ι : Type*} (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) :
    Opens.IsBasis {W : Opens X | ∃ j, W ≤ U j} := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W x} hx ↦ ?_
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (by rw [hU]; trivial : x ∈ ⨆ i, U i)
  exact ⟨W ⊓ U j, ⟨j, inf_le_right⟩, ⟨hx, hj⟩, inf_le_left⟩

/-- A compact subset of an open set has a neighbourhood which is a finite union of basis
members and is contained in that open set. -/
theorem exists_finset_sup_le_of_isCompact (hB : Opens.IsBasis B) {K : Set X}
    (hK : IsCompact K) {U : Opens X} (hKU : K ⊆ U) :
    ∃ s : Finset (Opens X), (∀ V ∈ s, V ∈ B) ∧ K ⊆ (s.sup id : Opens X) ∧ s.sup id ≤ U := by
  classical
  let C := {V : Opens X // V ∈ B ∧ V ≤ U}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun V : C ↦ (V.val : Set X))
    (fun V ↦ V.val.isOpen) (fun x hx ↦ by
      obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp hB (hKU hx)
      exact Set.mem_iUnion.mpr ⟨⟨V, hV, hVU⟩, hxV⟩)
  refine ⟨s.image Subtype.val, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV
    exact W.property.1
  · intro x hx
    obtain ⟨V, hVs, hxV⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hle : V.val ≤ (s.image Subtype.val).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨V, hVs, rfl⟩)
    exact hle hxV
  · exact Finset.sup_le fun V hV ↦ by
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV
      exact W.property.2

/-- Adjoining `⊥` to a basis of opens gives a basis. -/
theorem insert_bot (hB : Opens.IsBasis B) : Opens.IsBasis (insert ⊥ B) := by
  rw [Opens.IsBasis, Set.image_insert_eq, Opens.coe_bot]
  exact hB.insert_empty

end TopologicalSpace.Opens.IsBasis

open Set in
/-- A compact set `A` covered by open sets `U i` which meet `A` in pairwise disjoint sets meets each
of them in a compact set, so its preimage in each of them is compact. -/
theorem IsCompact.preimage_val_of_pairwise_disjoint {X ι : Type*} [TopologicalSpace X]
    {U : ι → TopologicalSpace.Opens X} {A : Set X} (hA : IsCompact A)
    (hU : Pairwise fun i k ↦ Disjoint (A ∩ U i) (A ∩ U k)) (hAU : A ⊆ ⋃ i, (U i : Set X))
    (i : ι) : IsCompact ((Subtype.val : U i → X) ⁻¹' A) := by
  rw [← preimage_inter_range, Subtype.range_val]
  exact (U i).isOpenEmbedding'.isInducing.isCompact_preimage'
    (hA.inter_of_subset_iUnion (fun k ↦ (U k).isOpen) hU hAU i) (by simp)

end
