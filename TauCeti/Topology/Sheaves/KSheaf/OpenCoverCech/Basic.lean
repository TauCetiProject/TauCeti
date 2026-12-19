/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
public import TauCeti.Topology.Separation.Regular
public import TauCeti.Topology.Sets.Compacts
public import TauCeti.Topology.Sheaves.Cech.Cofinal
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Basic
public import TauCeti.Topology.Sheaves.KSheaf.OfPresheaf

/-!
# Compact-cover Čech cohomology of the K-presheaf of germs

Let `X` be a compact Hausdorff space and `P` a presheaf on `X` with values in an abelian category
`A` with exact filtered colimits, such as modules over a ring. The K-presheaf `P.toKPresheaf`
takes a compact set `K` to the germs along `K` of sections of `P`. This file proves that the
compact-cover Čech cohomology of `P.toKPresheaf` (`TauCeti.Topology.compactCoverCechCohomology`,
a colimit over finite compact covers) is canonically isomorphic to the Čech cohomology of `P`
(`TauCeti.Topology.cechCohomology`, a colimit over open covers)
(`TopCat.Presheaf.compactCoverCechCohomologyIso`). This is Pardon's Lemma A.4.11, which Pardon
states for sheaves; no sheaf condition on `P` is needed. In each degree, it identifies the
compact-cover Čech cohomology of the K-presheaf of germs `P.toKPresheaf` with the open-cover Čech
cohomology of the presheaf `P`.

The proof compares Čech complexes cover by cover.

* For a finite family `K` of compact sets, its open neighbourhoods `U` (families of opens with
  `K i ⊆ U i`, `TauCeti.Topology.OpenNhdsFamily K`) form a directed preorder. Taking germs gives
  maps of Čech complexes `Č(U, P) ⟶ Č(K, P.toKPresheaf)` (`TopCat.Presheaf.cechKGerm`),
  compatible with refinements.
* These maps exhibit `Č(K, P.toKPresheaf)` as the colimit of the `Č(U, P)`
  (`TopCat.Presheaf.isColimitCechNhdsCocone`). In each degree this is a finite product, which
  commutes with filtered colimits in `A`, of the colimits defining the values of
  `P.toKPresheaf`: by compactness in a Hausdorff space, every neighbourhood of
  `K (a 0) ∩ ⋯ ∩ K (a n)` contains some `U (a 0) ∩ ⋯ ∩ U (a n)`
  (`TauCeti.Topology.OpenNhdsFamily.exists_piObj_le`, from the normal-space lemma
  `TauCeti.Topology.exists_isOpen_subset_iInter_subset`). Since filtered colimits are exact, the
  same holds for Čech cohomology (`TopCat.Presheaf.isColimitHomologyCechNhdsCocone`).
* Every open neighbourhood of a compact cover is an open cover, so the maps from the Čech
  cohomologies of the `U` to the Čech cohomology of `P` induce a map from the compact-cover Čech
  cohomology. In the other direction, every finite open cover shrinks to a compact cover
  (`TauCeti.Topology.FiniteOpenCover.exists_compacts_subset`), and taking germs along any
  shrinking gives the same class, because two shrinkings are both contained in their union.

## Main definitions

* `TauCeti.Topology.OpenNhdsFamily K`: the open neighbourhoods of a family `K` of compact sets.
* `TopCat.Presheaf.cechKGerm P K U h`: the germ map `Č(U, P) ⟶ Č(K, P.toKPresheaf)`.
* `TopCat.Presheaf.compactCoverCechCohomologyIso P n`: the isomorphism
  `Hⁿ(X; P.toKPresheaf) ≅ Hⁿ(X; P)` between compact-cover and open-cover Čech cohomology.
* `TopCat.Presheaf.compactCoverCechCohomologyNatIso A n`: the same isomorphism, natural in `P`.

## Main results

* `TopCat.Presheaf.isColimitCechNhdsCocone`: `Č(K, P.toKPresheaf)` is the colimit of the Čech
  complexes `Č(U, P)` over the open neighbourhoods `U` of `K`.
* `TauCeti.Topology.OpenNhdsFamily.exists_compacts_ge_iUnion_eq_univ_subset_opens`: an open
  neighbourhood `U` of a finite compact cover `K` contains a finite compact cover whose members
  contain both those of `K` and those of the shrinking `TauCeti.Topology.FiniteOpenCover.shrink`
  of `U`.
* `TopCat.Presheaf.homologyMap_cechKGerm_comp_compactCoverCechCohomologyIso_hom`: the isomorphism
  identifies taking germs along a compact cover with the map to the open-cover Čech cohomology.
* `TopCat.Presheaf.compactCoverCechCohomologyIso_hom_naturality`: the isomorphism is natural in
  the presheaf, because taking germs is (`TopCat.Presheaf.cechKGerm_naturality`).
* `TopCat.Presheaf.map_cechKGerm_comp_cechComplexFunctorMapIso_hom_app`: taking germs commutes
  with a change of coefficients along a functor preserving filtered colimits.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A,
  Definitions A.4.3 and A.4.10 and Lemma A.4.11.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe u u' v'

namespace TauCeti.Topology

variable {X : Type u} [TopologicalSpace X]

/-- The open neighbourhoods of a family `K` of compact subsets: families of opens `U` with
`K i ⊆ U i` for every `i`, ordered towards smaller neighbourhoods. -/
@[ext]
structure OpenNhdsFamily {ι : Type*} (K : ι → Compacts X) where
  /-- The open neighbourhood of each member. -/
  opens : ι → Opens X
  /-- Each member lies in its open neighbourhood. -/
  subset_opens (i : ι) : (K i : Set X) ⊆ opens i

namespace OpenNhdsFamily

variable {ι : Type*} {K : ι → Compacts X}

instance : Preorder (OpenNhdsFamily K) where
  le U V := ∀ i, V.opens i ≤ U.opens i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' i := (h' i).trans (h i)

/-- A neighbourhood `V` is larger in the order than `U` when its members are smaller. -/
theorem le_iff {U V : OpenNhdsFamily K} : U ≤ V ↔ ∀ i, V.opens i ≤ U.opens i := Iff.rfl

instance : Inhabited (OpenNhdsFamily K) := ⟨⟨fun _ ↦ ⊤, fun _ ↦ Set.subset_univ _⟩⟩

instance : IsDirectedOrder (OpenNhdsFamily K) where
  directed U V := ⟨⟨fun i ↦ U.opens i ⊓ V.opens i, fun i ↦ Set.subset_inter (U.subset_opens i)
    (V.subset_opens i)⟩, fun _ ↦ inf_le_left, fun _ ↦ inf_le_right⟩

/-- For neighbourhoods `U ≤ V` of a compact family, the refinement of the family of opens of `U` by
that of `V`, by the identity on indices. -/
def refinement {U V : OpenNhdsFamily K} (h : U ≤ V) :
    FormalCoproduct.mk ι V.opens ⟶ FormalCoproduct.mk ι U.opens :=
  ⟨id, fun i ↦ homOfLE (h i)⟩

@[simp]
theorem refinement_f {U V : OpenNhdsFamily K} (h : U ≤ V) : (refinement h).f = id :=
  (rfl)

@[simp]
theorem refinement_refl (U : OpenNhdsFamily K) (h : U ≤ U) : refinement h = 𝟙 _ :=
  (rfl)

@[simp]
theorem refinement_comp {U V W : OpenNhdsFamily K} (h : U ≤ V) (h' : V ≤ W) :
    refinement h' ≫ refinement h = refinement (h.trans h') :=
  (rfl)

end OpenNhdsFamily

/-- Every open neighbourhood of a finite product `K (a 0) ∩ ⋯ ∩ K (a n)` of members of a compact
family contains the product `U (a 0) ∩ ⋯ ∩ U (a n)` of the members of some open neighbourhood `U`
of the family. -/
theorem OpenNhdsFamily.exists_piObj_le [CompactSpace X] [T2Space X] {ι : Type*}
    {K : ι → Compacts X} {J : Type*} [Finite J] (a : J → ι) {W : Opens X}
    (hW : ((∏ᶜ fun j ↦ K (a j) : Compacts X) : Set X) ⊆ W) :
    ∃ U : OpenNhdsFamily K, (∏ᶜ fun j ↦ U.opens (a j)) ≤ W := by
  rw [Compacts.coe_piObj] at hW
  obtain ⟨O, hO, hKO, hOW⟩ := exists_isOpen_subset_iInter_subset
    (fun j ↦ (K (a j)).isCompact.isClosed) W.isOpen hW
  -- the neighbourhood of `K i` is the intersection of the `O j` with `a j = i`
  refine ⟨⟨fun i ↦ ⟨⋂ j, ⋂ (_ : a j = i), O j,
    isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ hO j⟩,
    fun i x hx ↦ Set.mem_iInter₂.2 fun j hj ↦ hKO j (hj ▸ hx)⟩, fun x hx ↦ hOW ?_⟩
  exact Set.mem_iInter.2 fun j ↦
    Set.mem_iInter₂.1 (SetLike.coe_subset_coe.2 (leOfHom (Pi.π _ j)) hx) j rfl

/-- The members of an open neighbourhood of a compact cover form an open cover. -/
theorem OpenNhdsFamily.isOpenCover {ι : Type*} {K : ι → Compacts X}
    (hK : ⋃ i, (K i : Set X) = Set.univ) (U : OpenNhdsFamily K) : IsOpenCover U.opens :=
  IsOpenCover.mk <| top_unique fun x _ ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hK ▸ Set.mem_univ x)
    exact Opens.mem_iSup.2 ⟨i, U.subset_opens i hi⟩

section Shrink

variable [CompactSpace X] [T2Space X]

/-- A finite open cover, as an open neighbourhood of its shrinking. It is an abbreviation so that
its members are visibly those of `W`. -/
noncomputable abbrev FiniteOpenCover.shrinkNhds (W : FiniteOpenCover X) :
    OpenNhdsFamily W.shrink.compacts :=
  ⟨W.opens, W.shrink_compacts_subset⟩

/-- **A compact cover inside an open neighbourhood, containing a shrinking.** For an open
neighbourhood `U` of a finite compact cover `K`, there is a family `L` of compact sets indexed like
`K`, covering `X`, with `K i ≤ L i`, `S i ≤ L i` and `L i ⊆ U i`, where `S` is the shrinking of the
open cover `U`. -/
theorem OpenNhdsFamily.exists_compacts_ge_iUnion_eq_univ_subset_opens
    (K : FiniteCompactCover X) (U : OpenNhdsFamily K.compacts) :
    ∃ L : ULift.{u} (Fin K.n) → Compacts X, (∀ i, K.compacts i ≤ L i) ∧
      (∀ i, (FiniteOpenCover.shrink ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩).compacts i ≤
        L i) ∧ ⋃ i, (L i : Set X) = Set.univ ∧ ∀ i, (L i : Set X) ⊆ U.opens i := by
  let W : FiniteOpenCover X := ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩
  refine ⟨fun i ↦ K.compacts i ⊔ W.shrink.compacts i, fun _ ↦ le_sup_left, fun _ ↦ le_sup_right,
    Set.univ_subset_iff.1 (K.iUnion_eq_univ ▸ Set.iUnion_mono fun i ↦ Set.subset_union_left),
    fun i ↦ Set.union_subset (U.subset_opens i) (W.shrinkNhds.subset_opens i)⟩

end Shrink

end TauCeti.Topology

namespace TopCat.Presheaf

open TauCeti.Topology TauCeti.CategoryTheory

section Germ

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {A : Type u'} [Category.{v'} A]
  [Preadditive A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A] (P : Presheaf A X)
  {ι : Type u} (K : ι → Compacts X)

/-- The degree `n` component of `cechKGerm`. -/
private def cechKGermX (U : ι → Opens X) (h : ∀ i, (K i : Set X) ⊆ U i) (n : ℕ) :
    ((cechComplexFunctor U).obj P).X n ⟶ ((cechComplexFunctor K).obj P.toKPresheaf).X n :=
  (cechXIso U P n).hom ≫ Limits.Pi.map (fun a : Fin (n + 1) → ι ↦
    P.kGerm _ _ (Compacts.coe_piObj_subset_piObj fun j ↦ h (a j))) ≫
      (cechXIso K P.toKPresheaf n).inv

@[reassoc]
private lemma cechKGermX_π (U : ι → Opens X) (h : ∀ i, (K i : Set X) ⊆ U i) (n : ℕ)
    (a : Fin (n + 1) → ι) :
    cechKGermX P K U h n ≫ (cechXIso K P.toKPresheaf n).hom ≫ Pi.π _ a =
      (cechXIso U P n).hom ≫ Pi.π _ a ≫
        P.kGerm _ _ (Compacts.coe_piObj_subset_piObj fun j ↦ h (a j)) := by
  simp [cechKGermX]

/-- The map from the Čech complex of a presheaf `P` for a family of opens `U` to the Čech complex
of the K-presheaf `P.toKPresheaf` for a family of compact sets `K` with `K i ⊆ U i`: on the factor
indexed by `a`, it takes the germ along `K (a 0) ∩ ⋯ ∩ K (a n)` of a section over
`U (a 0) ∩ ⋯ ∩ U (a n)` (`TopCat.Presheaf.cechKGerm_f_comp_cechXIso_hom_π`). -/
def cechKGerm (U : ι → Opens X) (h : ∀ i, (K i : Set X) ⊆ U i) :
    (cechComplexFunctor U).obj P ⟶ (cechComplexFunctor K).obj P.toKPresheaf where
  f n := cechKGermX P K U h n
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [← cancel_mono (cechXIso K P.toKPresheaf (i + 1)).hom]
    refine Pi.hom_ext _ _ fun k ↦ ?_
    simp only [Category.assoc]
    rw [cechComplexFunctor_obj_d_comp_cechXIso_hom_π, cechKGermX_π,
      cechComplexFunctor_obj_d_comp_cechXIso_hom_π_assoc, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    congr 1
    rw [cechKGermX_π_assoc]
    simp

/-- The factor of `cechKGerm` indexed by `a` takes germs. -/
@[reassoc]
theorem cechKGerm_f_comp_cechXIso_hom_π (U : ι → Opens X) (h : ∀ i, (K i : Set X) ⊆ U i) (n : ℕ)
    (a : Fin (n + 1) → ι) :
    (cechKGerm P K U h).f n ≫ (cechXIso K P.toKPresheaf n).hom ≫ Pi.π _ a =
      (cechXIso U P n).hom ≫ Pi.π _ a ≫
        P.kGerm _ _ (Compacts.coe_piObj_subset_piObj fun j ↦ h (a j)) :=
  cechKGermX_π P K U h n a

/-- `cechKGerm` commutes with the maps induced by refinements: for a refinement `φ` of the compact
family `K` by `K'` and a refinement `ψ` of the open family `U` by `U'` with the same function on
indices, restricting and then taking germs is taking germs and then restricting. -/
@[reassoc]
theorem cechKGerm_comp_cechComplexMap {U : ι → Opens X} (h : ∀ i, (K i : Set X) ⊆ U i)
    {ι' : Type u} {K' : ι' → Compacts X} {U' : ι' → Opens X}
    (h' : ∀ i, (K' i : Set X) ⊆ U' i) (φ : FormalCoproduct.mk _ K' ⟶ FormalCoproduct.mk _ K)
    (ψ : FormalCoproduct.mk _ U' ⟶ FormalCoproduct.mk _ U) (hψ : ψ.f = φ.f) :
    cechKGerm P K U h ≫ cechComplexMap P.toKPresheaf φ =
      cechComplexMap P ψ ≫ cechKGerm P K' U' h' := by
  ext n : 1
  rw [← cancel_mono (cechXIso K' P.toKPresheaf n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  obtain ⟨f, ψ⟩ := ψ
  obtain ⟨g, φ⟩ := φ
  obtain rfl : f = g := hψ
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [cechComplexMap_f_comp_cechXIso_hom_π, cechKGerm_f_comp_cechXIso_hom_π_assoc,
    cechKGerm_f_comp_cechXIso_hom_π, cechComplexMap_f_comp_cechXIso_hom_π_assoc]
  simp

/-- `cechKGerm` is natural in the presheaf: for a morphism of presheaves `α : P ⟶ Q`, applying `α`
and then taking germs is taking germs and then applying the induced morphism of K-presheaves
`TopCat.Presheaf.toKPresheafFunctorMap α`. -/
@[reassoc]
theorem cechKGerm_naturality {Q : Presheaf A X} (α : P ⟶ Q) (U : ι → Opens X)
    (h : ∀ i, (K i : Set X) ⊆ U i) :
    (cechComplexFunctor U).map α ≫ Q.cechKGerm K U h =
      P.cechKGerm K U h ≫ (cechComplexFunctor K).map (toKPresheafFunctorMap α) := by
  ext n : 1
  rw [← cancel_mono (cechXIso K Q.toKPresheaf n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [cechKGerm_f_comp_cechXIso_hom_π, cechComplexFunctor_map_f_comp_cechXIso_hom_π_assoc,
    cechComplexFunctor_map_f_comp_cechXIso_hom_π, cechKGerm_f_comp_cechXIso_hom_π_assoc,
    toKPresheafFunctorMap_app, kGerm_toKPresheafFunctorMapApp]

/-- `cechKGerm` commutes with a change of coefficients: for a functor `G` preserving filtered
colimits and the products of the Čech complexes, applying `G` to the germ map of `P` and then
identifying with the Čech complex of `P.toKPresheaf ⋙ G` (`cechComplexFunctorMapIso`) is identifying
with the Čech complex of `P ⋙ G`, taking its germs, and identifying the K-presheaf of `P ⋙ G` with
`P.toKPresheaf ⋙ G` (`TopCat.Presheaf.toKPresheafCompIso`). -/
@[reassoc]
theorem map_cechKGerm_comp_cechComplexFunctorMapIso_hom_app {B : Type*} [Category* B]
    [Preadditive B] [HasProducts.{u} B] [HasColimitsOfSize.{u, u} B] (G : A ⥤ B) [G.Additive]
    [PreservesFilteredColimitsOfSize.{u, u} G]
    [∀ n : ℕ, PreservesLimitsOfShape (Discrete (Fin (n + 1) → ι)) G] (U : ι → Opens X)
    (h : ∀ i, (K i : Set X) ⊆ U i) :
    (G.mapHomologicalComplex _).map (P.cechKGerm K U h) ≫
        (cechComplexFunctorMapIso K G).hom.app P.toKPresheaf =
      (cechComplexFunctorMapIso U G).hom.app P ≫ cechKGerm (P ⋙ G) K U h ≫
        (cechComplexFunctor K).map (P.toKPresheafCompIso G).inv := by
  ext n : 1
  rw [← cancel_mono (cechXIso K (P.toKPresheaf ⋙ G) n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  have hKU := Compacts.coe_piObj_subset_piObj fun j ↦ h (a j)
  -- the factors of the coefficient comparisons are `G` applied to the projections; once
  -- `cechXIso` is removed these are `cechComplexFunctorMap_app_f_π`, matched up to defeq
  have hK : ((cechComplexFunctorMapIso K G).hom.app P.toKPresheaf).f n ≫
      (cechXIso K (P.toKPresheaf ⋙ G) n).hom ≫ Pi.π _ a =
        G.map ((cechXIso K P.toKPresheaf n).hom ≫ Pi.π _ a) := by
    rw [cechXIso_hom_π, cechXIso_hom_π, cechComplexFunctorMapIso_hom]
    exact cechComplexFunctorMap_app_f_π K G P.toKPresheaf n a
  have hU : ((cechComplexFunctorMapIso U G).hom.app P).f n ≫ (cechXIso U (P ⋙ G) n).hom ≫
      Pi.π _ a ≫ G.map (P.kGerm _ _ hKU) =
        G.map ((cechXIso U P n).hom ≫ Pi.π _ a) ≫ G.map (P.kGerm _ _ hKU) := by
    rw [cechXIso_hom_π_assoc, cechXIso_hom_π, cechComplexFunctorMapIso_hom]
    exact (Category.assoc _ _ _).symm.trans (cechComplexFunctorMap_app_f_π U G P n a =≫ _)
  -- read both sides through the projections: each is `G` of the factor `a` of the germ map
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [cechComplexFunctor_map_f_comp_cechXIso_hom_π, cechKGerm_f_comp_cechXIso_hom_π_assoc,
    kGerm_toKPresheafCompIso_inv_app, hK, hU, Functor.mapHomologicalComplex_map_f, ← G.map_comp,
    ← G.map_comp, cechKGerm_f_comp_cechXIso_hom_π, Category.assoc]

/-- The Čech complexes of `P` for the open neighbourhoods of a family `K` of compact sets, as a
diagram indexed by these neighbourhoods; its transition maps restrict to smaller neighbourhoods.
The body is exposed so that the values of the diagram unfold to Čech complexes. -/
@[expose]
def cechNhdsDiagram : OpenNhdsFamily K ⥤ CochainComplex A ℕ where
  obj U := (cechComplexFunctor U.opens).obj P
  map f := cechComplexMap P (OpenNhdsFamily.refinement (leOfHom f))
  map_id U := by rw [OpenNhdsFamily.refinement_refl, cechComplexMap_id]
  map_comp f g := by rw [← cechComplexMap_comp, OpenNhdsFamily.refinement_comp]

omit [CompactSpace X] [T2Space X] [HasColimitsOfSize.{u, u} A] in
@[simp]
theorem cechNhdsDiagram_obj (U : OpenNhdsFamily K) :
    (P.cechNhdsDiagram K).obj U = (cechComplexFunctor U.opens).obj P :=
  rfl

omit [CompactSpace X] [T2Space X] [HasColimitsOfSize.{u, u} A] in
@[simp]
theorem cechNhdsDiagram_map {U V : OpenNhdsFamily K} (f : U ⟶ V) :
    (P.cechNhdsDiagram K).map f = cechComplexMap P (OpenNhdsFamily.refinement (leOfHom f)) :=
  rfl

/-- The germs `cechKGerm` form a cocone over the Čech complexes of `P` for the open neighbourhoods
of `K`, with point the Čech complex of `P.toKPresheaf` for `K`. The body is exposed so that its
point unfolds to that Čech complex. -/
@[expose, simps]
def cechNhdsCocone : Cocone (P.cechNhdsDiagram K) where
  pt := (cechComplexFunctor K).obj P.toKPresheaf
  ι :=
    { app U := P.cechKGerm K U.opens U.subset_opens
      naturality U V f := by
        refine (P.cechKGerm_comp_cechComplexMap K U.subset_opens V.subset_opens (𝟙 _)
          (OpenNhdsFamily.refinement (leOfHom f)) rfl).symm.trans ?_
        rw [cechComplexMap_id (P := P.toKPresheaf) (U := K)]
        exact (Category.comp_id _).trans (Category.comp_id _).symm }

end Germ

section Colimit

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {A : Type u'} [Category.{v'} A]
  [Abelian A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A] (P : Presheaf A X)
  {ι : Type u} [Finite ι] (K : ι → Compacts X)

/-- The open neighbourhood `U (a 0) ∩ ⋯ ∩ U (a n)` of `K (a 0) ∩ ⋯ ∩ K (a n)` attached to an open
neighbourhood `U` of the family `K`. -/
private def nhdsPiObjObj (n : ℕ) (a : Fin (n + 1) → ι) (U : OpenNhdsFamily K) :
    ↥(∏ᶜ fun j ↦ K (a j) : Compacts X).openNhds :=
  ⟨∏ᶜ fun j ↦ U.opens (a j), Compacts.coe_piObj_subset_piObj fun j ↦ U.subset_opens (a j)⟩

/-- `nhdsPiObjObj` as a functor to the opposite of the open neighbourhoods. -/
private def nhdsPiObj (n : ℕ) (a : Fin (n + 1) → ι) :
    OpenNhdsFamily K ⥤ (↥(∏ᶜ fun j ↦ K (a j) : Compacts X).openNhds)ᵒᵖ where
  obj U := op (nhdsPiObjObj K n a U)
  map {U V} f := (homOfLE (show nhdsPiObjObj K n a V ≤ nhdsPiObjObj K n a U from
    leOfHom (Limits.Pi.map fun j ↦ homOfLE (leOfHom f (a j))))).op
  map_id _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  map_comp _ _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

private instance (n : ℕ) (a : Fin (n + 1) → ι) : (nhdsPiObj K n a).Final := by
  refine Functor.final_of_exists_of_isFiltered _ (fun W ↦ ?_) fun {W U} s s' ↦ ?_
  · obtain ⟨U, hU⟩ := OpenNhdsFamily.exists_piObj_le a W.unop.property
    exact ⟨U, ⟨(homOfLE (show nhdsPiObjObj K n a U ≤ W.unop from hU)).op⟩⟩
  · exact ⟨U, 𝟙 U, by rw [Quiver.Hom.unop_inj (Subsingleton.elim s.unop s'.unop)]⟩

/-- The germs along `K (a 0) ∩ ⋯ ∩ K (a n)` of sections over the products
`U (a 0) ∩ ⋯ ∩ U (a n)`, as a colimit cocone indexed by the open neighbourhoods `U` of `K`. -/
private def isColimitWhiskerKGermCocone (n : ℕ) (a : Fin (n + 1) → ι) :
    IsColimit ((P.toKPresheafObjCocone (∏ᶜ fun j ↦ K (a j))).whisker (nhdsPiObj K n a)) :=
  (Functor.Final.isColimitWhiskerEquiv _ _).symm (P.isColimitToKPresheafObjCocone _)

omit [Finite ι] [HasColimitsOfSize.{u, u} A] in
/-- The restrictions of the factors of the degree `n` Čech terms to smaller open neighbourhoods. -/
private lemma factor_naturality (n : ℕ) (a : Fin (n + 1) → ι) {U V : OpenNhdsFamily K}
    (f : U ⟶ V) :
    (cechComplexMap P (OpenNhdsFamily.refinement (leOfHom f))).f n ≫
        (cechXIso V.opens P n).hom ≫ Pi.π _ a =
      ((cechXIso U.opens P n).hom ≫ Pi.π _ a) ≫
        (nhdsPiObj K n a ⋙ P.openNhdsDiagram (∏ᶜ fun j ↦ K (a j))).map f := by
  refine (cechComplexMap_f_comp_cechXIso_hom_π P _ n a).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (_ ≫ ·) (congrArg P.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

omit [Finite ι] in
/-- The factors of the degree `n` Čech terms, as a cone over the factor diagrams indexed by the
open neighbourhoods of `K`. -/
private def factorCone (n : ℕ) :
    Cone (Discrete.functor fun a : Fin (n + 1) → ι ↦
      nhdsPiObj K n a ⋙ P.openNhdsDiagram (∏ᶜ fun j ↦ K (a j))) where
  pt := P.cechNhdsDiagram K ⋙ HomologicalComplex.eval A _ n
  π := Discrete.natTrans fun a ↦
    { app U := (cechXIso U.opens P n).hom ≫ Pi.π _ a.as
      naturality _ _ f := P.factor_naturality K n a.as f }

omit [Finite ι] in
/-- The factor cone is a limit cone: the degree `n` Čech term is the product of its factors at each
open neighbourhood. -/
private def isLimitFactorCone (n : ℕ) : IsLimit (P.factorCone K n) :=
  evaluationJointlyReflectsLimits _ fun U ↦
    { lift s := (Pi.lift (fun a ↦ s.π.app ⟨a⟩) :
          s.pt ⟶ ∏ᶜ fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U.opens (a j)))) ≫
        (cechXIso U.opens P n).inv
      fac s a := (Category.assoc _ _ _).trans <|
        (_ ≫= Iso.inv_hom_id_assoc (cechXIso U.opens P n) (Pi.π _ a.as)).trans
          (Pi.lift_comp_π _ a.as)
      uniq s m hm := by
        refine (cancel_mono (cechXIso U.opens P n).hom).1 (Pi.hom_ext _ _ fun a ↦ ?_)
        -- `hm ⟨a⟩` is stated with the legs of the evaluated factor cone, which are
        -- `(cechXIso U.opens P n).hom ≫ Pi.π _ a` only after unfolding `factorCone` and
        -- `Cone.mapCone`, so `rw` does not apply and the composites are reassociated as terms
        refine ((Category.assoc _ _ _).trans (hm ⟨a⟩)).trans ?_
        exact (Pi.lift_comp_π
          (f := fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U.opens (a j))))
          (fun a ↦ s.π.app ⟨a⟩) a).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
          ((_ ≫= (cechXIso U.opens P n).inv_hom_id).trans (Category.comp_id _))).symm) }

variable [HasExactColimitsOfShape (OpenNhdsFamily K) A]

/-- In each degree, the Čech complex of `P.toKPresheaf` for `K` is the colimit of the Čech complexes
of `P` for the open neighbourhoods of `K`: colimits of shape `OpenNhdsFamily K` commute with the
finite product of factors, and the colimit of each factor is the value of `P.toKPresheaf`. -/
private theorem isIso_colimitDesc_eval (n : ℕ) :
    IsIso (colimit.desc (P.cechNhdsDiagram K ⋙ HomologicalComplex.eval A _ n)
      ((HomologicalComplex.eval A _ n).mapCocone (P.cechNhdsCocone K))) := by
  let hL := isLimitOfPreserves colim (P.isLimitFactorCone K n)
  let e (a : Fin (n + 1) → ι) := (colimit.isColimit _).coconePointUniqueUpToIso
    (P.isColimitWhiskerKGermCocone K n a)
  let α (a : Fin (n + 1) → ι) : P.cechNhdsDiagram K ⋙ HomologicalComplex.eval A _ n ⟶
      nhdsPiObj K n a ⋙ P.openNhdsDiagram (∏ᶜ fun j ↦ K (a j)) :=
    (P.factorCone K n).π.app ⟨a⟩
  -- the descended map in product coordinates
  let φ : colimit (P.cechNhdsDiagram K ⋙ HomologicalComplex.eval A _ n) ⟶
      ∏ᶜ fun a : Fin (n + 1) → ι ↦ P.toKPresheaf.obj (op (∏ᶜ fun j ↦ K (a j))) :=
    colimit.desc _ ((HomologicalComplex.eval A _ n).mapCocone (P.cechNhdsCocone K)) ≫
      (cechXIso K P.toKPresheaf n).hom
  have key (a : Fin (n + 1) → ι) :
      φ ≫ Pi.π _ a = colimMap (α a) ≫ (e a).hom := by
    refine colimit.hom_ext fun U ↦ ?_
    refine ((colimit.ι _ U ≫= Category.assoc _ _ _).trans (colimit.ι_desc_assoc _ U _)).trans ?_
    refine (P.cechKGerm_f_comp_cechXIso_hom_π K U.opens U.subset_opens n a).trans ?_
    refine Eq.trans ?_ (ι_colimMap_assoc (α a) U (e a).hom).symm
    exact (Category.assoc _ _ _).symm.trans
      (_ ≫= (IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
        (P.isColimitWhiskerKGermCocone K n a) U).symm)
  let ψ : (∏ᶜ fun a : Fin (n + 1) → ι ↦ P.toKPresheaf.obj (op (∏ᶜ fun j ↦ K (a j)))) ⟶
      colimit (P.cechNhdsDiagram K ⋙ HomologicalComplex.eval A _ n) :=
    hL.lift ⟨_, Discrete.natTrans fun a ↦ Pi.π _ a.as ≫ (e a.as).inv⟩
  have hψ (a : Fin (n + 1) → ι) :
      ψ ≫ colimMap (α a) = Pi.π _ a ≫ (e a).inv :=
    hL.fac _ ⟨a⟩
  -- the composites are formed as terms: the legs of the mapped cone are the maps `colim.map _`
  -- only up to unfolding `Functor.mapCone`, which `rw` does not see through
  have : IsIso φ := ⟨ψ, hL.hom_ext fun ⟨a⟩ ↦
      (Category.assoc _ _ _).trans <| (φ ≫= hψ a).trans <| (Category.assoc _ _ _).symm.trans <|
        (key a =≫ _).trans <| (Category.assoc _ _ _).trans <| (_ ≫= (e a).hom_inv_id).trans <|
          (Category.comp_id _).trans (Category.id_comp _).symm,
    Pi.hom_ext _ _ fun a ↦
      (Category.assoc _ _ _).trans <| (ψ ≫= key a).trans <| (Category.assoc _ _ _).symm.trans <|
        (hψ a =≫ _).trans <| (Category.assoc _ _ _).trans <| (_ ≫= (e a).inv_hom_id).trans <|
          (Category.comp_id _).trans (Category.id_comp _).symm⟩
  have h : φ ≫ (cechXIso K P.toKPresheaf n).inv =
      colimit.desc _ ((HomologicalComplex.eval A _ n).mapCocone (P.cechNhdsCocone K)) :=
    (Category.assoc _ _ _).trans ((_ ≫= (cechXIso K P.toKPresheaf n).hom_inv_id).trans
      (Category.comp_id _))
  rw [← h]
  exact IsIso.comp_isIso' this (cechXIso K P.toKPresheaf n).isIso_inv

/-- **The Čech complex of the K-presheaf of germs.** For a finite family `K` of compact sets, the
Čech complex of `P.toKPresheaf` for `K` is the colimit of the Čech complexes of `P` for the open
neighbourhoods `U` of `K`, with the germ maps `cechKGerm` as insertions. -/
def isColimitCechNhdsCocone : IsColimit (P.cechNhdsCocone K) :=
  HomologicalComplex.isColimitOfEval _ _ fun n ↦
    haveI : IsIso ((colimit.isColimit _).desc _) := P.isIso_colimitDesc_eval K n
    IsColimit.ofPointIso (colimit.isColimit _)

/-- **Čech cohomology of the K-presheaf of germs.** For a finite family `K` of compact sets, the
Čech cohomology of `P.toKPresheaf` for `K` is the colimit of the Čech cohomologies of `P` for the
open neighbourhoods of `K`, since filtered colimits are exact in `A`. -/
def isColimitHomologyCechNhdsCocone (n : ℕ) :
    IsColimit ((HomologicalComplex.homologyFunctor A _ n).mapCocone (P.cechNhdsCocone K)) :=
  isColimitOfPreserves _ (P.isColimitCechNhdsCocone K)

end Colimit

section Comparison

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {A : Type u'} [Category.{v'} A]
  [Abelian A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A] [AB5OfSize.{u, u} A]
  (P : Presheaf A X) (n : ℕ)

/-- The map from the Čech cohomology of `P.toKPresheaf` for a finite compact cover `K` to the
Čech cohomology of `P`, through the Čech cohomologies of the open neighbourhoods of `K`. -/
private def toCech (K : FiniteCompactCover X) :
    ((cechComplexFunctor K.compacts).obj P.toKPresheaf).homology n ⟶
      (cechCohomology X A n).obj P :=
  (P.isColimitHomologyCechNhdsCocone K.compacts n).desc
    { pt := _
      ι :=
        { app U := (toCechCohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P
          naturality _ _ _ :=
            (homologyMap_cechComplexMap_comp_toCechCohomology_app A n _ _ _ P).trans
              (Category.comp_id _).symm } }

/-- `toCech` restricts to the map from the Čech cohomology of each open neighbourhood of `K`. -/
private lemma homologyMap_cechKGerm_comp_toCech (K : FiniteCompactCover X)
    (U : OpenNhdsFamily K.compacts) :
    HomologicalComplex.homologyMap (P.cechKGerm K.compacts U.opens U.subset_opens) n ≫
        P.toCech n K =
      (toCechCohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P :=
  (P.isColimitHomologyCechNhdsCocone K.compacts n).fac _ U

/-- The structure map of the compact-cover Čech cohomology at a finite compact cover, at `P`. -/
private abbrev ιc (K : FiniteCompactCover X) :=
  (TauCeti.CategoryTheory.cechCohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n
    K).app P.toKPresheaf

/-- The maps `toCech` are compatible with refinements of finite compact covers. -/
private lemma homologyMap_cechComplexMap_comp_toCech ⦃K K' : FiniteCompactCover X⦄ (_ : K ≤ K')
    (φ : K'.toFormalCoproduct ⟶ K.toFormalCoproduct) :
    HomologicalComplex.homologyMap (cechComplexMap P.toKPresheaf φ) n ≫ P.toCech n K' =
      P.toCech n K := by
  refine (P.isColimitHomologyCechNhdsCocone K.compacts n).hom_ext fun U ↦ ?_
  -- the neighbourhood of `K'` given by the members of `U` along the refinement `φ`
  let U' : OpenNhdsFamily K'.compacts :=
    ⟨fun j ↦ U.opens (φ.f j), fun j x hx ↦ U.subset_opens _ (leOfHom (φ.φ j) hx)⟩
  let ψ : FormalCoproduct.mk _ U'.opens ⟶ FormalCoproduct.mk _ U.opens := ⟨φ.f, fun _ ↦ 𝟙 _⟩
  have e := P.cechKGerm_comp_cechComplexMap K.compacts U.subset_opens U'.subset_opens φ ψ rfl
  refine ((Category.assoc _ _ _).symm.trans ?_).trans
    (P.homologyMap_cechKGerm_comp_toCech n K U).symm
  refine ((HomologicalComplex.homologyMap_comp _ _ n).symm =≫ _).trans ?_
  refine (congrArg (fun g ↦ HomologicalComplex.homologyMap g n ≫ P.toCech n K') e).trans ?_
  refine ((HomologicalComplex.homologyMap_comp _ _ n =≫ _).trans (Category.assoc _ _ _)).trans ?_
  rw [P.homologyMap_cechKGerm_comp_toCech n K' U']
  exact homologyMap_cechComplexMap_comp_toCechCohomology_app A n ψ _ _ P

/-- **The comparison map from compact-cover to open-cover Čech cohomology.** The map
`H^n(X; P.toKPresheaf) ⟶ H^n(X; P)` whose restriction to the Čech cohomology of a finite compact
cover `K` is the colimit, over the open neighbourhoods `U` of `K`, of the maps from the Čech
cohomologies of the open covers `U`. -/
private def compactCoverCechCohomologyToCechCohomology :
    (compactCoverCechCohomology X A n).obj P.toKPresheaf ⟶ (cechCohomology X A n).obj P :=
  cechCohomologyDesc _ _ n (fun K ↦ P.toCech n K) (P.homologyMap_cechComplexMap_comp_toCech n)

/-- On the Čech cohomology of an open neighbourhood `U` of a finite compact cover `K`, taking germs
along `K` and then the comparison map is the map to the open-cover Čech cohomology. -/
private theorem homologyMap_cechKGerm_comp_compactCoverCechCohomologyToCechCohomology
    (K : FiniteCompactCover X) (U : OpenNhdsFamily K.compacts) :
    HomologicalComplex.homologyMap (P.cechKGerm K.compacts U.opens U.subset_opens) n ≫
        (TauCeti.CategoryTheory.cechCohomologyι FiniteCompactCover.toFormalCoproduct
          (fun _ _ h ↦ h) n K).app P.toKPresheaf ≫
          P.compactCoverCechCohomologyToCechCohomology n =
      (toCechCohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P :=
  (_ ≫= cechCohomologyι_app_cechCohomologyDesc FiniteCompactCover.toFormalCoproduct
    (fun _ _ h ↦ h) n (fun K ↦ P.toCech n K) (P.homologyMap_cechComplexMap_comp_toCech n) K).trans
      (P.homologyMap_cechKGerm_comp_toCech n K U)

/-- Germs along a finite compact cover `K` of sections over an open neighbourhood `U`, followed by
the structure map of the compact-cover Čech cohomology. -/
private abbrev germι (K : FiniteCompactCover X) (U : OpenNhdsFamily K.compacts) :
    ((cechComplexFunctor U.opens).obj P).homology n ⟶
      (compactCoverCechCohomology X A n).obj P.toKPresheaf :=
  HomologicalComplex.homologyMap (P.cechKGerm K.compacts U.opens U.subset_opens) n ≫ P.ιc n K

omit [AB5OfSize.{u, u} A] in
/-- `germι` is compatible with a refinement `φ` of finite compact covers and a refinement `ψ` of
their open neighbourhoods whose germ maps commute with them. -/
private lemma homologyMap_cechComplexMap_comp_germι {K K' : FiniteCompactCover X}
    (φ : K'.toFormalCoproduct ⟶ K.toFormalCoproduct) (U : OpenNhdsFamily K.compacts)
    (U' : OpenNhdsFamily K'.compacts)
    (ψ : FormalCoproduct.mk _ U'.opens ⟶ FormalCoproduct.mk _ U.opens)
    (e : P.cechKGerm K.compacts U.opens U.subset_opens ≫ cechComplexMap P.toKPresheaf φ =
      cechComplexMap P ψ ≫ P.cechKGerm K'.compacts U'.opens U'.subset_opens) :
    HomologicalComplex.homologyMap (cechComplexMap P ψ) n ≫ P.germι n K' U' = P.germι n K U :=
  -- the structure maps `ιc` have as source the homology of the Čech complex only after unfolding
  -- the diagram, so `rw` does not apply and the composites are reassociated as terms
  (Category.assoc _ _ _).symm.trans <|
    ((HomologicalComplex.homologyMap_comp _ _ n).symm =≫ _).trans <|
      (congrArg (fun g ↦ HomologicalComplex.homologyMap g n ≫ P.ιc n K') e.symm).trans <|
        (HomologicalComplex.homologyMap_comp _ _ n =≫ _).trans <| (Category.assoc _ _ _).trans <|
          _ ≫= homologyMap_cechComplexMap_comp_cechCohomologyι_app
            FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n ⟨φ⟩ φ P.toKPresheaf

omit [AB5OfSize.{u, u} A] in
/-- `germι` does not change when the compact cover is enlarged inside the open neighbourhood. -/
private lemma germι_eq_of_le (K : FiniteCompactCover X) (L : ULift.{u} (Fin K.n) → Compacts X)
    (hKL : ∀ i, K.compacts i ≤ L i) (hL : ⋃ i, (L i : Set X) = Set.univ)
    (U : OpenNhdsFamily K.compacts) (hLU : ∀ i, (L i : Set X) ⊆ U.opens i) :
    P.germι n K U = P.germι n ⟨K.n, L, hL⟩ ⟨U.opens, hLU⟩ := by
  let φ : K.toFormalCoproduct ⟶ FiniteCompactCover.toFormalCoproduct ⟨K.n, L, hL⟩ :=
    ⟨id, fun i ↦ homOfLE (hKL i)⟩
  have h := P.homologyMap_cechComplexMap_comp_germι n φ ⟨U.opens, hLU⟩ U (𝟙 _)
    (P.cechKGerm_comp_cechComplexMap L hLU U.subset_opens φ (𝟙 _) rfl)
  rw [cechComplexMap_id, HomologicalComplex.homologyMap_id, Category.id_comp] at h
  exact h

omit [AB5OfSize.{u, u} A] in
/-- `germι` does not depend on the compact cover inside a given open cover. -/
private lemma germι_shrink (K : FiniteCompactCover X) (U : OpenNhdsFamily K.compacts) :
    P.germι n (FiniteOpenCover.shrink ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩)
      (FiniteOpenCover.shrinkNhds ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩) =
        P.germι n K U := by
  let W : FiniteOpenCover X := ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩
  obtain ⟨L, hKL, hSL, hL, hLU⟩ :=
    OpenNhdsFamily.exists_compacts_ge_iUnion_eq_univ_subset_opens K U
  exact (P.germι_eq_of_le n W.shrink L hSL hL W.shrinkNhds hLU).trans
    (P.germι_eq_of_le n K L hKL hL U hLU).symm

omit [AB5OfSize.{u, u} A] in
/-- The maps `germι` at the shrinkings are compatible with refinements of finite open covers. -/
private lemma homologyMap_cechComplexMap_comp_germι_shrink ⦃W W' : FiniteOpenCover X⦄ (_ : W ≤ W')
    (φ : W'.toFormalCoproduct ⟶ W.toFormalCoproduct) :
    HomologicalComplex.homologyMap (cechComplexMap P φ) n ≫ P.germι n W'.shrink W'.shrinkNhds =
      P.germι n W.shrink W.shrinkNhds := by
  obtain ⟨L, hSL, hL, hLW, hL'⟩ := W.exists_compacts_shrink_le φ
  rw [P.germι_eq_of_le n W.shrink L hSL hL W.shrinkNhds hLW]
  let ψ : W'.shrink.toFormalCoproduct ⟶ FiniteCompactCover.toFormalCoproduct ⟨W.shrink.n, L, hL⟩ :=
    ⟨φ.f, fun j ↦ homOfLE (hL' j)⟩
  exact P.homologyMap_cechComplexMap_comp_germι n ψ ⟨W.opens, hLW⟩ W'.shrinkNhds φ
    (P.cechKGerm_comp_cechComplexMap L hLW W'.shrinkNhds.subset_opens ψ φ rfl)

/-- The comparison map from the open-cover Čech cohomology, computed by finite open covers, to the
compact-cover Čech cohomology: on a finite open cover it takes germs along a shrinking. -/
private noncomputable def fromCechFinite :
    (TauCeti.CategoryTheory.cechCohomology A FiniteOpenCover.toFormalCoproduct
      (fun _ _ h ↦ h) n).obj P ⟶ (compactCoverCechCohomology X A n).obj P.toKPresheaf :=
  cechCohomologyDesc _ _ n (fun W ↦ P.germι n W.shrink W.shrinkNhds)
    (P.homologyMap_cechComplexMap_comp_germι_shrink n)

omit [AB5OfSize.{u, u} A] in
/-- `fromCechFinite` restricts to `germι` at the shrinking of each finite open cover. -/
private lemma ιf_comp_fromCechFinite (W : FiniteOpenCover X) :
    (TauCeti.CategoryTheory.cechCohomologyι FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
      W).app P ≫ P.fromCechFinite n = P.germι n W.shrink W.shrinkNhds := by
  unfold fromCechFinite
  exact cechCohomologyι_app_cechCohomologyDesc FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
    (fun W ↦ P.germι n W.shrink W.shrinkNhds)
    (P.homologyMap_cechComplexMap_comp_germι_shrink n) W

/-- **The compact-cover Čech cohomology of the K-presheaf of germs is the Čech cohomology**
(Pardon, Lemma A.4.11). On a compact Hausdorff space `X`, for a presheaf `P` with values in an
abelian category with exact filtered colimits, the Čech cohomology of the K-presheaf
`P.toKPresheaf` for finite compact covers is canonically isomorphic to the Čech cohomology of `P`
for open covers. On the Čech cohomology of an open neighbourhood `U` of a finite compact cover
`K`, the isomorphism identifies taking germs along `K` with the map to the open-cover Čech
cohomology (`TopCat.Presheaf.homologyMap_cechKGerm_comp_compactCoverCechCohomologyIso_hom`). -/
noncomputable def compactCoverCechCohomologyIso :
    (compactCoverCechCohomology X A n).obj P.toKPresheaf ≅ (cechCohomology X A n).obj P where
  hom := P.compactCoverCechCohomologyToCechCohomology n
  inv := (finiteCechCohomologyIso X A n).inv.app P ≫ P.fromCechFinite n
  hom_inv_id := by
    refine cechCohomology_obj_hom_ext fun K ↦
      (P.isColimitHomologyCechNhdsCocone K.compacts n).hom_ext fun U ↦ ?_
    let W : FiniteOpenCover X := ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩
    -- the inverse of `finiteCechCohomologyIso` at the finite open cover `W`, by the identity
    -- refinement
    have h : (toCechCohomology A n W.opens W.isOpenCover).app P ≫
        (finiteCechCohomologyIso X A n).inv.app P =
          (cechCohomologyι FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n W).app P :=
      (NatTrans.congr_app (toCechCohomology_comp_finiteCechCohomologyIso_inv X A n W.opens
        W.isOpenCover W (𝟙 _)) P).trans <|
          NatTrans.congr_app ((cechComplexHomologyMap_id A n =≫ _).trans (Category.id_comp _)) P
    -- the structure maps compose with the homology of the germ maps only after unfolding the
    -- diagrams, so `rw` does not apply and the composites are reassociated as terms
    exact ((Category.assoc _ _ _).trans (_ ≫= Category.assoc _ _ _)).symm.trans <|
      (P.homologyMap_cechKGerm_comp_compactCoverCechCohomologyToCechCohomology n K U =≫ _).trans <|
        (Category.assoc _ _ _).symm.trans <| (h =≫ _).trans <|
          (P.ιf_comp_fromCechFinite n W).trans <|
            (P.germι_shrink n K U).trans (_ ≫= Category.comp_id _).symm
  inv_hom_id := by
    suffices h : P.fromCechFinite n ≫ P.compactCoverCechCohomologyToCechCohomology n =
        (finiteCechCohomologyIso X A n).hom.app P by
      rw [Category.assoc, h, Iso.inv_hom_id_app]
    refine cechCohomology_obj_hom_ext fun W ↦ ?_
    have h₁ := P.homologyMap_cechKGerm_comp_compactCoverCechCohomologyToCechCohomology n
      W.shrink W.shrinkNhds
    have h₂ := NatTrans.congr_app (cechCohomologyι_comp_finiteCechCohomologyIso_hom X A n W) P
    rw [NatTrans.comp_app] at h₂
    rw [h₂, ← Category.assoc, P.ιf_comp_fromCechFinite n W]
    exact (Category.assoc _ _ _).trans h₁

/-- The isomorphism `compactCoverCechCohomologyIso` on the Čech cohomology of an open
neighbourhood `U` of a finite compact cover `K`: taking germs along `K`, then the structure map of
the compact-cover Čech cohomology and the isomorphism, is the map to the open-cover Čech
cohomology. -/
@[reassoc]
theorem homologyMap_cechKGerm_comp_compactCoverCechCohomologyIso_hom (K : FiniteCompactCover X)
    (U : OpenNhdsFamily K.compacts) :
    HomologicalComplex.homologyMap (P.cechKGerm K.compacts U.opens U.subset_opens) n ≫
        (TauCeti.CategoryTheory.cechCohomologyι FiniteCompactCover.toFormalCoproduct
          (fun _ _ h ↦ h) n K).app P.toKPresheaf ≫ (P.compactCoverCechCohomologyIso n).hom =
      (toCechCohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P :=
  P.homologyMap_cechKGerm_comp_compactCoverCechCohomologyToCechCohomology n K U

/-- The inverse of `compactCoverCechCohomologyIso` sends the image of the Čech cohomology of an
open neighbourhood `U` of a finite compact cover `K` to the classes of the germs along `K`. -/
@[reassoc]
theorem toCechCohomology_comp_compactCoverCechCohomologyIso_inv (K : FiniteCompactCover X)
    (U : OpenNhdsFamily K.compacts) :
    (toCechCohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P ≫
        (P.compactCoverCechCohomologyIso n).inv =
      HomologicalComplex.homologyMap (P.cechKGerm K.compacts U.opens U.subset_opens) n ≫
        (TauCeti.CategoryTheory.cechCohomologyι FiniteCompactCover.toFormalCoproduct
          (fun _ _ h ↦ h) n K).app P.toKPresheaf :=
  (Iso.comp_inv_eq _).2 <|
    (P.homologyMap_cechKGerm_comp_compactCoverCechCohomologyIso_hom n K U).symm.trans
      (Category.assoc _ _ _).symm

/-- **Naturality of Lemma A.4.11.** The isomorphism `compactCoverCechCohomologyIso` is natural in
the presheaf: a morphism `α : P ⟶ Q` acts on the compact-cover Čech cohomology through the induced
morphism of K-presheaves `TopCat.Presheaf.toKPresheafFunctorMap α` as it acts on the open-cover Čech
cohomology. -/
@[reassoc]
theorem compactCoverCechCohomologyIso_hom_naturality {Q : Presheaf A X} (α : P ⟶ Q) :
    (compactCoverCechCohomology X A n).map (toKPresheafFunctorMap α) ≫
        (Q.compactCoverCechCohomologyIso n).hom =
      (P.compactCoverCechCohomologyIso n).hom ≫ (cechCohomology X A n).map α := by
  refine cechCohomology_obj_hom_ext fun K ↦
    (P.isColimitHomologyCechNhdsCocone K.compacts n).hom_ext fun U ↦ ?_
  have hι := (cechCohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n K).naturality
    (toKPresheafFunctorMap α)
  have hU := (toCechCohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).naturality α
  -- the structure maps compose with the homology of the germ maps only after unfolding the
  -- diagrams, so the composites are reassociated as terms
  calc _ = HomologicalComplex.homologyMap (P.cechKGerm K.compacts U.opens U.subset_opens) n ≫
        HomologicalComplex.homologyMap
          ((cechComplexFunctor K.compacts).map (toKPresheafFunctorMap α)) n ≫
          (cechCohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n K).app
            Q.toKPresheaf ≫ (Q.compactCoverCechCohomologyIso n).hom :=
        _ ≫= ((Category.assoc _ _ _).symm.trans ((hι.symm =≫ _).trans (Category.assoc _ _ _)))
    _ = HomologicalComplex.homologyMap ((cechComplexFunctor U.opens).map α) n ≫
        (toCechCohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app Q := by
      rw [← HomologicalComplex.homologyMap_comp_assoc, ← cechKGerm_naturality,
        HomologicalComplex.homologyMap_comp_assoc,
        homologyMap_cechKGerm_comp_compactCoverCechCohomologyIso_hom]
    _ = _ := hU.trans <| (P.homologyMap_cechKGerm_comp_compactCoverCechCohomologyIso_hom n K U).symm
        =≫ _ |>.trans <| (Category.assoc _ _ _).trans (_ ≫= Category.assoc _ _ _)

end Comparison

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] (A : Type u') [Category.{v'} A]
  [Abelian A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A] [AB5OfSize.{u, u} A] (n : ℕ)

/-- **Lemma A.4.11 as a natural isomorphism.** On a compact Hausdorff space `X`, taking the
K-presheaf of germs and then compact-cover Čech cohomology is naturally isomorphic to open-cover
Čech cohomology, as functors on presheaves with values in an abelian category with exact filtered
colimits. Its components are `TopCat.Presheaf.compactCoverCechCohomologyIso`. -/
noncomputable def compactCoverCechCohomologyNatIso :
    toKPresheafFunctor (A := A) (X := X) ⋙ compactCoverCechCohomology X A n ≅
      cechCohomology X A n :=
  NatIso.ofComponents (fun P ↦ P.compactCoverCechCohomologyIso n)
    fun α ↦ compactCoverCechCohomologyIso_hom_naturality _ n α

/-- The components of `compactCoverCechCohomologyNatIso` are the isomorphisms
`compactCoverCechCohomologyIso`. -/
@[simp]
theorem compactCoverCechCohomologyNatIso_hom_app (P : Presheaf A X) :
    (compactCoverCechCohomologyNatIso A n).hom.app P = (P.compactCoverCechCohomologyIso n).hom :=
  (rfl)

/-- The inverse components of `compactCoverCechCohomologyNatIso` are the inverses of
`compactCoverCechCohomologyIso`. -/
@[simp]
theorem compactCoverCechCohomologyNatIso_inv_app (P : Presheaf A X) :
    (compactCoverCechCohomologyNatIso A n).inv.app P = (P.compactCoverCechCohomologyIso n).inv :=
  (rfl)

end TopCat.Presheaf
