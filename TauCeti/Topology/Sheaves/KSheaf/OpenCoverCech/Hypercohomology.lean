/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
public import TauCeti.Algebra.Homology.TotalComplex.Colimit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Shift
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.Cofinal
public import TauCeti.Topology.Sheaves.KSheaf.OpenCoverCech.Basic

/-!
# Compact-cover Čech hypercohomology of the K-presheaf of germs of a complex

Let `X` be a compact Hausdorff space and `P` a presheaf of cochain complexes on `X` with values in
an abelian category `A` with exact filtered colimits, such as modules over a ring. The K-presheaf
of complexes `P.toKPresheaf` takes a compact set `K` to the complex of germs along `K` of sections
of `P`. This file proves that the compact-cover Čech hypercohomology of `P.toKPresheaf`
(`TauCeti.Topology.compactCoverCechHypercohomology`, a colimit over finite compact covers) is
canonically isomorphic to the open-cover Čech hypercohomology of `P`
(`TauCeti.Topology.cechHypercohomology`, a colimit over open covers)
(`TopCat.Presheaf.compactCoverCechHypercohomologyIso`). This is the form for complexes of Pardon's
Lemma A.4.11, whose form for a single presheaf is
`TopCat.Presheaf.compactCoverCechCohomologyIso`. No sheaf condition on `P` and no lower bound on
its complexes is needed. For a complex of sheaves `F`, whose K-presheaf of germs is the complex of
K-sheaves attached to `F` (`TopCat.Presheaf.toKPresheaf`), it identifies the open-cover
hypercohomology of `F` with the compact-cover hypercohomology of that complex of K-sheaves.

The proof compares total Čech complexes cover by cover, as for a single presheaf.

* A presheaf of complexes is a presheaf with values in the abelian category of complexes, so for a
  finite family `K` of compact sets the Čech double complex of `P.toKPresheaf` for `K` is the
  colimit of the Čech double complexes of `P` for the open neighbourhoods `U` of `K`
  (`TopCat.Presheaf.isColimitCechNhdsCocone`). Totalization commutes with colimits
  (`CategoryTheory.Limits.IsColimit.totalComplex`), and cohomology with filtered colimits, so the
  cohomology of the total Čech complex of `P.toKPresheaf` for `K` is the colimit of those of `P`
  for the `U`, the insertions being the total germ maps `TopCat.Presheaf.cechTotalKGerm`
  (`TopCat.Presheaf.isColimitHomologyCechTotalNhdsCocone`).
* Every open neighbourhood of a compact cover is an open cover, which gives the map from the
  compact-cover to the open-cover hypercohomology. In the other direction, the open-cover
  hypercohomology is computed by finite open covers
  (`TauCeti.Topology.finiteCechHypercohomologyIso`), every finite open cover shrinks to a compact
  cover (`TauCeti.Topology.FiniteOpenCover.shrink`), and taking germs along any shrinking gives the
  same class, because two shrinkings are both contained in their union.

## Main definitions

* `TopCat.Presheaf.cechTotalKGerm P K U h`: the germ map from the total Čech complex of `P` for a
  family of opens `U` to that of `P.toKPresheaf` for a family `K` of compact sets with `K i ⊆ U i`.
* `TopCat.Presheaf.compactCoverCechHypercohomologyIso P n`: the isomorphism
  `Hⁿ(X; P.toKPresheaf) ≅ Hⁿ(X; P)` between compact-cover and open-cover Čech hypercohomology.
* `TopCat.Presheaf.compactCoverCechHypercohomologyNatIso A n`: the same isomorphism, natural in
  `P`.

## Main results

* `TopCat.Presheaf.isColimitHomologyCechTotalNhdsCocone`: the cohomology of the total Čech complex
  of `P.toKPresheaf` for `K` is the colimit of those of `P` for the open neighbourhoods of `K`.
* `TopCat.Presheaf.homologyMap_cechTotalKGerm_comp_compactCoverCechHypercohomologyIso_hom`: the
  isomorphism identifies taking germs along a compact cover with the map to the open-cover Čech
  hypercohomology.
* `TopCat.Presheaf.compactCoverCechHypercohomologyIso_hom_naturality`: the isomorphism is natural
  in the presheaf of complexes.
* `TopCat.Presheaf.compactCoverCechHypercohomologyIso_hom_comp_cechHypercohomologyShiftIso_hom`:
  the isomorphism is compatible with shifting the complexes, through the shift isomorphisms
  `TauCeti.CategoryTheory.cechHypercohomologyShiftIso` of open-cover and compact-cover Čech
  hypercohomology. On total Čech complexes this is
  `TopCat.Presheaf.cechTotalKGerm_comp_cechTotalComplexShiftIso_hom`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A,
  Definitions A.4.3 and A.4.10 and Lemma A.4.11.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe u u' v'

namespace TopCat.Presheaf

open TauCeti.Topology TauCeti.CategoryTheory

section Germ

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {A : Type u'} [Category.{v'} A]
  [Preadditive A] [HasZeroObject A] [HasProducts.{u} A] [HasCoproducts.{0} A]
  [HasColimitsOfSize.{u, u} A] (P : Presheaf (CochainComplex A ℤ) X) {ι : Type u}
  (K : ι → Compacts X)

/-- The map from the total Čech complex of a presheaf of complexes `P` for a family of opens `U` to
the total Čech complex of the K-presheaf of complexes `P.toKPresheaf` for a family `K` of compact
sets with `K i ⊆ U i`: the totalization of the germ map of Čech double complexes
`TopCat.Presheaf.cechKGerm`, which on the factor indexed by `a` takes the germ along
`K (a 0) ∩ ⋯ ∩ K (a p)` of a section over `U (a 0) ∩ ⋯ ∩ U (a p)`. -/
def cechTotalKGerm (U : ι → Opens X) (h : ∀ i, (K i : Set X) ⊆ U i) :
    (cechTotalComplexFunctor U).obj P ⟶ (cechTotalComplexFunctor K).obj P.toKPresheaf :=
  HomologicalComplex₂.total.map
    (HomologicalComplex.extendMap (P.cechKGerm K U h) ComplexShape.embeddingUpNat)
    (ComplexShape.up ℤ)

/-- `cechTotalKGerm` is the totalization of the germ map of Čech double complexes. -/
theorem cechTotalKGerm_def (U : ι → Opens X) (h : ∀ i, (K i : Set X) ⊆ U i) :
    P.cechTotalKGerm K U h = HomologicalComplex₂.total.map
      (HomologicalComplex.extendMap (P.cechKGerm K U h) ComplexShape.embeddingUpNat)
      (ComplexShape.up ℤ) :=
  (rfl)

/-- `cechTotalKGerm` commutes with the maps induced by refinements: for a refinement `φ` of the
compact family `K` by `K'` and a refinement `ψ` of the open family `U` by `U'` with the same
function on indices, restricting and then taking germs is taking germs and then restricting. -/
@[reassoc]
theorem cechTotalKGerm_comp_cechTotalComplexMap {U : ι → Opens X} (h : ∀ i, (K i : Set X) ⊆ U i)
    {ι' : Type u} {K' : ι' → Compacts X} {U' : ι' → Opens X}
    (h' : ∀ i, (K' i : Set X) ⊆ U' i) (φ : FormalCoproduct.mk _ K' ⟶ FormalCoproduct.mk _ K)
    (ψ : FormalCoproduct.mk _ U' ⟶ FormalCoproduct.mk _ U) (hψ : ψ.f = φ.f) :
    P.cechTotalKGerm K U h ≫ cechTotalComplexMap P.toKPresheaf φ =
      cechTotalComplexMap P ψ ≫ P.cechTotalKGerm K' U' h' := by
  have e := congrArg (fun k ↦ HomologicalComplex₂.total.map
    (HomologicalComplex.extendMap k ComplexShape.embeddingUpNat) (ComplexShape.up ℤ))
    (P.cechKGerm_comp_cechComplexMap K h h' φ ψ hψ)
  simp only [HomologicalComplex.extendMap_comp, HomologicalComplex₂.total.map_comp] at e
  rw [cechTotalKGerm_def, cechTotalKGerm_def, cechTotalComplexMap_def, cechTotalComplexMap_def]
  exact e

/-- `cechTotalKGerm` is natural in the presheaf of complexes: for a morphism `α : P ⟶ Q`, applying
`α` and then taking germs is taking germs and then applying the induced morphism of K-presheaves
`TopCat.Presheaf.toKPresheafFunctorMap α`. -/
@[reassoc]
theorem cechTotalKGerm_naturality {Q : Presheaf (CochainComplex A ℤ) X} (α : P ⟶ Q)
    (U : ι → Opens X) (h : ∀ i, (K i : Set X) ⊆ U i) :
    (cechTotalComplexFunctor U).map α ≫ Q.cechTotalKGerm K U h =
      P.cechTotalKGerm K U h ≫ (cechTotalComplexFunctor K).map (toKPresheafFunctorMap α) := by
  have e := congrArg (fun k ↦ HomologicalComplex₂.total.map
    (HomologicalComplex.extendMap k ComplexShape.embeddingUpNat) (ComplexShape.up ℤ))
    (P.cechKGerm_naturality K α U h)
  simp only [HomologicalComplex.extendMap_comp, HomologicalComplex₂.total.map_comp] at e
  rw [cechTotalKGerm_def, cechTotalKGerm_def, cechTotalComplexFunctor_map,
    cechTotalComplexFunctor_map]
  exact e

/-- `cechTotalKGerm` commutes with shifting the coefficients: under the identifications of the total
Čech complexes of shifted presheaves with the shifted total Čech complexes
(`TauCeti.CategoryTheory.cechTotalComplexShiftIso`) and of the K-presheaf of `P[y]` with
`P.toKPresheaf[y]` (`TopCat.Presheaf.toKPresheafCompIso`), the germ map of `P[y]` is the shift of
the germ map of `P`. -/
@[reassoc]
theorem cechTotalKGerm_comp_cechTotalComplexShiftIso_hom (y : ℤ) (U : ι → Opens X)
    (h : ∀ i, (K i : Set X) ⊆ U i) :
    cechTotalKGerm (P ⋙ shiftFunctor (CochainComplex A ℤ) y) K U h ≫
        (cechTotalComplexFunctor K).map (P.toKPresheafCompIso (shiftFunctor _ y)).inv ≫
          (cechTotalComplexShiftIso K y P.toKPresheaf).hom =
      (cechTotalComplexShiftIso U y P).hom ≫ (P.cechTotalKGerm K U h)⟦y⟧' := by
  have e := P.map_cechKGerm_comp_cechComplexFunctorMapIso_hom_app K (shiftFunctor _ y) U h
  have hc : cechKGerm (P ⋙ shiftFunctor (CochainComplex A ℤ) y) K U h ≫
      (cechComplexFunctor K).map (P.toKPresheafCompIso (shiftFunctor _ y)).inv ≫
        (cechComplexFunctorMapIso K (shiftFunctor _ y)).inv.app P.toKPresheaf =
      (cechComplexFunctorMapIso U (shiftFunctor _ y)).inv.app P ≫
        ((shiftFunctor (CochainComplex A ℤ) y).mapHomologicalComplex _).map
          (P.cechKGerm K U h) := by
    rw [← cancel_epi ((cechComplexFunctorMapIso U (shiftFunctor _ y)).hom.app P),
      Iso.hom_inv_id_app_assoc, ← reassoc_of% e, Iso.hom_inv_id_app]
    exact Category.comp_id _
  rw [cechTotalKGerm_def, cechTotalKGerm_def, cechTotalComplexFunctor_map,
    cechTotalComplexShiftIso_hom, cechTotalComplexShiftIso_hom,
    ← HomologicalComplex₂.total.map_comp_assoc, ← HomologicalComplex₂.total.map_comp_assoc,
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp, Category.assoc,
    hc, HomologicalComplex.extendMap_comp, HomologicalComplex₂.total.map_comp_assoc,
    HomologicalComplex₂.totalExtendShift₂Iso_hom_naturality, Category.assoc]

end Germ

section Colimit

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {A : Type u'} [Category.{v'} A]
  [Abelian A] [HasProducts.{u} A] [HasCoproducts.{0} A] [HasColimitsOfSize.{u, u} A]
  (P : Presheaf (CochainComplex A ℤ) X) {ι : Type u} [Finite ι] (K : ι → Compacts X)
  [HasExactColimitsOfShape (OpenNhdsFamily K) A]

/-- The total germ maps, read in cohomology of degree `n`, as a cocone over the cohomologies of the
total Čech complexes of `P` for the open neighbourhoods of `K`; its point is the cohomology of the
total Čech complex of `P.toKPresheaf` for `K`. -/
abbrev homologyCechTotalNhdsCocone (n : ℤ) :=
  (HomologicalComplex.homologyFunctor A _ n).mapCocone
    (((ComplexShape.embeddingUpNat.extendFunctor (CochainComplex A ℤ)).mapCocone
      (P.cechNhdsCocone K)).totalComplex (ComplexShape.up ℤ))

omit [Finite ι] [HasExactColimitsOfShape (OpenNhdsFamily K) A] in
/-- The leg of `homologyCechTotalNhdsCocone` at an open neighbourhood `U` of `K` is the map
induced on cohomology by the total germ map. -/
theorem homologyCechTotalNhdsCocone_ι_app (n : ℤ) (U : OpenNhdsFamily K) :
    (P.homologyCechTotalNhdsCocone K n).ι.app U =
      HomologicalComplex.homologyMap (P.cechTotalKGerm K U.opens U.subset_opens) n :=
  (rfl)

omit [CompactSpace X] [T2Space X] [HasColimitsOfSize.{u, u} A] [Finite ι]
  [HasExactColimitsOfShape (OpenNhdsFamily K) A] in
/-- The transition maps of the diagram of `homologyCechTotalNhdsCocone` are the maps induced on
cohomology by the refinements of total Čech complexes of `P` to smaller open neighbourhoods. -/
private lemma totalComplex_cechNhdsDiagram_homologyMap (n : ℤ) {U V : OpenNhdsFamily K}
    (f : U ⟶ V) :
    (Functor.totalComplex (ComplexShape.up ℤ) (P.cechNhdsDiagram K ⋙
        ComplexShape.embeddingUpNat.extendFunctor (CochainComplex A ℤ)) ⋙
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).map f =
    HomologicalComplex.homologyMap
      (cechTotalComplexMap P (OpenNhdsFamily.refinement (leOfHom f))) n := by
  rw [cechTotalComplexMap_def]
  -- the transition map of the diagram is the totalized, extended refinement map by definition
  rfl

/-- **The total Čech cohomology of the K-presheaf of germs.** For a finite family `K` of compact
sets, the cohomology of the total Čech complex of `P.toKPresheaf` for `K` is the colimit of the
cohomologies of the total Čech complexes of `P` for the open neighbourhoods of `K`, with the maps
induced by the total germ maps `cechTotalKGerm` as insertions: Čech double complexes, their
totalizations and cohomology all commute with these filtered colimits. -/
def isColimitHomologyCechTotalNhdsCocone (n : ℤ) :
    IsColimit (P.homologyCechTotalNhdsCocone K n) :=
  isColimitOfPreserves _
    ((isColimitOfPreserves _ (P.isColimitCechNhdsCocone K)).totalComplex (ComplexShape.up ℤ))

end Colimit

section Comparison

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {A : Type u'} [Category.{v'} A]
  [Abelian A] [HasProducts.{u} A] [HasCoproducts.{0} A] [HasColimitsOfSize.{u, u} A]
  [AB5OfSize.{u, u} A] (P : Presheaf (CochainComplex A ℤ) X) (n : ℤ)

/-- The map from the total Čech cohomology of `P.toKPresheaf` for a finite compact cover `K` to the
Čech hypercohomology of `P`, through the total Čech cohomologies of the open neighbourhoods of
`K`. -/
private def toCechHyper (K : FiniteCompactCover X) :
    ((cechTotalComplexFunctor K.compacts).obj P.toKPresheaf).homology n ⟶
      (cechHypercohomology X A n).obj P :=
  (P.isColimitHomologyCechTotalNhdsCocone K.compacts n).desc
    { pt := _
      ι :=
        { app U := (toCechHypercohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P
          naturality _ _ f :=
            (congrArg (· ≫ _) (P.totalComplex_cechNhdsDiagram_homologyMap K.compacts n f)).trans <|
              (homologyMap_cechTotalComplexMap_comp_toCechHypercohomology_app A n _ _ _ P).trans
                (Category.comp_id _).symm } }

/-- `toCechHyper` restricts to the map from the total Čech cohomology of each open neighbourhood
of `K`. -/
private lemma homologyMap_cechTotalKGerm_comp_toCechHyper (K : FiniteCompactCover X)
    (U : OpenNhdsFamily K.compacts) :
    HomologicalComplex.homologyMap (P.cechTotalKGerm K.compacts U.opens U.subset_opens) n ≫
        P.toCechHyper n K =
      (toCechHypercohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P :=
  (P.isColimitHomologyCechTotalNhdsCocone K.compacts n).fac _ U

/-- Two maps out of the total Čech cohomology of `P.toKPresheaf` for a finite compact cover `K`
agree if they agree after taking germs from every open neighbourhood of `K`. -/
private lemma homologyCechTotalKGerm_hom_ext (K : FiniteCompactCover X) {Y : A}
    {f g : ((cechTotalComplexFunctor K.compacts).obj P.toKPresheaf).homology n ⟶ Y}
    (h : ∀ U : OpenNhdsFamily K.compacts,
      HomologicalComplex.homologyMap (P.cechTotalKGerm K.compacts U.opens U.subset_opens) n ≫ f =
        HomologicalComplex.homologyMap (P.cechTotalKGerm K.compacts U.opens U.subset_opens) n ≫ g) :
    f = g :=
  (P.isColimitHomologyCechTotalNhdsCocone K.compacts n).hom_ext h

/-- The structure map of the compact-cover Čech hypercohomology at a finite compact cover, at
`P.toKPresheaf`. -/
private abbrev ιcH (K : FiniteCompactCover X) :
    ((cechTotalComplexFunctor K.compacts).obj P.toKPresheaf).homology n ⟶
      (compactCoverCechHypercohomology X A n).obj P.toKPresheaf :=
  (cechHypercohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n K).app
    P.toKPresheaf

/-- The maps `toCechHyper` are compatible with refinements of finite compact covers. -/
private lemma homologyMap_cechTotalComplexMap_comp_toCechHyper ⦃K K' : FiniteCompactCover X⦄
    (_ : K ≤ K') (φ : K'.toFormalCoproduct ⟶ K.toFormalCoproduct) :
    HomologicalComplex.homologyMap (cechTotalComplexMap P.toKPresheaf φ) n ≫
        P.toCechHyper n K' = P.toCechHyper n K := by
  refine P.homologyCechTotalKGerm_hom_ext n K fun U ↦ ?_
  -- the neighbourhood of `K'` given by the members of `U` along the refinement `φ`
  let U' : OpenNhdsFamily K'.compacts :=
    ⟨fun j ↦ U.opens (φ.f j), fun j x hx ↦ U.subset_opens _ (leOfHom (φ.φ j) hx)⟩
  let ψ : FormalCoproduct.mk _ U'.opens ⟶ FormalCoproduct.mk _ U.opens := ⟨φ.f, fun _ ↦ 𝟙 _⟩
  have e := P.cechTotalKGerm_comp_cechTotalComplexMap K.compacts U.subset_opens U'.subset_opens
    φ ψ rfl
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, e,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    P.homologyMap_cechTotalKGerm_comp_toCechHyper n K' U',
    P.homologyMap_cechTotalKGerm_comp_toCechHyper n K U]
  exact homologyMap_cechTotalComplexMap_comp_toCechHypercohomology_app A n ψ _ _ P

/-- The comparison map from compact-cover to open-cover Čech hypercohomology: its restriction to
the total Čech cohomology of a finite compact cover `K` is the colimit, over the open
neighbourhoods `U` of `K`, of the maps from the total Čech cohomologies of the open covers `U`. -/
private def compactCoverCechHypercohomologyToCechHypercohomology :
    (compactCoverCechHypercohomology X A n).obj P.toKPresheaf ⟶
      (cechHypercohomology X A n).obj P :=
  cechHypercohomologyDesc _ _ n (fun K ↦ P.toCechHyper n K)
    (P.homologyMap_cechTotalComplexMap_comp_toCechHyper n)

/-- On the total Čech cohomology of an open neighbourhood `U` of a finite compact cover `K`,
taking germs along `K` and then the comparison map is the map to the open-cover Čech
hypercohomology. -/
private theorem homologyMap_cechTotalKGerm_comp_toCechHypercohomology
    (K : FiniteCompactCover X) (U : OpenNhdsFamily K.compacts) :
    HomologicalComplex.homologyMap (P.cechTotalKGerm K.compacts U.opens U.subset_opens) n ≫
        P.ιcH n K ≫ P.compactCoverCechHypercohomologyToCechHypercohomology n =
      (toCechHypercohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P :=
  (_ ≫= cechHypercohomologyι_app_cechHypercohomologyDesc FiniteCompactCover.toFormalCoproduct
    (fun _ _ h ↦ h) n (fun K ↦ P.toCechHyper n K)
    (P.homologyMap_cechTotalComplexMap_comp_toCechHyper n) K).trans
      (P.homologyMap_cechTotalKGerm_comp_toCechHyper n K U)

/-- Germs along a finite compact cover `K` of sections over an open neighbourhood `U`, followed by
the structure map of the compact-cover Čech hypercohomology. -/
private abbrev germιH (K : FiniteCompactCover X) (U : OpenNhdsFamily K.compacts) :
    ((cechTotalComplexFunctor U.opens).obj P).homology n ⟶
      (compactCoverCechHypercohomology X A n).obj P.toKPresheaf :=
  HomologicalComplex.homologyMap (P.cechTotalKGerm K.compacts U.opens U.subset_opens) n ≫
    P.ιcH n K

omit [AB5OfSize.{u, u} A] in
/-- `germιH` is compatible with a refinement `φ` of finite compact covers and a refinement `ψ` of
their open neighbourhoods whose total germ maps commute with them. -/
private lemma homologyMap_cechTotalComplexMap_comp_germιH {K K' : FiniteCompactCover X}
    (φ : K'.toFormalCoproduct ⟶ K.toFormalCoproduct) (U : OpenNhdsFamily K.compacts)
    (U' : OpenNhdsFamily K'.compacts)
    (ψ : FormalCoproduct.mk _ U'.opens ⟶ FormalCoproduct.mk _ U.opens)
    (e : P.cechTotalKGerm K.compacts U.opens U.subset_opens ≫
        cechTotalComplexMap P.toKPresheaf φ =
      cechTotalComplexMap P ψ ≫ P.cechTotalKGerm K'.compacts U'.opens U'.subset_opens) :
    HomologicalComplex.homologyMap (cechTotalComplexMap P ψ) n ≫ P.germιH n K' U' =
      P.germιH n K U := by
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, ← e,
    HomologicalComplex.homologyMap_comp, Category.assoc]
  exact _ ≫= homologyMap_cechTotalComplexMap_comp_cechHypercohomologyι_app
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n ⟨φ⟩ φ P.toKPresheaf

omit [AB5OfSize.{u, u} A] in
/-- `germιH` does not change when the compact cover is enlarged inside the open neighbourhood. -/
private lemma germιH_eq_of_le (K : FiniteCompactCover X) (L : ULift.{u} (Fin K.n) → Compacts X)
    (hKL : ∀ i, K.compacts i ≤ L i) (hL : ⋃ i, (L i : Set X) = Set.univ)
    (U : OpenNhdsFamily K.compacts) (hLU : ∀ i, (L i : Set X) ⊆ U.opens i) :
    P.germιH n K U = P.germιH n ⟨K.n, L, hL⟩ ⟨U.opens, hLU⟩ := by
  let φ : K.toFormalCoproduct ⟶ FiniteCompactCover.toFormalCoproduct ⟨K.n, L, hL⟩ :=
    ⟨id, fun i ↦ homOfLE (hKL i)⟩
  have h := P.homologyMap_cechTotalComplexMap_comp_germιH n φ ⟨U.opens, hLU⟩ U (𝟙 _)
    (P.cechTotalKGerm_comp_cechTotalComplexMap L hLU U.subset_opens φ (𝟙 _) rfl)
  rw [cechTotalComplexMap_id, HomologicalComplex.homologyMap_id, Category.id_comp] at h
  exact h

omit [AB5OfSize.{u, u} A] in
/-- `germιH` does not depend on the compact cover inside a given open cover. -/
private lemma germιH_shrink (K : FiniteCompactCover X) (U : OpenNhdsFamily K.compacts) :
    P.germιH n (FiniteOpenCover.shrink ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩)
      (FiniteOpenCover.shrinkNhds ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩) =
        P.germιH n K U := by
  let W : FiniteOpenCover X := ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩
  obtain ⟨L, hKL, hSL, hL, hLU⟩ :=
    OpenNhdsFamily.exists_compacts_ge_iUnion_eq_univ_subset_opens K U
  exact (P.germιH_eq_of_le n W.shrink L hSL hL W.shrinkNhds hLU).trans
    (P.germιH_eq_of_le n K L hKL hL U hLU).symm

omit [AB5OfSize.{u, u} A] in
/-- The maps `germιH` at the shrinkings are compatible with refinements of finite open covers. -/
private lemma homologyMap_cechTotalComplexMap_comp_germιH_shrink ⦃W W' : FiniteOpenCover X⦄
    (_ : W ≤ W') (φ : W'.toFormalCoproduct ⟶ W.toFormalCoproduct) :
    HomologicalComplex.homologyMap (cechTotalComplexMap P φ) n ≫
        P.germιH n W'.shrink W'.shrinkNhds = P.germιH n W.shrink W.shrinkNhds := by
  obtain ⟨L, hSL, hL, hLW, hL'⟩ := W.exists_compacts_shrink_le φ
  rw [P.germιH_eq_of_le n W.shrink L hSL hL W.shrinkNhds hLW]
  let ψ : W'.shrink.toFormalCoproduct ⟶ FiniteCompactCover.toFormalCoproduct ⟨W.shrink.n, L, hL⟩ :=
    ⟨φ.f, fun j ↦ homOfLE (hL' j)⟩
  exact P.homologyMap_cechTotalComplexMap_comp_germιH n ψ ⟨W.opens, hLW⟩ W'.shrinkNhds φ
    (P.cechTotalKGerm_comp_cechTotalComplexMap L hLW W'.shrinkNhds.subset_opens ψ φ rfl)

/-- The comparison map from the open-cover Čech hypercohomology, computed by finite open covers,
to the compact-cover Čech hypercohomology: on a finite open cover it takes germs along a
shrinking. -/
private noncomputable def fromCechHyperFinite :
    (TauCeti.CategoryTheory.cechHypercohomology A FiniteOpenCover.toFormalCoproduct
      (fun _ _ h ↦ h) n).obj P ⟶ (compactCoverCechHypercohomology X A n).obj P.toKPresheaf :=
  cechHypercohomologyDesc _ _ n (fun W ↦ P.germιH n W.shrink W.shrinkNhds)
    (P.homologyMap_cechTotalComplexMap_comp_germιH_shrink n)

omit [AB5OfSize.{u, u} A] in
/-- `fromCechHyperFinite` restricts to `germιH` at the shrinking of each finite open cover. -/
private lemma ιf_comp_fromCechHyperFinite (W : FiniteOpenCover X) :
    (cechHypercohomologyι FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n W).app P ≫
      P.fromCechHyperFinite n = P.germιH n W.shrink W.shrinkNhds := by
  unfold fromCechHyperFinite
  exact cechHypercohomologyι_app_cechHypercohomologyDesc FiniteOpenCover.toFormalCoproduct
    (fun _ _ h ↦ h) n (fun W ↦ P.germιH n W.shrink W.shrinkNhds)
    (P.homologyMap_cechTotalComplexMap_comp_germιH_shrink n) W

/-- **The compact-cover Čech hypercohomology of the K-presheaf of germs is the Čech
hypercohomology** (Pardon, Lemma A.4.11, for complexes). On a compact Hausdorff space `X`, for a
presheaf `P` of cochain complexes with values in an abelian category with exact filtered colimits,
the Čech hypercohomology of the K-presheaf of complexes `P.toKPresheaf` for finite compact covers is
canonically isomorphic to the Čech hypercohomology of `P` for open covers, in every degree. On the
total Čech cohomology of an open neighbourhood `U` of a finite compact cover `K`, the isomorphism
identifies taking germs along `K` with the map to the open-cover Čech hypercohomology
(`TopCat.Presheaf.homologyMap_cechTotalKGerm_comp_compactCoverCechHypercohomologyIso_hom`). -/
noncomputable def compactCoverCechHypercohomologyIso :
    (compactCoverCechHypercohomology X A n).obj P.toKPresheaf ≅
      (cechHypercohomology X A n).obj P where
  hom := P.compactCoverCechHypercohomologyToCechHypercohomology n
  inv := (finiteCechHypercohomologyIso X A n).inv.app P ≫ P.fromCechHyperFinite n
  hom_inv_id := by
    refine cechHypercohomology_obj_hom_ext fun K ↦ P.homologyCechTotalKGerm_hom_ext n K fun U ↦ ?_
    let W : FiniteOpenCover X := ⟨K.n, U.opens, U.isOpenCover K.iUnion_eq_univ⟩
    -- the inverse of `finiteCechHypercohomologyIso` at the finite open cover `W`, by the identity
    -- refinement
    have h := NatTrans.congr_app (toCechHypercohomology_comp_finiteCechHypercohomologyIso_inv X A n
      W.opens W.isOpenCover W (𝟙 _)) P
    rw [cechTotalComplexHomologyMap_id, Category.id_comp, NatTrans.comp_app] at h
    rw [Category.comp_id,
      reassoc_of% (P.homologyMap_cechTotalKGerm_comp_toCechHypercohomology n K U), reassoc_of% h,
      P.ιf_comp_fromCechHyperFinite n W, P.germιH_shrink n K U]
  inv_hom_id := by
    suffices h : P.fromCechHyperFinite n ≫
        P.compactCoverCechHypercohomologyToCechHypercohomology n =
          (finiteCechHypercohomologyIso X A n).hom.app P by
      rw [Category.assoc, h, Iso.inv_hom_id_app]
    refine cechHypercohomology_obj_hom_ext fun W ↦ ?_
    have h₁ := P.homologyMap_cechTotalKGerm_comp_toCechHypercohomology n W.shrink W.shrinkNhds
    have h₂ := NatTrans.congr_app
      (cechHypercohomologyι_comp_finiteCechHypercohomologyIso_hom X A n W) P
    rw [NatTrans.comp_app] at h₂
    rw [h₂, ← Category.assoc, P.ιf_comp_fromCechHyperFinite n W]
    exact (Category.assoc _ _ _).trans h₁

/-- The isomorphism `compactCoverCechHypercohomologyIso` on the total Čech cohomology of an open
neighbourhood `U` of a finite compact cover `K`: taking germs along `K`, then the structure map of
the compact-cover Čech hypercohomology and the isomorphism, is the map to the open-cover Čech
hypercohomology. -/
@[reassoc]
theorem homologyMap_cechTotalKGerm_comp_compactCoverCechHypercohomologyIso_hom
    (K : FiniteCompactCover X) (U : OpenNhdsFamily K.compacts) :
    HomologicalComplex.homologyMap (P.cechTotalKGerm K.compacts U.opens U.subset_opens) n ≫
        (cechHypercohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n K).app
          P.toKPresheaf ≫ (P.compactCoverCechHypercohomologyIso n).hom =
      (toCechHypercohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P :=
  P.homologyMap_cechTotalKGerm_comp_toCechHypercohomology n K U

/-- The inverse of `compactCoverCechHypercohomologyIso` sends the image of the total Čech
cohomology of an open neighbourhood `U` of a finite compact cover `K` to the classes of the germs
along `K`. -/
@[reassoc]
theorem toCechHypercohomology_comp_compactCoverCechHypercohomologyIso_inv
    (K : FiniteCompactCover X) (U : OpenNhdsFamily K.compacts) :
    (toCechHypercohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app P ≫
        (P.compactCoverCechHypercohomologyIso n).inv =
      HomologicalComplex.homologyMap (P.cechTotalKGerm K.compacts U.opens U.subset_opens) n ≫
        (cechHypercohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n K).app
          P.toKPresheaf :=
  (Iso.comp_inv_eq _).2 <|
    (P.homologyMap_cechTotalKGerm_comp_compactCoverCechHypercohomologyIso_hom n K U).symm.trans
      (Category.assoc _ _ _).symm

/-- **Naturality of Lemma A.4.11 for complexes.** The isomorphism
`compactCoverCechHypercohomologyIso` is natural in the presheaf of complexes: a morphism
`α : P ⟶ Q` acts on the compact-cover Čech hypercohomology through the induced morphism of
K-presheaves `TopCat.Presheaf.toKPresheafFunctorMap α` as it acts on the open-cover Čech
hypercohomology. -/
@[reassoc]
theorem compactCoverCechHypercohomologyIso_hom_naturality {Q : Presheaf (CochainComplex A ℤ) X}
    (α : P ⟶ Q) :
    (compactCoverCechHypercohomology X A n).map (toKPresheafFunctorMap α) ≫
        (Q.compactCoverCechHypercohomologyIso n).hom =
      (P.compactCoverCechHypercohomologyIso n).hom ≫ (cechHypercohomology X A n).map α := by
  refine cechHypercohomology_obj_hom_ext fun K ↦ P.homologyCechTotalKGerm_hom_ext n K fun U ↦ ?_
  have hι := (cechHypercohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n
    K).naturality (toKPresheafFunctorMap α)
  have hU := (toCechHypercohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).naturality α
  -- the structure maps compose with the homology of the germ maps only after unfolding the
  -- diagrams, so the composites are reassociated as terms
  calc _ = HomologicalComplex.homologyMap (P.cechTotalKGerm K.compacts U.opens U.subset_opens) n ≫
        HomologicalComplex.homologyMap
          ((cechTotalComplexFunctor K.compacts).map (toKPresheafFunctorMap α)) n ≫
          (cechHypercohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n K).app
            Q.toKPresheaf ≫ (Q.compactCoverCechHypercohomologyIso n).hom :=
        _ ≫= ((Category.assoc _ _ _).symm.trans ((hι.symm =≫ _).trans (Category.assoc _ _ _)))
    _ = HomologicalComplex.homologyMap ((cechTotalComplexFunctor U.opens).map α) n ≫
        (toCechHypercohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app Q := by
      rw [← HomologicalComplex.homologyMap_comp_assoc, ← cechTotalKGerm_naturality,
        HomologicalComplex.homologyMap_comp_assoc,
        homologyMap_cechTotalKGerm_comp_compactCoverCechHypercohomologyIso_hom]
    _ = _ := hU.trans <|
        (P.homologyMap_cechTotalKGerm_comp_compactCoverCechHypercohomologyIso_hom n K U).symm
          =≫ _ |>.trans <| (Category.assoc _ _ _).trans (_ ≫= Category.assoc _ _ _)

/-- **Lemma A.4.11 for complexes is compatible with shifts.** For `y + n = n'`, the comparison
isomorphism for the shifted presheaf `P[y]` in degree `n`, followed by the identification of the
open-cover Čech hypercohomology of `P[y]` in degree `n` with that of `P` in degree `n'`
(`TauCeti.CategoryTheory.cechHypercohomologyShiftIso`), is the identification of the K-presheaf of
`P[y]` with `P.toKPresheaf[y]` (`TopCat.Presheaf.toKPresheafCompIso`), followed by the same shift
identification for compact covers and the comparison isomorphism for `P` in degree `n'`. -/
@[reassoc]
theorem compactCoverCechHypercohomologyIso_hom_comp_cechHypercohomologyShiftIso_hom
    (y n' : ℤ) (h : y + n = n') :
    (compactCoverCechHypercohomologyIso (P ⋙ shiftFunctor (CochainComplex A ℤ) y) n).hom ≫
        (cechHypercohomologyShiftIso PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) y n n' h
          P).hom =
      (compactCoverCechHypercohomology X A n).map (P.toKPresheafCompIso (shiftFunctor _ y)).inv ≫
        (cechHypercohomologyShiftIso FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) y n n' h
          P.toKPresheaf).hom ≫ (P.compactCoverCechHypercohomologyIso n').hom := by
  refine cechHypercohomology_obj_hom_ext fun K ↦
    homologyCechTotalKGerm_hom_ext (P ⋙ shiftFunctor (CochainComplex A ℤ) y) n K fun U ↦ ?_
  have hι := (cechHypercohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n
    K).naturality (P.toKPresheafCompIso (shiftFunctor _ y)).inv
  have hU := toCechHypercohomology_app_comp_cechHypercohomologyShiftIso_hom
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) y n n' h (FormalCoproduct.mk _ U.opens)
    (PointOpenCover.exists_refinement U.opens (U.isOpenCover K.iUnion_eq_univ)) P
  have hK := cechTotalKGerm_comp_cechTotalComplexShiftIso_hom P K.compacts y U.opens
    U.subset_opens
  have hs := cechHypercohomologyι_app_cechHypercohomologyShiftIso_hom_assoc
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) y n n' h P.toKPresheaf K
    (P.compactCoverCechHypercohomologyIso n').hom
  -- the structure maps compose with the homology of the germ maps only after unfolding the
  -- diagrams, so the composites are reassociated as terms
  calc _ = (toCechHypercohomology A n U.opens (U.isOpenCover K.iUnion_eq_univ)).app
          (P ⋙ shiftFunctor (CochainComplex A ℤ) y) ≫
        (cechHypercohomologyShiftIso PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) y n n' h
          P).hom :=
        homologyMap_cechTotalKGerm_comp_compactCoverCechHypercohomologyIso_hom_assoc
          (P ⋙ shiftFunctor (CochainComplex A ℤ) y) n K U _
    _ = HomologicalComplex.homologyMap (cechTotalComplexShiftIso U.opens y P).hom n ≫
        ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso y n n' h).hom.app
          ((cechTotalComplexFunctor U.opens).obj P) ≫
        HomologicalComplex.homologyMap (P.cechTotalKGerm K.compacts U.opens U.subset_opens) n' ≫
        (cechHypercohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n' K).app
          P.toKPresheaf ≫ (P.compactCoverCechHypercohomologyIso n').hom := by
      rw [homologyMap_cechTotalKGerm_comp_compactCoverCechHypercohomologyIso_hom,
        toCechHypercohomology_def, toCechHypercohomology_def]
      exact hU
    _ = HomologicalComplex.homologyMap
          (cechTotalKGerm (P ⋙ shiftFunctor (CochainComplex A ℤ) y) K.compacts U.opens
            U.subset_opens) n ≫
        HomologicalComplex.homologyMap ((cechTotalComplexFunctor K.compacts).map
          (P.toKPresheafCompIso (shiftFunctor _ y)).inv) n ≫
        HomologicalComplex.homologyMap (cechTotalComplexShiftIso K.compacts y P.toKPresheaf).hom n ≫
        ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso y n n' h).hom.app
          ((cechTotalComplexFunctor K.compacts).obj P.toKPresheaf) ≫
        (cechHypercohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n' K).app
          P.toKPresheaf ≫ (P.compactCoverCechHypercohomologyIso n').hom := by
      rw [← CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app_assoc,
        ← HomologicalComplex.homologyMap_comp_assoc, ← hK,
        HomologicalComplex.homologyMap_comp_assoc, HomologicalComplex.homologyMap_comp_assoc]
    _ = _ := _ ≫= ((_ ≫= hs.symm).trans <| (Category.assoc _ _ _).symm.trans <|
        (hι =≫ _).trans (Category.assoc _ _ _))

end Comparison

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] (A : Type u') [Category.{v'} A]
  [Abelian A] [HasProducts.{u} A] [HasCoproducts.{0} A] [HasColimitsOfSize.{u, u} A]
  [AB5OfSize.{u, u} A] (n : ℤ)

/-- **Lemma A.4.11 for complexes, as a natural isomorphism.** On a compact Hausdorff space `X`,
taking the K-presheaf of germs and then compact-cover Čech hypercohomology is naturally isomorphic
to open-cover Čech hypercohomology, as functors on presheaves of cochain complexes with values in
an abelian category with exact filtered colimits. Its components are
`TopCat.Presheaf.compactCoverCechHypercohomologyIso`. -/
noncomputable def compactCoverCechHypercohomologyNatIso :
    toKPresheafFunctor (A := CochainComplex A ℤ) (X := X) ⋙ compactCoverCechHypercohomology X A n ≅
      cechHypercohomology X A n :=
  NatIso.ofComponents (fun P ↦ P.compactCoverCechHypercohomologyIso n)
    fun α ↦ compactCoverCechHypercohomologyIso_hom_naturality _ n α

/-- The components of `compactCoverCechHypercohomologyNatIso` are the isomorphisms
`compactCoverCechHypercohomologyIso`. -/
@[simp]
theorem compactCoverCechHypercohomologyNatIso_hom_app (P : Presheaf (CochainComplex A ℤ) X) :
    (compactCoverCechHypercohomologyNatIso A n).hom.app P =
      (P.compactCoverCechHypercohomologyIso n).hom :=
  (rfl)

/-- The inverse components of `compactCoverCechHypercohomologyNatIso` are the inverses of
`compactCoverCechHypercohomologyIso`. -/
@[simp]
theorem compactCoverCechHypercohomologyNatIso_inv_app (P : Presheaf (CochainComplex A ℤ) X) :
    (compactCoverCechHypercohomologyNatIso A n).inv.app P =
      (P.compactCoverCechHypercohomologyIso n).inv :=
  (rfl)

end TopCat.Presheaf
