/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.BoundedBelow
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.QuasiIso
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Shift
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Cone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Global sections compute compact-cover Čech hypercohomology

Let `F` be a K-presheaf of cochain complexes of modules on a compact Hausdorff space `X`
(`TopCat.KPresheaf`), whose terms vanish below a common degree, and which satisfies the first two
homotopy K-sheaf axioms of Pardon (Definition A.2.5): `F(∅)` is acyclic, and for compact sets
`K₂`, `K₃` the Mayer–Vietoris map `cone (F(K₂ ∪ K₃) ⟶ F(K₂) ⊞ F(K₃)) ⟶ F(K₂ ∩ K₃)`
(`TopCat.KPresheaf.mayerVietorisDesc`) is a quasi-isomorphism. This file proves Pardon's
Proposition A.4.14 for the compact-cover Čech hypercohomology
`TauCeti.Topology.compactCoverCechHypercohomology` (Pardon, Definition A.4.10): the cohomology of
the global sections `F(X)` is the Čech hypercohomology of `F`
(`TopCat.KPresheaf.isIso_compactCoverCechHypercohomologyAugmentation`). This is how the cohomology
of the global sections of a pure homotopy K-sheaf, such as the virtual cochain complex of an
implicit atlas, is identified with Čech cohomology.

The heart is the statement for one finite compact cover `W`: the augmentation
`F(X) ⟶ Tot Č(W, F)` into the total Čech complex
(`TauCeti.CategoryTheory.cechTotalComplexAugmentation`) is a quasi-isomorphism
(`TopCat.KPresheaf.quasiIso_cechTotalComplexAugmentation_of_iUnion_eq_univ`). It is proved for the
restrictions `F(Y ∩ -)` (`TopCat.KPresheaf.restrictInf`) to every compact set `Y` contained in the
union of a finite set `s` of members, by induction on `s`
(`TopCat.KPresheaf.quasiIso_cechTotalComplexAugmentation_restrictInf_of_le_finsetSup`).

* If `Y` lies in a single member, the augmented Čech complex of `F(Y ∩ -)` is acyclic in each
  degree whatever `F` is, since the family contains `Y` up to restriction
  (`TauCeti.CategoryTheory.quasiIso_cechTotalComplexAugmentation_prod_of_hom`).
* If `Y ⊆ W i ∪ L`, with `L` the union of the members of `s`, the restrictions to `Y ∩ W i` and
  `Y ∩ L` form a bicartesian square at every compact set, so the Mayer–Vietoris maps of `F` form a
  morphism of K-presheaves from the mapping cone of `F(Y ∩ -) ⟶ F(Y ∩ W i ∩ -) ⊞ F(Y ∩ L ∩ -)` to
  `F(Y ∩ W i ∩ L ∩ -)`, a quasi-isomorphism at every compact set. Total Čech complexes of
  bounded-below complexes preserve such quasi-isomorphisms
  (`TauCeti.CategoryTheory.quasiIso_cechTotalComplexFunctor_map`), so the augmentation of the
  mapping cone is a quasi-isomorphism. The split sequences `Q ⟶ Q ⊞ Q' ⟶ Q'` and
  `G ⟶ cone τ ⟶ F[1]` are short exact on every compact set, hence after totalization
  (`TauCeti.CategoryTheory.shortExact_map_cechTotalComplexFunctor`), and two out of three for
  morphisms of short exact sequences of complexes passes the statement to `F(Y ∩ -)[1]`, and
  through the compatibility of the augmentation with shifts
  (`TauCeti.CategoryTheory.cechTotalComplexAugmentation_comp_cechTotalComplexShiftIso_hom`) to
  `F(Y ∩ -)`.

The colimit over finite compact covers then has isomorphic transition maps, so the structure map of
every cover is an isomorphism.

## Main results

* `TopCat.KPresheaf.quasiIso_cechTotalComplexAugmentation_of_iUnion_eq_univ`: the augmentation of
  the total Čech complex of a finite compact cover is a quasi-isomorphism.
* `TopCat.KPresheaf.compactCoverCechHypercohomologyAugmentation`: the map from the cohomology of
  `F(X)` to compact-cover Čech hypercohomology.
* `TopCat.KPresheaf.isIso_compactCoverCechHypercohomologyAugmentation`: it is an isomorphism
  (Pardon, Proposition A.4.14).
* `TopCat.KPresheaf.quasiIso_cechTotalComplexAugmentation_restrictInf_of_le_sup`: the
  Mayer–Vietoris step of the induction, for a compact set `Y ⊆ V₀ ∪ V₁`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A,
  Definitions A.2.5 and A.4.10 and Proposition A.4.14.
* The Stacks Project, Cohomology of Sheaves, §20.25, for total Čech complexes of complexes of
  presheaves.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open TauCeti.CategoryTheory TauCeti.Topology

universe u

namespace TopCat.KPresheaf

variable {X : TopCat.{u}} [T2Space X] {R : Type u} [Ring R]

/-! ### The Mayer–Vietoris sequence of restrictions -/

omit [T2Space X] in
/-- Two composites of restriction maps of a K-presheaf with the same source and target agree. -/
private theorem map_comp_map_eq {A : Type*} [Category* A] (F : KPresheaf A X)
    {K₁ K₂ K₂' K₃ : (Compacts X)ᵒᵖ} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) (f' : K₁ ⟶ K₂')
    (g' : K₂' ⟶ K₃) : F.map f ≫ F.map g = F.map f' ≫ F.map g' := by
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

variable (F : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X)

section MayerVietoris

variable (Y V₀ V₁ : Compacts X)

/-- The restrictions `F(M ∩ K) ⟶ F(M' ∩ K)` for `M' ⊆ M`, as a morphism of K-presheaves. -/
private def restrictInfMap {M M' : Compacts X} (h : M' ≤ M) :
    F.restrictInf M ⟶ F.restrictInf M' where
  app K := F.map (opHomOfLE (inf_le_inf_right K.unop h))
  naturality K K' f := by
    simp only [restrictInf_map]
    exact map_comp_map_eq F _ _ _ _

/-- The K-presheaf `K ↦ F(Y ∩ V₀ ∩ K) ⊞ F(Y ∩ V₁ ∩ K)`. -/
private def restrictInfBiprod : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X where
  obj K := (F.restrictInf (Y ⊓ V₀)).obj K ⊞ (F.restrictInf (Y ⊓ V₁)).obj K
  map f := biprod.map ((F.restrictInf (Y ⊓ V₀)).map f) ((F.restrictInf (Y ⊓ V₁)).map f)
  map_id K := by
    apply biprod.hom_ext
    · rw [biprod.map_fst, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    · rw [biprod.map_snd, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply biprod.hom_ext
    · rw [biprod.map_fst, Category.assoc, biprod.map_fst, biprod.map_fst_assoc,
        CategoryTheory.Functor.map_comp]
    · rw [biprod.map_snd, Category.assoc, biprod.map_snd, biprod.map_snd_assoc,
        CategoryTheory.Functor.map_comp]

/-- The restrictions `F(Y ∩ K) ⟶ F(Y ∩ V₀ ∩ K) ⊞ F(Y ∩ V₁ ∩ K)`. -/
private def restrictInfToBiprod : F.restrictInf Y ⟶ restrictInfBiprod F Y V₀ V₁ where
  app K := biprod.lift ((restrictInfMap F (inf_le_left : Y ⊓ V₀ ≤ Y)).app K)
    ((restrictInfMap F (inf_le_left : Y ⊓ V₁ ≤ Y)).app K)
  naturality K K' f := by
    dsimp only [restrictInfBiprod]
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
        NatTrans.naturality]
    · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        NatTrans.naturality]

variable {Y V₀ V₁}

/-- If `Y ⊆ V₀ ∪ V₁`, the intersections of `Y ∩ K` with `V₀` and `V₁` form a bicartesian square
of compact sets. -/
private theorem bicartSq_restrictInf (hY : Y ≤ V₀ ⊔ V₁) (K : Compacts X) :
    Lattice.BicartSq (Y ⊓ V₀ ⊓ V₁ ⊓ K) (Y ⊓ V₀ ⊓ K) (Y ⊓ V₁ ⊓ K) (Y ⊓ K) where
  sup_eq := by rw [← inf_sup_right, ← inf_sup_left, inf_eq_left.2 hY]
  inf_eq := by
    apply Compacts.ext
    ext x
    simp only [Compacts.coe_inf, Set.mem_inter_iff]
    tauto

/-- The Mayer–Vietoris maps of `F` for two bicartesian squares commute with the restrictions from
the first square to the second. -/
private theorem mappingConeMap_comp_mayerVietorisDesc_of_le {K₁ K₂ K₃ K₄ L₁ L₂ L₃ L₄ : Compacts X}
    (h : Lattice.BicartSq K₁ K₂ K₃ K₄) (h' : Lattice.BicartSq L₁ L₂ L₃ L₄) (h₁ : L₁ ≤ K₁)
    (h₂ : L₂ ≤ K₂) (h₃ : L₃ ≤ K₃) (h₄ : L₄ ≤ K₄) :
    CochainComplex.mappingCone.map
      (biprod.lift (F.map (opHomOfLE h.le₂₄)) (F.map (opHomOfLE h.le₃₄)))
      (biprod.lift (F.map (opHomOfLE h'.le₂₄)) (F.map (opHomOfLE h'.le₃₄)))
      (F.map (opHomOfLE h₄)) (biprod.map (F.map (opHomOfLE h₂)) (F.map (opHomOfLE h₃)))
      (by apply biprod.hom_ext <;> simpa using map_comp_map_eq F _ _ _ _) ≫
        F.mayerVietorisDesc h' =
      F.mayerVietorisDesc h ≫ F.map (opHomOfLE h₁) := by
  have hdesc : biprod.map (F.map (opHomOfLE h₂)) (F.map (opHomOfLE h₃)) ≫
      biprod.desc (F.map (opHomOfLE h'.le₁₂)) (-F.map (opHomOfLE h'.le₁₃)) =
      biprod.desc (F.map (opHomOfLE h.le₁₂)) (-F.map (opHomOfLE h.le₁₃)) ≫
        F.map (opHomOfLE h₁) := by
    apply biprod.hom_ext'
    · simpa using map_comp_map_eq F _ _ _ _
    · simpa using congrArg Neg.neg (map_comp_map_eq F _ _ _ _)
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl
  · simp
  · simpa using HomologicalComplex.congr_hom hdesc n

/-- The Mayer–Vietoris maps of `F` for the squares of `Y ∩ K ∩ V₀` and `Y ∩ K ∩ V₁`, as a morphism
from the mapping cone of `F(Y ∩ -) ⟶ F(Y ∩ V₀ ∩ -) ⊞ F(Y ∩ V₁ ∩ -)` to `F(Y ∩ V₀ ∩ V₁ ∩ -)`. -/
private def mayerVietorisRestrictInf (hY : Y ≤ V₀ ⊔ V₁) :
    NatTrans.mappingConeFunctor (restrictInfToBiprod F Y V₀ V₁) ⟶
      F.restrictInf (Y ⊓ V₀ ⊓ V₁) where
  app K := F.mayerVietorisDesc (bicartSq_restrictInf hY K.unop)
  naturality K K' _ :=
    mappingConeMap_comp_mayerVietorisDesc_of_le F (bicartSq_restrictInf hY K.unop)
      (bicartSq_restrictInf hY K'.unop) _ _ _ _

private theorem mayerVietorisRestrictInf_app (hY : Y ≤ V₀ ⊔ V₁) (K : (Compacts X)ᵒᵖ) :
    (mayerVietorisRestrictInf F hY).app K = F.mayerVietorisDesc (bicartSq_restrictInf hY K.unop) :=
  (rfl)

variable (Y V₀ V₁) in
/-- The split short exact sequence `F(Y ∩ V₀ ∩ -) ⟶ F(Y ∩ V₀ ∩ -) ⊞ F(Y ∩ V₁ ∩ -) ⟶ F(Y ∩ V₁ ∩ -)`.
-/
private def restrictInfBiprodShortComplex :
    ShortComplex ((Compacts X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) where
  X₁ := F.restrictInf (Y ⊓ V₀)
  X₂ := restrictInfBiprod F Y V₀ V₁
  X₃ := F.restrictInf (Y ⊓ V₁)
  f :=
    { app _ := biprod.inl
      naturality _ _ _ := by
        dsimp only [restrictInfBiprod]
        rw [biprod.inl_map] }
  g :=
    { app _ := biprod.snd
      naturality _ _ _ := by
        dsimp only [restrictInfBiprod]
        rw [biprod.map_snd] }
  zero := by
    ext K : 2
    exact biprod.inl_snd

variable (Y V₀ V₁) in
private theorem shortExact_restrictInfBiprodShortComplex (K : (Compacts X)ᵒᵖ) :
    ((restrictInfBiprodShortComplex F Y V₀ V₁).map ((evaluation _ _).obj K)).ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact

end MayerVietoris

/-! ### Restriction to a compact set contained in a member -/

variable [CompactSpace X]

/-- The restriction `F(Y ∩ -)` is the composite of `F` with the product functor `Y ⨯ -`, since the
categorical product of compact sets is their intersection. -/
private def prodFunctorCompIsoRestrictInf {A : Type*} [Category* A] (F : KPresheaf A X)
    (Y : Compacts X) : (prod.functor.obj Y).op ⋙ F ≅ F.restrictInf Y :=
  NatIso.ofComponents (fun K ↦ F.mapIso (eqToIso (CompleteLattice.prod_eq_inf Y K.unop)).symm.op)
    fun _ ↦ by
    simp only [Functor.comp_map, Functor.mapIso_hom, restrictInf_map]
    exact map_comp_map_eq F _ _ _ _

/-- A quasi-isomorphic augmentation stays so along an isomorphism of K-presheaves. -/
private theorem quasiIso_cechTotalComplexAugmentation_of_iso {ι : Type u} {W : ι → Compacts X}
    {P Q : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X} (e : P ≅ Q)
    (h : QuasiIso (cechTotalComplexAugmentation W isTerminalTop P)) :
    QuasiIso (cechTotalComplexAugmentation W isTerminalTop Q) := by
  have h' : QuasiIso (e.hom.app (op ⊤) ≫ cechTotalComplexAugmentation W isTerminalTop Q) := by
    rw [← cechTotalComplexAugmentation_naturality]
    infer_instance
  exact (quasiIso_iff_comp_left _ _).1 h'

/-- **Restriction to a set inside a member has an acyclic augmented total Čech complex.** Let `F`
be a K-presheaf of complexes of modules whose terms vanish below a common degree, and let `Y` be a
compact set contained in a member `W i` of a family `W` of compact sets. Then the augmentation
`F(Y) ⟶ Tot Č(W, F(Y ∩ -))` is a quasi-isomorphism. -/
theorem quasiIso_cechTotalComplexAugmentation_restrictInf_of_le (b : ℤ)
    (hb : ∀ K q, q < b → IsZero ((F.obj K).X q)) {ι : Type u} (W : ι → Compacts X)
    {Y : Compacts X} {i : ι} (hY : Y ≤ W i) :
    QuasiIso (cechTotalComplexAugmentation W isTerminalTop (F.restrictInf Y)) :=
  quasiIso_cechTotalComplexAugmentation_of_iso (prodFunctorCompIsoRestrictInf F Y)
    (quasiIso_cechTotalComplexAugmentation_prod_of_hom W F isTerminalTop b hb Y (homOfLE hY))

/-! ### Two out of three for augmentations -/

section TwoOutOfThree

variable {ι : Type u} (W : ι → Compacts X)

/-- The augmentations of a short complex of K-presheaves, as a morphism from its sequence of
global sections to its sequence of total Čech complexes. -/
private abbrev augmentationShortComplexMap
    (S : ShortComplex ((Compacts X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)) :
    S.map ((evaluation _ _).obj (op ⊤)) ⟶ S.map (cechTotalComplexFunctor W) :=
  S.mapNatTrans (cechTotalComplexAugmentationNatTrans W isTerminalTop)

variable {W}

private theorem quasiIso_cechTotalComplexAugmentation_X₂
    {S : ShortComplex ((Compacts X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)}
    (hS : ∀ K, (S.map ((evaluation _ _).obj K)).ShortExact)
    (h₁ : QuasiIso (cechTotalComplexAugmentation W isTerminalTop S.X₁))
    (h₃ : QuasiIso (cechTotalComplexAugmentation W isTerminalTop S.X₃)) :
    QuasiIso (cechTotalComplexAugmentation W isTerminalTop S.X₂) := by
  have := HomologicalComplex.HomologySequence.quasiIso_τ₂ (augmentationShortComplexMap W S)
    (hS _) (shortExact_map_cechTotalComplexFunctor W S fun _ _ ↦ hS _)
  simp only [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₂,
    ShortComplex.mapNatTrans_τ₃, cechTotalComplexAugmentationNatTrans_app] at this
  exact this h₁ h₃

private theorem quasiIso_cechTotalComplexAugmentation_X₃
    {S : ShortComplex ((Compacts X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)}
    (hS : ∀ K, (S.map ((evaluation _ _).obj K)).ShortExact)
    (h₁ : QuasiIso (cechTotalComplexAugmentation W isTerminalTop S.X₁))
    (h₂ : QuasiIso (cechTotalComplexAugmentation W isTerminalTop S.X₂)) :
    QuasiIso (cechTotalComplexAugmentation W isTerminalTop S.X₃) := by
  have := HomologicalComplex.HomologySequence.quasiIso_τ₃ (augmentationShortComplexMap W S)
    (hS _) (shortExact_map_cechTotalComplexFunctor W S fun _ _ ↦ hS _)
  simp only [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₂,
    ShortComplex.mapNatTrans_τ₃, cechTotalComplexAugmentationNatTrans_app] at this
  exact this h₁ h₂

end TwoOutOfThree

/-! ### Global sections compute the total Čech complex of a finite compact cover -/

/-- **The Mayer–Vietoris step.** Let `F` be a K-presheaf of complexes of modules whose terms vanish
below a common degree and whose Mayer–Vietoris maps are quasi-isomorphisms, and let `Y ⊆ V₀ ∪ V₁`
be compact sets. If the augmentations of the total Čech complexes of a family `W` are
quasi-isomorphisms for the restrictions of `F` to `Y ∩ V₀`, `Y ∩ V₁` and `Y ∩ V₀ ∩ V₁`, then so is
the augmentation for the restriction to `Y`. -/
theorem quasiIso_cechTotalComplexAugmentation_restrictInf_of_le_sup
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h))
    (b : ℤ) (hb : ∀ K q, q < b → IsZero ((F.obj K).X q)) {ι : Type u} (W : ι → Compacts X)
    {Y V₀ V₁ : Compacts X} (hY : Y ≤ V₀ ⊔ V₁)
    (h₀ : QuasiIso (cechTotalComplexAugmentation W isTerminalTop (F.restrictInf (Y ⊓ V₀))))
    (h₁ : QuasiIso (cechTotalComplexAugmentation W isTerminalTop (F.restrictInf (Y ⊓ V₁))))
    (h₀₁ : QuasiIso (cechTotalComplexAugmentation W isTerminalTop
      (F.restrictInf (Y ⊓ V₀ ⊓ V₁)))) :
    QuasiIso (cechTotalComplexAugmentation W isTerminalTop (F.restrictInf Y)) := by
  -- the restrictions to `Y ∩ V₀` and to `Y ∩ V₁` together
  have hQ : QuasiIso (cechTotalComplexAugmentation W isTerminalTop
      (restrictInfBiprod F Y V₀ V₁)) :=
    quasiIso_cechTotalComplexAugmentation_X₂ (S := restrictInfBiprodShortComplex F Y V₀ V₁)
      (shortExact_restrictInfBiprodShortComplex F Y V₀ V₁) h₀ h₁
  -- the mapping cone of the restrictions is quasi-isomorphic to `F(Y ∩ V₀ ∩ V₁ ∩ -)`
  let μ := mayerVietorisRestrictInf F hY
  have hμ : QuasiIso ((cechTotalComplexFunctor W).map μ) :=
    quasiIso_cechTotalComplexFunctor_map W μ (b - 1)
      (fun K q hq ↦ (CochainComplex.mappingCone.isZero_X_iff _ q).2
        ⟨hb _ _ (by omega), .of_iso ((biprod_isZero_iff _ _).2
          ⟨hb _ q (by omega), hb _ q (by omega)⟩) (HomologicalComplex.biprodXIso _ _ q)⟩)
      (fun K q hq ↦ hb _ q (by omega)) fun K ↦ hF _
  have hcone : QuasiIso (cechTotalComplexAugmentation W isTerminalTop
      (NatTrans.mappingConeFunctor (restrictInfToBiprod F Y V₀ V₁))) := by
    have : QuasiIso (μ.app (op ⊤)) := hF _
    have h : QuasiIso (cechTotalComplexAugmentation W isTerminalTop _ ≫
        (cechTotalComplexFunctor W).map μ) := by
      rw [cechTotalComplexAugmentation_naturality]
      infer_instance
    exact (quasiIso_iff_comp_right _ _).1 h
  -- the mapping cone sequence gives the shift of `F(Y ∩ -)`
  have hshift : QuasiIso (cechTotalComplexAugmentation W isTerminalTop
      (F.restrictInf Y ⋙ shiftFunctor _ (1 : ℤ))) :=
    quasiIso_cechTotalComplexAugmentation_X₃
      (S := NatTrans.mappingConeInrShortComplex (restrictInfToBiprod F Y V₀ V₁))
      (fun _ ↦ (NatTrans.shortExact_mappingConeInrShortComplex _).map_of_exact _) hQ hcone
  rw [← CochainComplex.quasiIso_shift_iff _ 1,
    ← cechTotalComplexAugmentation_comp_cechTotalComplexShiftIso_hom W 1 isTerminalTop _]
  infer_instance

/-- **Restrictions to unions of members have acyclic augmented total Čech complexes.** Let `F` be
a K-presheaf of complexes of modules on a compact Hausdorff space, whose terms vanish below a
common degree, with `F(∅)` acyclic and quasi-isomorphic Mayer–Vietoris maps, the first two
homotopy K-sheaf axioms. Let `W` be a family of compact sets and `Y` a compact set contained in the
union of the members indexed by a finite set `s`. Then the augmentation
`F(Y) ⟶ Tot Č(W, F(Y ∩ -))` is a quasi-isomorphism. -/
theorem quasiIso_cechTotalComplexAugmentation_restrictInf_of_le_finsetSup
    (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h))
    (b : ℤ) (hb : ∀ K q, q < b → IsZero ((F.obj K).X q)) {ι : Type u} (W : ι → Compacts X)
    (s : Finset ι) :
    ∀ Y : Compacts X, Y ≤ s.sup W →
      QuasiIso (cechTotalComplexAugmentation W isTerminalTop (F.restrictInf Y)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Y hY
    obtain rfl : Y = ⊥ := le_bot_iff.1 hY
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · -- the total Čech complex of the empty family is zero
      refine quasiIso_of_acyclic _ ?_
        (HomologicalComplex.acyclic_of_isZero _ (isZero_cechTotalComplexFunctor_obj W _))
      rw [restrictInf_obj, Opposite.unop_op, bot_inf_eq]
      exact h₀
    · exact quasiIso_cechTotalComplexAugmentation_restrictInf_of_le F b hb W (bot_le : ⊥ ≤ W i)
  | insert i s _ ih =>
    intro Y hY
    rw [Finset.sup_insert] at hY
    -- `Y ∩ W i` lies in a member, and `Y ∩ ⋃ s` and `Y ∩ W i ∩ ⋃ s` in the union of `s`
    exact quasiIso_cechTotalComplexAugmentation_restrictInf_of_le_sup F hF b hb W hY
      (quasiIso_cechTotalComplexAugmentation_restrictInf_of_le F b hb W inf_le_right)
      (ih _ inf_le_right) (ih _ inf_le_right)

/-- `F(⊤ ∩ -)` is `F`. -/
private def restrictInfTopIso : F.restrictInf ⊤ ≅ F :=
  NatIso.ofComponents (fun K ↦ F.mapIso (iso_of_both_ways
    (homOfLE (le_inf le_top le_rfl) : K.unop ⟶ ⊤ ⊓ K.unop) (homOfLE inf_le_right)).op) fun _ ↦ by
    simp only [Functor.mapIso_hom, restrictInf_map]
    exact map_comp_map_eq F _ _ _ _

/-- **Global sections compute the total Čech complex of a finite compact cover.** Let `F` be a
K-presheaf of complexes of modules on a compact Hausdorff space, whose terms vanish below a common
degree, with `F(∅)` acyclic and quasi-isomorphic Mayer–Vietoris maps, the first two homotopy
K-sheaf axioms. For every finite family `W` of compact sets covering the space, the augmentation
`F(X) ⟶ Tot Č(W, F)` is a quasi-isomorphism. -/
theorem quasiIso_cechTotalComplexAugmentation_of_iUnion_eq_univ (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h))
    (b : ℤ) (hb : ∀ K q, q < b → IsZero ((F.obj K).X q)) {ι : Type u} [Finite ι]
    (W : ι → Compacts X) (hW : ⋃ i, (W i : Set X) = Set.univ) :
    QuasiIso (cechTotalComplexAugmentation W isTerminalTop F) := by
  classical
  let := Fintype.ofFinite ι
  refine quasiIso_cechTotalComplexAugmentation_of_iso (restrictInfTopIso F)
    (quasiIso_cechTotalComplexAugmentation_restrictInf_of_le_finsetSup F h₀ hF b hb W Finset.univ
      ⊤ ?_)
  intro x _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hW ▸ Set.mem_univ x)
  rw [← SetLike.mem_coe, Compacts.coe_finset_sup, Finset.sup_set_eq_biUnion]
  exact Set.mem_biUnion (Finset.mem_univ i) hi

/-! ### The comparison with compact-cover Čech hypercohomology -/

/-- The map from the cohomology of global sections to compact-cover Čech hypercohomology: the
augmentation into the total Čech complex of a finite compact cover, followed by its structure map;
it does not depend on the cover
(`TopCat.KPresheaf.homologyMap_cechTotalComplexAugmentation_comp_ι`). -/
def compactCoverCechHypercohomologyAugmentation (n : ℤ) :
    (F.obj (op ⊤)).homology n ⟶ (compactCoverCechHypercohomology X (ModuleCat.{u} R) n).obj F :=
  homologyMap (cechTotalComplexAugmentation (default : FiniteCompactCover X).compacts
      isTerminalTop F) n ≫
    (cechHypercohomologyι (FiniteCompactCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n
      default).app F

/-- The comparison is the augmentation into the total Čech complex of any finite compact cover,
followed by its structure map. -/
@[reassoc]
theorem homologyMap_cechTotalComplexAugmentation_comp_ι (n : ℤ) (U : FiniteCompactCover X) :
    homologyMap (cechTotalComplexAugmentation U.compacts isTerminalTop F) n ≫
      (cechHypercohomologyι (FiniteCompactCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n
        U).app F =
    compactCoverCechHypercohomologyAugmentation F n := by
  suffices h : ∀ U V : FiniteCompactCover X, U ≤ V →
      homologyMap (cechTotalComplexAugmentation U.compacts isTerminalTop F) n ≫
        (cechHypercohomologyι (FiniteCompactCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n
        U).app F =
      homologyMap (cechTotalComplexAugmentation V.compacts isTerminalTop F) n ≫
        (cechHypercohomologyι (FiniteCompactCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n
          V).app F by
    obtain ⟨V, hUV, hV⟩ := exists_ge_ge U (default : FiniteCompactCover X)
    exact (h U V hUV).trans (h _ V hV).symm
  intro U V h
  rw [← cechTotalComplexAugmentation_refinement V.compacts isTerminalTop F h.some,
    homologyMap_comp, Category.assoc,
    homologyMap_cechTotalComplexMap_comp_cechHypercohomologyι_app _ _ _ h h.some F]

/-- The comparison is natural in the K-presheaf of complexes. -/
@[reassoc]
theorem compactCoverCechHypercohomologyAugmentation_naturality
    {G : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X} (α : F ⟶ G) (n : ℤ) :
    compactCoverCechHypercohomologyAugmentation F n ≫
        (compactCoverCechHypercohomology X (ModuleCat.{u} R) n).map α =
      homologyMap (α.app (op ⊤)) n ≫ compactCoverCechHypercohomologyAugmentation G n := by
  unfold compactCoverCechHypercohomologyAugmentation
  rw [Category.assoc, cechHypercohomologyι_naturality, ← Category.assoc, ← homologyMap_comp,
    cechTotalComplexAugmentation_naturality, homologyMap_comp, Category.assoc]

/-- **Global sections compute compact-cover Čech hypercohomology** (Pardon, Proposition A.4.14).
Let `F` be a K-presheaf of complexes of modules on a compact Hausdorff space, whose terms vanish
below a common degree, with `F(∅)` acyclic and quasi-isomorphic Mayer–Vietoris maps, the first two
homotopy K-sheaf axioms. Then the map from the cohomology of `F(X)` to the compact-cover Čech
hypercohomology of `F` is an isomorphism in every degree. -/
theorem isIso_compactCoverCechHypercohomologyAugmentation (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h))
    (b : ℤ) (hb : ∀ K q, q < b → IsZero ((F.obj K).X q)) (n : ℤ) :
    IsIso (compactCoverCechHypercohomologyAugmentation F n) := by
  have haug (U : FiniteCompactCover X) :
      IsIso (homologyMap (cechTotalComplexAugmentation U.compacts isTerminalTop F) n) := by
    have := quasiIso_cechTotalComplexAugmentation_of_iUnion_eq_univ F h₀ hF b hb U.compacts
      U.iUnion_eq_univ
    infer_instance
  let D := (cechHypercohomologyDiagram (ModuleCat.{u} R)
    (FiniteCompactCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n).flip.obj F
  have heventual : D.IsEventuallyConstantFrom (default : FiniteCompactCover X) := by
    intro V f
    dsimp only [D, Functor.flip_obj_map]
    rw [cechHypercohomologyDiagram_map _ _ _ _ f (leOfHom f).some,
      cechTotalComplexHomologyMap_app]
    have hf := congrArg (fun a ↦ homologyMap a n)
      (cechTotalComplexAugmentation_refinement V.compacts isTerminalTop F (leOfHom f).some)
    simp only [homologyMap_comp] at hf
    have := haug V
    have := haug default
    exact IsIso.of_isIso_fac_left hf
  have hι : IsIso (colimit.ι D default) :=
    heventual.isIso_ι_of_isColimit (colimit.isColimit D)
  rw [← homologyMap_cechTotalComplexAugmentation_comp_ι F n default, cechHypercohomologyι_app]
  have := haug default
  exact IsIso.comp_isIso' (haug default) hι

end TopCat.KPresheaf
