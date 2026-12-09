/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.BoundedBelow
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.QuasiIso
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Shift
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Cone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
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
(`TopCat.KPresheaf.isIso_compactCoverCechHypercohomologyAugmentation`). For a pure homotopy
K-sheaf, such as the virtual cochain complex of an implicit atlas, this is the first step in
identifying the cohomology of the global sections with the Čech cohomology of `H^0 F`; the second
is the stalk comparison
`TopCat.KPresheaf.isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton`.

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
  mapping cone is a quasi-isomorphism. The split sequence
  `F(Y ∩ W i ∩ -) ⟶ F(Y ∩ W i ∩ -) ⊞ F(Y ∩ L ∩ -) ⟶ F(Y ∩ L ∩ -)` and the mapping-cone sequence
  `F(Y ∩ W i ∩ -) ⊞ F(Y ∩ L ∩ -) ⟶ cone ⟶ F(Y ∩ -)[1]` of
  `F(Y ∩ -) ⟶ F(Y ∩ W i ∩ -) ⊞ F(Y ∩ L ∩ -)` are short exact on every compact set, hence after
  totalization (`TauCeti.CategoryTheory.shortExact_map_cechTotalComplexFunctor`). Two out of three
  for the augmentations
  (`TauCeti.CategoryTheory.quasiIso_cechTotalComplexAugmentation_X₂_of_shortExact` and
  `TauCeti.CategoryTheory.quasiIso_cechTotalComplexAugmentation_X₃_of_shortExact`) passes the
  statement to `F(Y ∩ -)[1]`, and through the compatibility of the augmentation with shifts
  (`TauCeti.CategoryTheory.cechTotalComplexAugmentation_comp_cechTotalComplexShiftIso_hom`) to
  `F(Y ∩ -)`.

The colimit over finite compact covers then has isomorphic transition maps, so the structure map of
every cover is an isomorphism
(`isIso_homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app`).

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

variable (F : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X)

section MayerVietoris

variable (Y V₀ V₁ : Compacts X)

/-- The K-presheaf `K ↦ F(Y ∩ V₀ ∩ K) ⊞ F(Y ∩ V₁ ∩ K)`, with its inclusions and projections. -/
private abbrev restrictInfBicone :=
  pointwiseBinaryBicone (F.restrictInf (Y ⊓ V₀)) (F.restrictInf (Y ⊓ V₁))

/-- The restrictions `F(Y ∩ K) ⟶ F(Y ∩ V₀ ∩ K) ⊞ F(Y ∩ V₁ ∩ K)`. -/
private def restrictInfToBiprod : F.restrictInf Y ⟶ (restrictInfBicone F Y V₀ V₁).pt where
  app K := biprod.lift ((F.restrictInfMap (inf_le_left : Y ⊓ V₀ ≤ Y)).app K)
    ((F.restrictInfMap (inf_le_left : Y ⊓ V₁ ≤ Y)).app K)
  naturality K K' f := by
    -- the restriction maps of the pointwise biproduct are biproducts of restriction maps
    change _ ≫ biprod.lift _ _ = biprod.lift _ _ ≫
      biprod.map ((F.restrictInf (Y ⊓ V₀)).map f) ((F.restrictInf (Y ⊓ V₁)).map f)
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
      exact (F.restrictInfMap _).naturality f
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
      exact (F.restrictInfMap _).naturality f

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

/-- The Mayer–Vietoris maps of `F` for the squares of `Y ∩ K ∩ V₀` and `Y ∩ K ∩ V₁`, as a morphism
from the mapping cone of `F(Y ∩ -) ⟶ F(Y ∩ V₀ ∩ -) ⊞ F(Y ∩ V₁ ∩ -)` to `F(Y ∩ V₀ ∩ V₁ ∩ -)`. -/
private def mayerVietorisRestrictInf (hY : Y ≤ V₀ ⊔ V₁) :
    NatTrans.mappingConeFunctor (restrictInfToBiprod F Y V₀ V₁) ⟶
      F.restrictInf (Y ⊓ V₀ ⊓ V₁) where
  app K := F.mayerVietorisDesc (bicartSq_restrictInf hY K.unop)
  naturality K K' _ := by
    rw [NatTrans.mappingConeFunctor_map]
    -- the components of `restrictInfToBiprod` and the maps of `restrictInf` and of the pointwise
    -- biproduct are by definition the restrictions of `F` (`restrictInfMap_app`,
    -- `restrictInf_map`, `pointwiseBinaryBicone_pt_map`); they cannot be rewritten inside the
    -- dependent `mappingCone.map`
    exact F.mappingConeMap_comp_mayerVietorisDesc_of_le (bicartSq_restrictInf hY K.unop)
      (bicartSq_restrictInf hY K'.unop) _ _ _ _

variable (Y V₀ V₁) in
/-- The split short exact sequence `F(Y ∩ V₀ ∩ -) ⟶ F(Y ∩ V₀ ∩ -) ⊞ F(Y ∩ V₁ ∩ -) ⟶ F(Y ∩ V₁ ∩ -)`.
-/
private abbrev restrictInfBiprodShortComplex :
    ShortComplex ((Compacts X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (restrictInfBicone F Y V₀ V₁).inl (restrictInfBicone F Y V₀ V₁).snd
    (by ext K : 2; exact biprod.inl_snd)

variable (Y V₀ V₁) in
private theorem shortExact_restrictInfBiprodShortComplex (K : (Compacts X)ᵒᵖ) :
    ((restrictInfBiprodShortComplex F Y V₀ V₁).map ((evaluation _ _).obj K)).ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact

end MayerVietoris

/-! ### Restriction to a compact set contained in a member -/

variable [CompactSpace X]

/-- **Restriction to a set inside a member has an acyclic augmented total Čech complex.** Let `F`
be a K-presheaf of complexes of modules whose terms vanish below a common degree, and let `Y` be a
compact set contained in a member `W i` of a family `W` of compact sets. Then the augmentation
`F(Y) ⟶ Tot Č(W, F(Y ∩ -))` is a quasi-isomorphism. -/
theorem quasiIso_cechTotalComplexAugmentation_restrictInf_of_le (b : ℤ)
    (hb : ∀ K q, q < b → IsZero ((F.obj K).X q)) {ι : Type u} (W : ι → Compacts X)
    {Y : Compacts X} {i : ι} (hY : Y ≤ W i) :
    QuasiIso (cechTotalComplexAugmentation W isTerminalTop (F.restrictInf Y)) :=
  (quasiIso_cechTotalComplexAugmentation_iff_of_iso W isTerminalTop
    (F.prodFunctorCompIsoRestrictInf Y)).1
    (quasiIso_cechTotalComplexAugmentation_prod_of_hom W F isTerminalTop b hb Y (homOfLE hY))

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
      (restrictInfBicone F Y V₀ V₁).pt) :=
    quasiIso_cechTotalComplexAugmentation_X₂_of_shortExact W isTerminalTop
      (restrictInfBiprodShortComplex F Y V₀ V₁)
      (shortExact_restrictInfBiprodShortComplex F Y V₀ V₁ _)
      (fun _ _ ↦ shortExact_restrictInfBiprodShortComplex F Y V₀ V₁ _) h₀ h₁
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
    have hS := NatTrans.shortExact_mappingConeInrShortComplex (restrictInfToBiprod F Y V₀ V₁)
    quasiIso_cechTotalComplexAugmentation_X₃_of_shortExact W isTerminalTop
      (NatTrans.mappingConeInrShortComplex (restrictInfToBiprod F Y V₀ V₁))
      (hS.map_of_exact _) (fun _ _ ↦ hS.map_of_exact _) hQ hcone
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
  refine (quasiIso_cechTotalComplexAugmentation_iff_of_iso W isTerminalTop F.restrictInfTopIso).1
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
    compactCoverCechHypercohomologyAugmentation F n :=
  homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_eq
    (E := FiniteCompactCover.toFormalCoproduct) (hE := fun _ _ h ↦ h) isTerminalTop F U default

/-- The comparison is natural in the K-presheaf of complexes. -/
@[reassoc]
theorem compactCoverCechHypercohomologyAugmentation_naturality
    {G : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X} (α : F ⟶ G) (n : ℤ) :
    compactCoverCechHypercohomologyAugmentation F n ≫
        (compactCoverCechHypercohomology X (ModuleCat.{u} R) n).map α =
      homologyMap (α.app (op ⊤)) n ≫ compactCoverCechHypercohomologyAugmentation G n := by
  unfold compactCoverCechHypercohomologyAugmentation
  rw [Category.assoc]
  exact homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_naturality
    (E := FiniteCompactCover.toFormalCoproduct) (hE := fun _ _ h ↦ h) isTerminalTop F default α

/-- **Global sections compute compact-cover Čech hypercohomology** (Pardon, Proposition A.4.14).
Let `F` be a K-presheaf of complexes of modules on a compact Hausdorff space, whose terms vanish
below a common degree, with `F(∅)` acyclic and quasi-isomorphic Mayer–Vietoris maps, the first two
homotopy K-sheaf axioms. Then the map from the cohomology of `F(X)` to the compact-cover Čech
hypercohomology of `F` is an isomorphism in every degree. -/
theorem isIso_compactCoverCechHypercohomologyAugmentation (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h))
    (b : ℤ) (hb : ∀ K q, q < b → IsZero ((F.obj K).X q)) (n : ℤ) :
    IsIso (compactCoverCechHypercohomologyAugmentation F n) :=
  isIso_homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app
    (E := FiniteCompactCover.toFormalCoproduct) (hE := fun _ _ h ↦ h) isTerminalTop F default
    fun U _ ↦ by
    have := quasiIso_cechTotalComplexAugmentation_of_iUnion_eq_univ F h₀ hF b hb U.compacts
      U.iUnion_eq_univ
    infer_instance

end TopCat.KPresheaf
