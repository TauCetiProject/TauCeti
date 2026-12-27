/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Cofinal
public import TauCeti.Topology.Sheaves.Cech.Pullback

/-!
# Pullback and open restriction on Čech cohomology

For a continuous map `f : X ⟶ Y` and a presheaf morphism `P ⟶ f_* Q`, the fixed-cover
pullbacks induce a map from the Čech cohomology of `P` on `Y` to that of `Q` on `X`.
The target uses its own point-neighborhood cover system, not the inverse images of a
cofinal system on `Y` (which need not be cofinal on `X`). The map is characterized on
every small open cover, also after refining the inverse-image cover
(`TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback_of_refinement`), and is natural in
the coefficient morphism. It is functorial in the map:
the pullback along the identity is the identity (`TopCat.Hom.cechCohomologyPullback_id`), and the
pullback along `f ≫ g` is the pullback along `g` followed by the pullback along `f`
(`TopCat.Hom.cechCohomologyPullback_comp`). For presheaves of modules,
`TopCat.Hom.cechCohomologyPullback_cechCohomologyι_app_apply` computes it on the image of a class
of a point-neighborhood cover.

When `f` is inducing and surjective, for instance a homeomorphism, every open cover of `X` is the
inverse image of an open cover of `Y`. So if moreover the coefficient morphism is an isomorphism,
the pullback is an epimorphism (`TopCat.Hom.epi_cechCohomologyPullback`): Čech cohomology, and its
vanishing, transports along homeomorphisms.

Specializing to the inclusion of an open subspace gives restriction on Čech cohomology.
These constructions require no separation, compactness, or sheaf condition.

The fixed-cover maps are `Functor.cechComplexPullbackAlong`, and the passage to the
colimit follows the Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.CategoryTheory TauCeti.Topology

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A]
  [CategoryWithHomology A] {X Y : TopCat.{u}}
  [HasColimitsOfShape (PointOpenCover X) A] [HasColimitsOfShape (PointOpenCover Y) A]

namespace TopCat.Hom

variable (f : X ⟶ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
  (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)

private def cechPullbackLeg {ι : Type u} (U : ι → Opens Y) (hU : IsOpenCover U) :
    ((cechComplexFunctor U).obj P).homology n ⟶
      (TauCeti.Topology.cechCohomology X A n).obj Q :=
  HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map f) U Q
    (fun _ _ ↦ inferInstance) α) n ≫
    (TauCeti.Topology.toCechCohomology A n (fun i ↦ (Opens.map f).obj (U i))
      (hU.comap f.hom)).app Q

omit [HasColimitsOfShape (PointOpenCover Y) A] in
private lemma cechPullbackLeg_refinement {ι κ : Type u} {U : ι → Opens Y}
    {V : κ → Opens Y} (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U)
    (hU : IsOpenCover U) (hV : IsOpenCover V) :
    HomologicalComplex.homologyMap (cechComplexMap P φ) n ≫ cechPullbackLeg f n α V hV =
      cechPullbackLeg f n α U hU := by
  -- The cover proof uses `Opens.comap`, whereas the complex uses `Opens.map`.
  -- Their agreement requires semireducible unfolding during rewriting.
  erw [cechPullbackLeg, ← HomologicalComplex.homologyMap_comp_assoc,
    Functor.cechComplexMap_comp_cechComplexPullbackAlong (Opens.map f) V Q
      (fun _ _ ↦ inferInstance) φ (fun _ _ ↦ inferInstance) α,
    HomologicalComplex.homologyMap_comp_assoc]
  have h := congrArg (fun t ↦ t.app Q)
    (TauCeti.Topology.cechComplexHomologyMap_comp_toCechCohomology A n
      (comapRefinement f φ)
      (hU.comap f.hom) (hV.comap f.hom))
  simp only [NatTrans.comp_app, cechComplexHomologyMap_app, TopCat.Hom.comapRefinement_def] at h
  exact congrArg (HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map f)
    U Q (fun _ _ ↦ inferInstance) α) n ≫ ·) h

/-- Pull back Čech cohomology along a continuous map and a coefficient morphism `P ⟶ f_* Q`.
On any small cover this is the fixed-cover pullback followed by the structure map on `X`. -/
def cechCohomologyPullback :
    (TauCeti.Topology.cechCohomology Y A n).obj P ⟶
      (TauCeti.Topology.cechCohomology X A n).obj Q :=
  colimit.desc _
    { pt := (TauCeti.Topology.cechCohomology X A n).obj Q
      ι :=
        { app U := cechPullbackLeg f n α U.opens U.isOpenCover
          naturality := fun U V g ↦ by
            rw [Functor.flip_obj_map,
              cechCohomologyDiagram_map A PointOpenCover.toFormalCoproduct
                (fun _ _ h ↦ h) n g (leOfHom g).some, cechComplexHomologyMap_app]
            exact (cechPullbackLeg_refinement f n α (leOfHom g).some
              U.isOpenCover V.isOpenCover).trans (Category.comp_id _).symm } }

private lemma cechCohomologyι_app_comp_cechCohomologyPullback (U : PointOpenCover Y) :
    (cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n U).app P ≫
        cechCohomologyPullback f n α = cechPullbackLeg f n α U.opens U.isOpenCover :=
  by
    rw [cechCohomologyι_app, cechCohomologyPullback]
    exact colimit.ι_desc _ _

/-- Pullback commutes with the structure map of every small open cover, including covers
which are not point-neighborhood covers. This characterizes the pullback uniquely. -/
@[reassoc (attr := simp)]
theorem toCechCohomology_app_comp_cechCohomologyPullback {ι : Type u}
    (U : ι → Opens Y) (hU : IsOpenCover U) :
    (TauCeti.Topology.toCechCohomology A n U hU).app P ≫ cechCohomologyPullback f n α =
      HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map f) U Q
        (fun _ _ ↦ inferInstance) α) n ≫
        (TauCeti.Topology.toCechCohomology A n (fun i ↦ (Opens.map f).obj (U i))
          (hU.comap f.hom)).app Q := by
  obtain ⟨V, ⟨φ⟩⟩ := PointOpenCover.exists_refinement U hU
  -- The diagram's value is a wrapped fixed-cover homology functor.
  erw [TauCeti.Topology.toCechCohomology_eq A n U hU V φ,
    NatTrans.comp_app, Category.assoc, cechCohomologyι_app_comp_cechCohomologyPullback,
    cechComplexHomologyMap_app]
  exact cechPullbackLeg_refinement f n α φ hU V.isOpenCover

/-- In degree zero, pullback of Čech classes is the map on global sections. -/
@[reassoc]
theorem cechCohomologyZeroIso_hom_comp_cechCohomologyPullback [HasZeroObject A]
    {F : Y.Sheaf A} {G : X.Sheaf A}
    (β : F.obj ⟶ (TopCat.Presheaf.pushforward A f).obj G.obj) :
    (TauCeti.Topology.cechCohomologyZeroIso F).hom ≫ f.cechCohomologyPullback 0 β =
      β.app (op ⊤) ≫ (TauCeti.Topology.cechCohomologyZeroIso G).hom := by
  let U : PointOpenCover Y := default
  rw [cechCohomologyZeroIso_hom_eq_toCechCohomology A U.opens U.isOpenCover F,
    cechCohomologyZeroIso_hom_eq_toCechCohomology A _ (U.isOpenCover.comap f.hom) G,
    Category.assoc, Category.assoc, toCechCohomology_app_comp_cechCohomologyPullback,
    ← HomologicalComplex.homologyMap_comp_assoc,
    Functor.cechAugmentation_comp_cechComplexPullbackAlong _ _ _ _ _ isTerminalTop,
    HomologicalComplex.homologyMap_comp_assoc]
  exact HomologicalComplex.singleObjHomologySelfIso_inv_naturality_assoc _ _ _ _

/-- Pullback commutes with the structure maps of a small open cover `U` of `Y` and of any small
open cover `W` of `X` refining the inverse-image cover `f⁻¹ U`: on the covers it is the fixed-cover
pullback followed by the refinement `φ`. -/
@[reassoc]
theorem toCechCohomology_app_comp_cechCohomologyPullback_of_refinement {ι ν : Type u}
    {U : ι → Opens Y} (hU : IsOpenCover U) {W : ν → Opens X} (hW : IsOpenCover W)
    (φ : FormalCoproduct.mk ν W ⟶ FormalCoproduct.mk ι fun i ↦ (Opens.map f).obj (U i)) :
    (TauCeti.Topology.toCechCohomology A n U hU).app P ≫ cechCohomologyPullback f n α =
      HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map f) U Q
        (fun _ _ ↦ inferInstance) α ≫ cechComplexMap Q φ) n ≫
        (TauCeti.Topology.toCechCohomology A n W hW).app Q := by
  rw [toCechCohomology_app_comp_cechCohomologyPullback, HomologicalComplex.homologyMap_comp,
    Category.assoc, homologyMap_cechComplexMap_comp_toCechCohomology_app A n φ (hU.comap f.hom)]

/-- A commutative square of coefficient morphisms induces a commutative square on
cover-colimit Čech cohomology. -/
@[reassoc]
theorem cechCohomologyPullback_naturality {P' : Y.Presheaf A} {Q' : X.Presheaf A}
    (α' : P' ⟶ (TopCat.Presheaf.pushforward A f).obj Q') (β : P ⟶ P') (γ : Q ⟶ Q')
    (h : β ≫ α' = α ≫ (TopCat.Presheaf.pushforward A f).map γ) :
    (TauCeti.Topology.cechCohomology Y A n).map β ≫ cechCohomologyPullback f n α' =
      cechCohomologyPullback f n α ≫ (TauCeti.Topology.cechCohomology X A n).map γ := by
  apply cechCohomology_obj_hom_ext
  intro U
  rw [← toCechCohomology_opens A n U]
  -- Unfold the diagram's value when matching the fixed-cover structure maps.
  erw [← (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).naturality_assoc,
    toCechCohomology_app_comp_cechCohomologyPullback,
    toCechCohomology_app_comp_cechCohomologyPullback_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, Functor.cechComplexPullbackAlong_naturality
      (Opens.map f) _ Q
      (fun _ _ ↦ inferInstance) α α' β γ h,
    HomologicalComplex.homologyMap_comp_assoc]
  exact (congrArg (HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map
    f) U.opens Q (fun _ _ ↦ inferInstance) α) n ≫ ·)
    ((TauCeti.Topology.toCechCohomology A n (fun i ↦ (Opens.map f).obj (U.opens i))
      (U.isOpenCover.comap f.hom)).naturality γ))

/-- A morphism of presheaves on `Y` followed by pullback along `f` is pullback along `f` with the
composite coefficient morphism. -/
@[reassoc (attr := simp)]
theorem cechCohomology_map_comp_cechCohomologyPullback {P' : Y.Presheaf A} (β : P' ⟶ P) :
    (TauCeti.Topology.cechCohomology Y A n).map β ≫ cechCohomologyPullback f n α =
      cechCohomologyPullback f n (β ≫ α) := by
  rw [cechCohomologyPullback_naturality f n (β ≫ α) α β (𝟙 Q) (by simp),
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Pullback along an inducing surjection is onto.** If `f` is inducing and surjective, for
instance a homeomorphism, and the coefficient morphism `P ⟶ f_* Q` is an isomorphism, then the
pullback map on Čech cohomology is an epimorphism. In particular the Čech cohomology of `Q` on `X`
vanishes as soon as that of `P` on `Y` does. -/
theorem epi_cechCohomologyPullback [IsIso α] (hf : Topology.IsInducing f)
    (hs : Function.Surjective f) : Epi (cechCohomologyPullback f n α) := by
  constructor
  intro Z g₁ g₂ hg
  refine cechCohomology_obj_hom_ext fun V ↦ ?_
  rw [← toCechCohomology_opens A n V]
  -- every member of `V` is the inverse image of an open subset of `Y`
  choose U hU using fun i ↦ hf.isOpen_iff.1 (V.opens i).isOpen
  let U' (i : X) : Opens Y := ⟨U i, (hU i).1⟩
  have hU' : IsOpenCover U' := .of_sets (fun i ↦ (hU i).1) <| Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨i, hi⟩ := V.isOpenCover.exists_mem x
    exact Set.mem_iUnion.2 ⟨i, ((hU i).2.symm ▸ hi : x ∈ f ⁻¹' U i)⟩
  let φ : FormalCoproduct.mk X (fun i ↦ (Opens.map f).obj (U' i)) ⟶ V.toFormalCoproduct :=
    ⟨id, fun i ↦ homOfLE (Opens.ext (hU i).2).le⟩
  -- the cover proof produced by `IsOpenCover.comap` is stated for `Opens.comap`
  have hV' : IsOpenCover fun i ↦ (Opens.map f).obj (U' i) := hU'.comap f.hom
  have e₁ : HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map f) U' Q
    (fun _ _ ↦ inferInstance) α) n ≫
      (TauCeti.Topology.toCechCohomology A n _ hV').app Q =
      (TauCeti.Topology.toCechCohomology A n U' hU').app P ≫ cechCohomologyPullback f n α :=
    (toCechCohomology_app_comp_cechCohomologyPullback f n α U' hU').symm
  have e₂ : (TauCeti.Topology.toCechCohomology A n V.opens V.isOpenCover).app Q =
      (cechComplexHomologyMap A n φ).app Q ≫ (TauCeti.Topology.toCechCohomology A n _ hV').app Q :=
    (NatTrans.congr_app
      (cechComplexHomologyMap_comp_toCechCohomology A n φ V.isOpenCover hV') Q).symm
  have key : (TauCeti.Topology.toCechCohomology A n _ hV').app Q ≫ g₁ =
      (TauCeti.Topology.toCechCohomology A n _ hV').app Q ≫ g₂ := by
    -- the source of `toCechCohomology` is a wrapped homology object, so the steps are terms
    refine (cancel_epi (HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong
      (Opens.map f) U' Q (fun _ _ ↦ inferInstance) α) n)).1 ?_
    exact (Category.assoc _ _ _).symm.trans <| (e₁ =≫ g₁).trans <| (Category.assoc _ _ _).trans <|
      (_ ≫= hg).trans <| (Category.assoc _ _ _).symm.trans <| (e₁ =≫ g₂).symm.trans <|
        Category.assoc _ _ _
  exact (e₂ =≫ g₁).trans <| (Category.assoc _ _ _).trans <| (_ ≫= key).trans <|
    (Category.assoc _ _ _).symm.trans (e₂ =≫ g₂).symm

/-- **Pullback along the identity** on Čech cohomology, with the canonical identification
`𝟙_* P ≅ P` as coefficient morphism, is the identity. -/
@[simp]
theorem cechCohomologyPullback_id (P : X.Presheaf A) :
    cechCohomologyPullback (𝟙 X) n (TopCat.Presheaf.Pushforward.id P).inv = 𝟙 _ := by
  refine cechCohomology_obj_hom_ext fun U ↦ ?_
  rw [← toCechCohomology_opens A n U]
  refine (toCechCohomology_app_comp_cechCohomologyPullback (𝟙 X) n _ U.opens
    U.isOpenCover).trans ?_
  rw [TopCat.Hom.cechComplexPullbackAlong_opens_map_id]
  -- the inverse-image cover of `U` under `𝟙 X` is `U` only up to unfolding
  exact ((HomologicalComplex.homologyMap_id _ n) =≫ _).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **Pullback along a composite** on Čech cohomology. For continuous maps `f : X ⟶ Y` and
`g : Y ⟶ Z` and coefficient morphisms `β : T ⟶ g_* P` and `α : P ⟶ f_* Q`, pulling back along
`f ≫ g` with the composite coefficient morphism `T ⟶ g_* f_* Q ≅ (f ≫ g)_* Q` is pulling back
along `g` and then along `f`. -/
theorem cechCohomologyPullback_comp {Z : TopCat.{u}} [HasColimitsOfShape (PointOpenCover Z) A]
    (g : Y ⟶ Z) {T : Z.Presheaf A} (β : T ⟶ (TopCat.Presheaf.pushforward A g).obj P) :
    cechCohomologyPullback (f ≫ g) n
        (β ≫ (TopCat.Presheaf.pushforward A g).map α ≫
          (TopCat.Presheaf.Pushforward.comp f g Q).inv) =
      cechCohomologyPullback g n β ≫ cechCohomologyPullback f n α := by
  refine cechCohomology_obj_hom_ext fun U ↦ ?_
  rw [← toCechCohomology_opens A n U]
  refine (toCechCohomology_app_comp_cechCohomologyPullback (f ≫ g) n _ U.opens
    U.isOpenCover).trans ?_
  refine Eq.trans ?_ ((toCechCohomology_app_comp_cechCohomologyPullback_assoc g n β U.opens
    U.isOpenCover _).symm)
  refine Eq.trans ?_ (HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong
    (Opens.map g) U.opens P (fun _ _ ↦ inferInstance) β) n ≫=
    (toCechCohomology_app_comp_cechCohomologyPullback f n α _ (U.isOpenCover.comap g.hom)).symm)
  rw [TopCat.Hom.cechComplexPullbackAlong_opens_map_comp]
  -- the inverse-image covers of `U` under `f ≫ g` and under `g`, then `f`, agree up to unfolding
  exact (HomologicalComplex.homologyMap_comp _ _ n =≫ _).trans (Category.assoc _ _ _)

/-- **Pullback along equal maps.** Pulling back along `f` agrees with pulling back along an equal
map `f'`, once the coefficient morphism is transported along the identification
`f_* Q ≅ f'_* Q`. -/
theorem cechCohomologyPullback_congr {f' : X ⟶ Y} (h : f = f') :
    cechCohomologyPullback f n α =
      cechCohomologyPullback f' n (α ≫ (TopCat.Presheaf.pushforwardEq h Q).hom) := by
  subst h
  congr 1
  ext U
  simp [TopCat.Presheaf.pushforwardEq_hom_app]

section ModuleCat

variable {R : Type*} [Ring R] [HasColimitsOfShape (PointOpenCover X) (ModuleCat.{u} R)]
  [HasColimitsOfShape (PointOpenCover Y) (ModuleCat.{u} R)] {P : Y.Presheaf (ModuleCat.{u} R)}
  {Q : X.Presheaf (ModuleCat.{u} R)}
  (α : P ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q)

/-- **Pullback on elements.** For a presheaf of modules, the pullback on Čech cohomology sends the
image of a class `a` of a point-neighborhood cover `V` of `Y` to the image of its fixed-cover
pullback, a class of the inverse-image cover of `X`. -/
theorem cechCohomologyPullback_cechCohomologyι_app_apply (V : PointOpenCover Y)
    (a : ((cechComplexFunctor V.opens).obj P).homology n) :
    (cechCohomologyPullback f n α).hom
        (((cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n V).app P).hom a) =
      ((TauCeti.Topology.toCechCohomology (ModuleCat.{u} R) n
          (fun i ↦ (Opens.map f).obj (V.opens i)) (V.isOpenCover.comap f.hom)).app Q).hom
        ((HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map f) V.opens
          Q (fun _ _ ↦ inferInstance) α) n).hom a) :=
  (ConcreteCategory.comp_apply _ _ a).symm.trans
    ((ConcreteCategory.congr_hom (cechCohomologyι_app_comp_cechCohomologyPullback f n α V) a).trans
      (ConcreteCategory.comp_apply _ _ a))

end ModuleCat

end TopCat.Hom

namespace TopologicalSpace.Opens

variable (W : Opens X) (n : ℕ) (P : X.Presheaf A)
  [HasColimitsOfShape (PointOpenCover ((Opens.toTopCat X).obj W)) A]

/-- Restriction on Čech cohomology to an open subspace, using the subspace's own
point-neighborhood covers. The restricted presheaf evaluates on ambient open subsets. -/
def cechCohomologyRestrict :
    (TauCeti.Topology.cechCohomology X A n).obj P ⟶
      (TauCeti.Topology.cechCohomology ((Opens.toTopCat X).obj W) A n).obj
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  TopCat.Hom.cechCohomologyPullback W.inclusion' n
    (Functor.whiskerRight (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) P)

/-- Restriction to an open subspace is pullback along its inclusion, for the counit of the
adjunction between images and inverse images of opens. -/
theorem cechCohomologyRestrict_eq :
    cechCohomologyRestrict W n P = TopCat.Hom.cechCohomologyPullback W.inclusion' n
      (Functor.whiskerRight (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) P) :=
  (rfl)

/-- Restriction on cover-colimit cohomology agrees with fixed-cover restriction along
every small cover. In particular it is independent of refinement functions. -/
@[reassoc (attr := simp)]
theorem toCechCohomology_app_comp_cechCohomologyRestrict {ι : Type u}
    (U : ι → Opens X) (hU : IsOpenCover U) :
    (TauCeti.Topology.toCechCohomology A n U hU).app P ≫ cechCohomologyRestrict W n P =
      HomologicalComplex.homologyMap (cechComplexRestrict W U P) n ≫
        (TauCeti.Topology.toCechCohomology A n (fun i ↦ (Opens.map W.inclusion').obj (U i))
          (hU.comap W.inclusion'.hom)).app
          (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  by
    rw [cechCohomologyRestrict, cechComplexRestrict_eq]
    exact TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback
      W.inclusion' n _ U hU

/-- Open restriction commutes with every morphism of coefficient presheaves. -/
@[reassoc]
theorem cechCohomologyRestrict_naturality {Q : X.Presheaf A} (β : P ⟶ Q) :
    (TauCeti.Topology.cechCohomology X A n).map β ≫ cechCohomologyRestrict W n Q =
      cechCohomologyRestrict W n P ≫
        (TauCeti.Topology.cechCohomology ((Opens.toTopCat X).obj W) A n).map
          (Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op β) := by
  rw [cechCohomologyRestrict, cechCohomologyRestrict]
  apply TopCat.Hom.cechCohomologyPullback_naturality
  ext V
  exact (β.naturality
    (W.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op).symm

end TopologicalSpace.Opens
