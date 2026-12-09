/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.MayerVietoris
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Ordered
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Cone
public import TauCeti.Topology.Sheaves.KSheaf.Total

/-!
# Global sections compute compact-cover Čech hypercohomology

Let `F` be a K-presheaf of cochain complexes on a compact Hausdorff space `X` which satisfies the
first two homotopy K-sheaf axioms of Pardon (Definition A.2.5): `F(∅)` is acyclic, and the
Mayer–Vietoris map of every bicartesian square of compact sets is a quasi-isomorphism. No colimit
axiom and no boundedness of the complexes is assumed. This file proves **Pardon's Proposition
A.4.14**: the augmentations identify the cohomology of `F(X)` with the compact-cover Čech
hypercohomology of `F` in every degree
(`TopCat.KPresheaf.homologyIsoCompactCoverCechHypercohomology`). It is the statement through
which the virtual cochain complexes of implicit atlases, which are homotopy K-sheaves, are compared
with Čech cochains.

The heart is the statement for one cover
(`TopCat.KPresheaf.quasiIso_cechTotalComplexAugmentation_of_iUnion_eq_univ`): for every finite
family `W` of compact sets covering `X`, the augmentation `F(X) ⟶ Tot Č(W, F)` into the total Čech
complex is a quasi-isomorphism. Choosing an order on the members, consider for every compact set
`Y` the augmentation `F(Y) ⟶ Tot Čₒ(W, F(Y ∩ -))` into the total ordered Čech complex of the
restriction `F(Y ∩ -)`, and its mapping cone `G(Y)`.

* `G` satisfies the Mayer–Vietoris axiom. The ordered Čech complex of a finite family has finitely
  many nonzero terms, each a finite product of restrictions `Y ↦ F(Y ∩ M)`, which inherit the
  axiom from `F`; finite totals and mapping cones preserve it
  (`TopCat.KPresheaf.mayerVietorisProperty_totalComplex`,
  `TopCat.KPresheaf.quasiIso_mayerVietorisDesc_mappingConeFunctor`).
* `G(Y)` is acyclic when `Y` is contained in a member of `W`: then the augmented Čech complex of
  `F(Y ∩ -)` is contractible (`TauCeti.CategoryTheory.quasiIso_cechAugmentation_prod_of_hom`),
  so its total augmentation is a quasi-isomorphism
  (`TauCeti.CategoryTheory.quasiIso_cechTotalComplexAugmentation_of_quasiIso`).
* Hence `G(X)` is acyclic, local acyclicity being global for K-presheaves satisfying the first two
  axioms (`TopCat.KPresheaf.acyclic_obj_of_forall_le`, from the acyclicity of Čech cones
  `TopCat.KPresheaf.acyclic_cechCone_obj`). Since restriction to the strictly increasing tuples
  is a quasi-isomorphism `Tot Č(W, F) ⟶ Tot Čₒ(W, F)`, the augmentation `F(X) ⟶ Tot Č(W, F)` is
  a quasi-isomorphism.

The finite compact covers form a connected system, so the isomorphisms for all covers assemble
into the colimit (`TauCeti.CategoryTheory.homologyIsoCechHypercohomology`).

## Main results

* `TopCat.KPresheaf.quasiIso_cechTotalComplexAugmentation_of_iUnion_eq_univ`: the total Čech
  augmentation of a finite compact cover is a quasi-isomorphism.
* `TopCat.KPresheaf.homologyIsoCompactCoverCechHypercohomology`: `Hⁿ(F(X))` is the compact-cover
  Čech hypercohomology of `F` in degree `n`, with
  `TopCat.KPresheaf.homologyIsoCompactCoverCechHypercohomology_hom` identifying it with the
  augmentation of any finite compact cover.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A,
  Definitions A.2.5 and A.4.10 and Proposition A.4.14.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex CochainComplex
  HomologicalComplex₂ TauCeti.CategoryTheory TauCeti.Topology

universe u v' u'

namespace TopCat.KPresheaf

variable {X : TopCat.{u}} [T2Space X]

section Restriction

variable {A : Type*} [Category* A] (F : KPresheaf A X)

omit [T2Space X] in
/-- Two composites of restriction maps of a K-presheaf between the same compact sets agree. -/
private lemma map_comp_map_eq {K₁ K₂ K₃ K₄ : (Compacts X)ᵒᵖ} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₄)
    (f' : K₁ ⟶ K₃) (g' : K₃ ⟶ K₄) : F.map f ≫ F.map g = F.map f' ≫ F.map g' :=
  -- morphisms of compact sets are inclusions
  (F.map_opHomOfLE_comp_map_opHomOfLE (leOfHom f.unop) (leOfHom g.unop)).trans
    (F.map_opHomOfLE_comp_map_opHomOfLE (leOfHom f'.unop) (leOfHom g'.unop)).symm

/-- The restrictions `F(Y ∩ -)` of `F`, as a functor of the compact set `Y`. -/
private def restrictInfFunctor : (Compacts X)ᵒᵖ ⥤ KPresheaf A X where
  obj Y := F.restrictInf Y.unop
  map {Y Y'} f :=
    { app K := F.map (opHomOfLE (inf_le_inf_right K.unop (leOfHom f.unop)))
      naturality _ _ _ := map_comp_map_eq F _ _ _ _ }
  map_id Y := by
    ext K
    exact F.map_id _
  map_comp f g := by
    ext K
    exact F.map_comp _ _

/-- The isomorphism `F(K) ≅ F(K')` of a K-presheaf for equal compact sets `K = K'`. -/
private abbrev mapIsoOfEq {K K' : Compacts X} (h : K = K') : F.obj (op K) ≅ F.obj (op K') :=
  F.mapIso (eqToIso (congrArg op h.symm)).symm

variable [CompactSpace X]

/-- The restriction of `F` to the intersections with `X` is `F`. -/
private def restrictInfTopIso : F.restrictInf ⊤ ≅ F :=
  NatIso.ofComponents (fun K ↦ mapIsoOfEq F (top_inf_eq K.unop))
    fun _ ↦ map_comp_map_eq F _ _ _ _

/-- The sections of `F(Y ∩ -)` over `X`, as a functor of `Y`, are those of `F`. -/
private def restrictInfFunctorTopIso :
    F.restrictInfFunctor ⋙ (evaluation _ _).obj (op ⊤) ≅ F :=
  NatIso.ofComponents (fun Y ↦ mapIsoOfEq F (inf_top_eq Y.unop))
    fun _ ↦ map_comp_map_eq F _ _ _ _

/-- The values of `F(Y ∩ -)` at `M`, as a functor of `Y`, form the restriction `F(M ∩ -)`. -/
private def restrictInfFunctorEvalIso (M : Compacts X) :
    F.restrictInfFunctor ⋙ (evaluation _ _).obj (op M) ≅ F.restrictInf M :=
  NatIso.ofComponents (fun Y ↦ mapIsoOfEq F (inf_comm Y.unop M))
    fun _ ↦ map_comp_map_eq F _ _ _ _

/-- The restriction `F(Y ∩ -)` is the precomposition of `F` with the binary product with `Y`. -/
private def restrictInfIsoProd (Y : Compacts X) :
    F.restrictInf Y ≅ (prod.functor.obj Y).op ⋙ F :=
  NatIso.ofComponents (fun K ↦ mapIsoOfEq F (CompleteLattice.prod_eq_inf Y K.unop).symm)
    fun _ ↦ map_comp_map_eq F _ _ _ _

end Restriction

section Cech

variable [CompactSpace X] {C : Type u'} [Category.{v'} C] [Abelian C] [HasProducts.{u} C]
  [HasCoproducts.{0} C] (F : KPresheaf (CochainComplex C ℤ) X)
  {ι : Type u} (W : ι → Compacts X)

section Ordered

variable [LinearOrder ι]

/-- The ordered Čech bicomplexes `Čₒ(W, F(Y ∩ -))`, extended by zero, as a K-presheaf in `Y`. -/
private abbrev orderedCechBicomplex :
    KPresheaf (HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) X :=
  F.restrictInfFunctor ⋙ strictMonoCechComplexFunctor W ⋙
    ComplexShape.embeddingUpNat.extendFunctor (CochainComplex C ℤ)

/-- The augmentations `F(Y) ⟶ Tot Čₒ(W, F(Y ∩ -))`: the total Čech augmentation of `F(Y ∩ -)`
followed by restriction to the strictly increasing tuples. -/
private def orderedCechAugmentation :
    F.restrictInfFunctor ⋙ (evaluation _ _).obj (op ⊤) ⟶
      orderedCechBicomplex F W ⋙
        totalFunctor C (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) where
  app Y := cechTotalComplexAugmentation W isTerminalTop (F.restrictInfFunctor.obj Y) ≫
    total.map (HomologicalComplex.extendMap
      ((toStrictMonoCechComplex W).app (F.restrictInfFunctor.obj Y))
        ComplexShape.embeddingUpNat) (ComplexShape.up ℤ)
  naturality _ _ f :=
    -- both the total Čech augmentation and the restriction to strictly increasing tuples are
    -- natural in the coefficients
    (cechTotalComplexAugmentation_naturality_assoc W isTerminalTop _
      (F.restrictInfFunctor.map f) _).symm.trans <|
      (_ ≫= ((total.map_comp _ _ _).symm.trans <|
        (congrArg (total.map · (ComplexShape.up ℤ)) <|
          (HomologicalComplex.extendMap_comp _ _ _).symm.trans <|
            (congrArg (HomologicalComplex.extendMap · ComplexShape.embeddingUpNat)
              ((toStrictMonoCechComplex W).naturality _)).trans
                (HomologicalComplex.extendMap_comp _ _ _)).trans
          (total.map_comp _ _ _))).trans (Category.assoc _ _ _).symm

variable {F}

omit [HasCoproducts.{0} C] in
/-- The column `p` of the ordered Čech bicomplexes, the product over the strictly increasing
tuples `a` of the K-presheaves `Y ↦ F(Y ∩ W a₀ ∩ ⋯ ∩ W aₚ)`, satisfies the Mayer–Vietoris axiom
when `F` does. -/
private theorem mayerVietorisProperty_strictMonoCechComplexFunctor_eval [Finite ι]
    (hF : mayerVietorisProperty X C F) (p : ℕ) :
    mayerVietorisProperty X C (F.restrictInfFunctor ⋙ strictMonoCechComplexFunctor W ⋙
      HomologicalComplex.eval _ _ p) := by
  let c : Fan fun a : {a : Fin (p + 1) → ι // StrictMono a} ↦
      F.restrictInfFunctor ⋙ (evaluation _ _).obj (op (∏ᶜ fun j ↦ W (a.val j))) :=
    Fan.mk (F.restrictInfFunctor ⋙ strictMonoCechComplexFunctor W ⋙
      HomologicalComplex.eval _ _ p) fun a ↦
      { app Y := strictMonoCechComplexπ W (F.restrictInfFunctor.obj Y) a
        naturality _ _ f :=
          strictMonoCechComplexFunctor_map_f_π W (F.restrictInfFunctor.map f) p a }
  have hc : IsLimit c := evaluationJointlyReflectsLimits _ fun Y ↦
    (isLimitMapConeFanMkEquiv ((evaluation _ _).obj Y) _ _).symm
      (isLimitStrictMonoCechComplexFan W (F.restrictInfFunctor.obj Y) p)
  refine (mayerVietorisProperty X C).prop_of_isLimit_fan hc fun a ↦ ?_
  refine (mayerVietorisProperty X C).prop_of_iso (F.restrictInfFunctorEvalIso _).symm ?_
  exact (mayerVietorisProperty_iff _).2 fun _ _ _ _ h ↦
    have := (mayerVietorisProperty_iff _).1 hF (h.inf_left (∏ᶜ fun j ↦ W (a.val j)))
    quasiIso_mayerVietorisDesc_restrictInf _ h

/-- The total ordered Čech complexes `Y ↦ Tot Čₒ(W, F(Y ∩ -))` of a finite family satisfy the
Mayer–Vietoris axiom when `F` does: they are finite totals of finite products of restrictions of
`F`. -/
private theorem mayerVietorisProperty_orderedCechTotal [Finite ι]
    (hF : mayerVietorisProperty X C F) :
    mayerVietorisProperty X C (orderedCechBicomplex F W ⋙
      totalFunctor C (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) := by
  refine (mayerVietorisProperty X C).prop_of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
    (mayerVietorisProperty_totalComplex (orderedCechBicomplex F W) 0 (Nat.card ι)
      (fun Y p hp ↦ isZero_strictMonoCechComplexFunctor_obj_extend_X W _ p (by omega))
      fun p hp _ ↦ ?_)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
  -- the column `m` of the extension by zero is the term `m` of the ordered Čech complexes
  exact (mayerVietorisProperty X C).prop_of_iso
    (Functor.isoWhiskerLeft (F.restrictInfFunctor ⋙ strictMonoCechComplexFunctor W)
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso _ rfl)).symm
    (mayerVietorisProperty_strictMonoCechComplexFunctor_eval W hF m)

/-- The mapping cones `Y ↦ cone (F(Y) ⟶ Tot Čₒ(W, F(Y ∩ -)))` of a finite family satisfy the
Mayer–Vietoris axiom when `F` does. -/
private theorem mayerVietorisProperty_mappingConeFunctor_orderedCechAugmentation [Finite ι]
    (hF : mayerVietorisProperty X C F) :
    mayerVietorisProperty X C (NatTrans.mappingConeFunctor (F.orderedCechAugmentation W)) := by
  refine (mayerVietorisProperty_iff _).2 fun _ _ _ _ h ↦ ?_
  have := (mayerVietorisProperty_iff _).1
    ((mayerVietorisProperty X C).prop_of_iso F.restrictInfFunctorTopIso.symm hF) h
  have := (mayerVietorisProperty_iff _).1 (mayerVietorisProperty_orderedCechTotal W hF) h
  exact quasiIso_mayerVietorisDesc_mappingConeFunctor _ h

/-- **The local case.** At a compact set `Y` contained in a member of the finite family `W`, the
augmentation `F(Y) ⟶ Tot Čₒ(W, F(Y ∩ -))` is a quasi-isomorphism, for any `F`: the augmented Čech
complex of `F(Y ∩ -)` is contractible. -/
private theorem quasiIso_orderedCechAugmentation_app [Finite ι] {Y : Compacts X} {i : ι}
    (hY : Y ≤ W i) : QuasiIso ((F.orderedCechAugmentation W).app (op Y)) := by
  have : QuasiIso (cechAugmentation W isTerminalTop (F.restrictInfFunctor.obj (op Y))) :=
    (quasiIso_cechAugmentation_iff_of_iso W isTerminalTop _ (F.restrictInfIsoProd Y)).2
      (quasiIso_cechAugmentation_prod_of_hom W isTerminalTop F Y (homOfLE hY))
  have := quasiIso_cechTotalComplexAugmentation_of_quasiIso W isTerminalTop
    (F.restrictInfFunctor.obj (op Y))
  have := quasiIso_comp (cechTotalComplexAugmentation W isTerminalTop
    (F.restrictInfFunctor.obj (op Y))) (total.map (HomologicalComplex.extendMap
      ((toStrictMonoCechComplex W).app (F.restrictInfFunctor.obj (op Y)))
        ComplexShape.embeddingUpNat) (ComplexShape.up ℤ))
  exact this

end Ordered

/-- **Pardon, Proposition A.4.14, for one cover.** Let `F` be a K-presheaf of cochain complexes on
a compact Hausdorff space satisfying the first two homotopy K-sheaf axioms: `F(∅)` is acyclic and
the Mayer–Vietoris map of every bicartesian square of compact sets is a quasi-isomorphism. Then for
every finite family `W` of compact sets covering `X`, the augmentation `F(X) ⟶ Tot Č(W, F)` into
the total Čech complex is a quasi-isomorphism. -/
theorem quasiIso_cechTotalComplexAugmentation_of_iUnion_eq_univ (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h))
    [Finite ι] (hW : ⋃ i, (W i : Set X) = Set.univ) :
    QuasiIso (cechTotalComplexAugmentation W isTerminalTop F) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let : LinearOrder ι := LinearOrder.lift' e e.injective
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · -- for the empty family `X` is empty, so `F(X) = F(∅)` is acyclic and `Tot Č(W, F)` is zero
    have : IsEmpty X := Set.univ_eq_empty_iff.1 (hW.symm.trans (Set.iUnion_of_empty _))
    have htop : (⊤ : Compacts X) = ⊥ := by
      ext x
      exact isEmptyElim x
    refine quasiIso_of_acyclic _ (htop ▸ h₀) ?_
    exact acyclic_of_isZero _ (isZero_cechTotalComplexFunctor_obj W F)
  -- the mapping cones `G(Y)` of `F(Y) ⟶ Tot Čₒ(W, F(Y ∩ -))` satisfy the Mayer–Vietoris axiom
  -- and are acyclic at the compact sets contained in a member of `W`, hence everywhere
  let G := NatTrans.mappingConeFunctor (F.orderedCechAugmentation W)
  have hloc (i : ι) (Z : Compacts X) (hZ : Z ≤ W i) : (G.obj (op Z)).Acyclic :=
    (quasiIso_iff_acyclic_mappingCone _).1 (quasiIso_orderedCechAugmentation_app W hZ)
  have hG := (mayerVietorisProperty_iff _).1
    (mayerVietorisProperty_mappingConeFunctor_orderedCechAugmentation W
      ((mayerVietorisProperty_iff F).2 hF))
  have hGtop : (G.obj (op ⊤)).Acyclic :=
    acyclic_obj_of_forall_le (hloc i₀ ⊥ bot_le) hG (fun k ↦ W (e.symm k))
      (fun k ↦ hloc (e.symm k)) ⊤ fun x _ ↦ by
        obtain ⟨i, hx⟩ := Set.mem_iUnion.1 (hW ▸ Set.mem_univ x)
        exact Set.mem_iUnion.2 ⟨e i, by simpa using hx⟩
  -- so the augmentation of `F(X ∩ -) ≅ F` is a quasi-isomorphism
  have h₁ : QuasiIso (cechTotalComplexAugmentation W isTerminalTop (F.restrictInf ⊤)) :=
    (quasiIso_iff_comp_right (hφ' := quasiIso_total_map_extendMap_toStrictMonoCechComplex W
      (F.restrictInfFunctor.obj (op ⊤))) _ _).1 ((quasiIso_iff_acyclic_mappingCone _).2 hGtop)
  rw [← quasiIso_iff_comp_left (F.restrictInfTopIso.hom.app (op ⊤)),
    ← cechTotalComplexAugmentation_naturality]
  infer_instance

variable [HasColimitsOfShape (FiniteCompactCover X) C]

/-- **Pardon, Proposition A.4.14.** For a K-presheaf `F` of cochain complexes on a compact
Hausdorff space satisfying the first two homotopy K-sheaf axioms, `F(∅)` acyclic and the
Mayer–Vietoris maps quasi-isomorphisms, the augmentations identify the cohomology of `F(X)` with
the compact-cover Čech hypercohomology of `F` in every degree. -/
def homologyIsoCompactCoverCechHypercohomology (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h)) (n : ℤ) :
    (F.obj (op ⊤)).homology n ≅ (compactCoverCechHypercohomology X C n).obj F :=
  homologyIsoCechHypercohomology FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n
    isTerminalTop F fun U ↦
      quasiIso_cechTotalComplexAugmentation_of_iUnion_eq_univ F U.compacts h₀ hF U.iUnion_eq_univ

/-- The identification of the cohomology of `F(X)` with compact-cover Čech hypercohomology is the
map induced on cohomology by the augmentation into the total Čech complex of any finite compact
cover `U`, followed by the structure map of the colimit at `U`. -/
theorem homologyIsoCompactCoverCechHypercohomology_hom (h₀ : (F.obj (op ⊥)).Acyclic)
    (hF : ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      QuasiIso (F.mayerVietorisDesc h)) (n : ℤ) (U : FiniteCompactCover X) :
    (homologyIsoCompactCoverCechHypercohomology F h₀ hF n).hom =
      HomologicalComplex.homologyMap (cechTotalComplexAugmentation U.compacts isTerminalTop F) n ≫
        (cechHypercohomologyι FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h) n U).app F :=
  homologyIsoCechHypercohomology_hom _ _ n isTerminalTop F _ U

end Cech

end TopCat.KPresheaf
