/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom.Diagram
public import TauCeti.RepresentationTheory.Smooth.Invariants.Perfect
public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Exact
public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Transfer
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Derived Hom out of a tower, and admissibility at infinite level

Let `C` be an `A`-linear abelian category and let `F_K` be a tower of complexes of objects of `C`: a
covariant functor of the coset space `G ⧸ K`, for `K` a compact open subgroup of `G`. For an object
`M` of the derived category of `C`, the complexes `RHom(F_K, M)` are contravariant in `K`, and
`G` acts on their colimit

`X(M) = colim_K RHom(F_K, M)`.

This is an object of the derived category of smooth representations of `G`. The motivating example
is `F_K = RΓ_c(ℳ_K)` for the tower of local shtuka spaces of a group `G`, with the action of another
group `J`. There `C` is the category of smooth representations of `J`, and by the results of Fargues
and Scholze `X` is a Hecke operator between two strata.

The cohomology of `X(M)` in degree `n` is `colim_K Hom(F_K, M⟦n⟧)`, naturally in `M`, and there
is a canonical map `RHom(F_K, M) ⟶ X(M)^K` for every level `K` of pro-order invertible in `A`.

Suppose that the tower has a transfer in the derived category, such as the pullback maps of
compactly supported cohomology. Then `RHom(F_K, M) ≅ X(M)^K` for every level `K` of pro-order
invertible in `A`, for example for open pro-`p` subgroups if `p` is invertible in `A`. Under these
isomorphisms the transition maps of the tower become the inclusions `X(M)^L ⟶ X(M)^K`. If the `F_K`
are compact objects of the derived category of smooth representations of `J`, every open subgroup
of `J` contains a compact open subgroup of pro-order invertible in `A`, and `ρ` has perfect
invariants, it follows that `X(ρ)` has perfect invariants.

## Main definitions

* `TauCeti.LevelSystem.derivedHomColimit A F`: the functor `M ↦ X(M)`.
* `TauCeti.LevelSystem.derivedHomToInvariants F K hK`: the natural map `RHom(F_K, M) ⟶ X(M)^K`.
* `TauCeti.LevelSystem.derivedHomInvariantsIso S K hK`: the isomorphism `RHom(F_K, M) ≅ X(M)^K` for
  a tower with a transfer `S`.
* `TauCeti.LevelSystem.homologyDerivedHomColimitIso A F M n`: the cohomology of `X(M)` in degree `n`
  is `colim_K Hom(F_K, M⟦n⟧)`.

## Main results

* `TauCeti.LevelSystem.derivedHomToInvariants_comp_derivedInvariantsOfLE`: the transition maps of
  the tower induce the inclusions of invariants.
* `TauCeti.LevelSystem.homologyDerivedHomColimitIso_hom_naturality`: the description of the
  cohomology of `X(M)` is natural in `M`.
* `TauCeti.LevelSystem.homologyFunctor_map_derivedHomToInvariants_app`: on cohomology, the map
  `RHom(F_K, M) ⟶ X(M)^K` is the canonical map from `Hom(F_K, M⟦n⟧)` to the `K`-invariants of the
  colimit.
* `TauCeti.LevelSystem.isIso_derivedHomToInvariants`: descent from infinite level, for a tower with
  a transfer in the derived category.
* `TauCeti.LevelSystem.hasPerfectInvariants_derivedHomColimit_obj_iff`: for a tower with a transfer
  in the derived category, `X(M)` has perfect invariants exactly when `RHom(F_K, M)` is perfect for
  all `K` of invertible pro-order.
* `TauCeti.LevelSystem.hasPerfectInvariants_derivedHomColimit_obj`: let the tower have a transfer in
  the derived category, and let `F_K` be a compact object of the derived category of smooth
  representations of `J` for every `K` of invertible pro-order. If every open subgroup of `J`
  contains a compact open subgroup of pro-order invertible in `A`, then `X` sends complexes with
  perfect invariants to complexes with perfect invariants.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  Theorem IX.3.1 and the discussion after its proof, pp. 324–326.
-/

public section

open CategoryTheory Limits Opposite DerivedCategory

universe t w' w₁ w₂ w u v u'

namespace TauCeti.LevelSystem

section Basic

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  {C : Type u'} [Category.{max v w} C] [Abelian C] [Linear A C] [HasKInjectiveResolutions C]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{w'} (ModuleCat.{max v w} A)]
  [HasDerivedCategory.{w₁} (LevelSystem.{max v w} A G)]
  [HasDerivedCategory.{w₂} (SmoothRep.{max v w} A G)]
  (F : CosetSpaceCat G ⥤ CochainComplex C ℤ)

/-- **Derived Hom out of a tower, at infinite level.** For a tower `F_K` of complexes of objects
of `C`, the functor `M ↦ colim_K RHom(F_K, M)` from the derived category of `C` to that of smooth
representations of `G`. -/
-- Exposed: it is the composite of two functors, to which their API applies through the definition.
@[expose]
noncomputable def derivedHomColimit :
    DerivedCategory C ⥤ DerivedCategory (SmoothRep.{max v w} A G) :=
  derivedHomDiagram A F ⋙ (colimitFunctor.{max v w} A G).mapDerivedCategory

variable {A}

/-- The canonical map `RHom(F_K, M) ⟶ X(M)^K`, for `X(M) = colim_K RHom(F_K, M)` and a level `K` of
invertible pro-order, natural in `M`. -/
noncomputable def derivedHomToInvariants (K : CompactOpenSubgroup G)
    (hK : HasUnitProOrder A K.toSubgroup) :
    (derivedHom A C).obj (op (Q.obj (F.obj ⟨K⟩))) ⟶
      derivedHomColimit A F ⋙ SmoothRep.derivedInvariants K.toSubgroup hK :=
  have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} K.toSubgroup hK
  (derivedHomDiagramCompEvaluationIso A F ⟨K⟩).inv ≫
    Functor.whiskerLeft (derivedHomDiagram A F)
      (NatTrans.mapDerivedCategory (toColimitInvariantsNatTrans.{w} A K) ≫
        (Functor.mapDerivedCategoryCompIso _ _).inv)

/-- At `M`, the map `RHom(F_K, M) ⟶ X(M)^K` is induced by the canonical maps from the level `K` of a
level system to the `K`-invariants at infinite level, applied to the complex `RHom(F_•, M)` of level
systems. -/
theorem derivedHomToInvariants_app (K : CompactOpenSubgroup G)
    (hK : HasUnitProOrder A K.toSubgroup) (M : DerivedCategory C) :
    have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} K.toSubgroup hK
    (derivedHomToInvariants F K hK).app M =
      (derivedHomDiagramCompEvaluationIso A F ⟨K⟩).inv.app M ≫
        (NatTrans.mapDerivedCategory (toColimitInvariantsNatTrans.{w} A K)).app
            ((derivedHomDiagram A F).obj M) ≫
          (Functor.mapDerivedCategoryCompIso (colimitFunctor.{max v w} A G)
            (SmoothRep.invariantsFunctor A K.toSubgroup)).inv.app ((derivedHomDiagram A F).obj M) :=
  (rfl)

/-- **The transition maps of the tower are inclusions of invariants.** For `K ≤ L`, the map
`RHom(F_L, M) ⟶ RHom(F_K, M)` given by `F_K ⟶ F_L` corresponds to the map `X(M)^L ⟶ X(M)^K`. -/
@[reassoc]
theorem derivedHomToInvariants_comp_derivedInvariantsOfLE {K L : CompactOpenSubgroup G}
    (hK : HasUnitProOrder A K.toSubgroup) (hL : HasUnitProOrder A L.toSubgroup) (h : K ≤ L) :
    derivedHomToInvariants F L hL ≫ Functor.whiskerLeft (derivedHomColimit A F)
        (SmoothRep.derivedInvariantsOfLE (K := K.toSubgroup) (L := L.toSubgroup) hK hL h) =
      (derivedHom A C).map (Q.map (F.map (CosetSpaceCat.homMk (K := ⟨K⟩) (L := ⟨L⟩) 1
          fun k hk ↦ by simpa using h hk))).op ≫ derivedHomToInvariants F K hK := by
  have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} K.toSubgroup hK
  have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} L.toSubgroup hL
  let p : (⟨K⟩ : CosetSpaceCat G) ⟶ ⟨L⟩ := CosetSpaceCat.homMk 1 fun k hk ↦ by simpa using h hk
  -- The comparison of derived functors of composites is natural.
  have h₁ : (Functor.mapDerivedCategoryCompIso (colimitFunctor.{max v w} A G)
          (SmoothRep.invariantsFunctor A L.toSubgroup)).inv ≫
        Functor.whiskerLeft (colimitFunctor A G).mapDerivedCategory
          (NatTrans.mapDerivedCategory
            (SmoothRep.invariantsInclusion A (U := L.toSubgroup) (U' := K.toSubgroup) h)) =
      NatTrans.mapDerivedCategory (Functor.whiskerLeft (colimitFunctor A G)
          (SmoothRep.invariantsInclusion A (U := L.toSubgroup) (U' := K.toSubgroup) h)) ≫
        (Functor.mapDerivedCategoryCompIso (colimitFunctor.{max v w} A G)
          (SmoothRep.invariantsFunctor A K.toSubgroup)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (Functor.mapDerivedCategoryCompIso_hom_naturality_right _ _).symm
  -- The statement for level systems.
  have h₂ := congrArg NatTrans.mapDerivedCategory
    (toColimitInvariantsNatTrans_comp_invariantsInclusion.{w} (A := A) h)
  rw [NatTrans.mapDerivedCategory_comp, NatTrans.mapDerivedCategory_comp] at h₂
  ext M
  have h₁' := NatTrans.congr_app h₁ ((derivedHomDiagram A F).obj M)
  have h₂' := NatTrans.congr_app h₂ ((derivedHomDiagram A F).obj M)
  have h₃ : (derivedHomDiagramCompEvaluationIso A F ⟨L⟩).inv.app M ≫
        (NatTrans.mapDerivedCategory ((evaluation _ (ModuleCat.{max v w} A)).map p.op)).app
          ((derivedHomDiagram A F).obj M) =
      ((derivedHom A C).map (Q.map (F.map p)).op).app M ≫
        (derivedHomDiagramCompEvaluationIso A F ⟨K⟩).inv.app M := by
    rw [← Iso.app_inv, ← Iso.app_inv, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact derivedHomDiagramCompEvaluationIso_hom_app_naturality A F p M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₁' h₂'
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, derivedHomToInvariants_app]
  -- By definition, `derivedHomColimit` and `derivedInvariantsOfLE` are the functor and the
  -- transformation in `h₁'`.
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁')))).trans ?_
  rw [reassoc_of% h₂', reassoc_of% h₃]
  -- The same definitions, and the composite defining `derivedHomToInvariants F K hK`.
  rfl

end Basic

section Transfer

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  {C : Type u'} [Category.{max v w} C] [Abelian C] [Linear A C] [HasKInjectiveResolutions C]
  [HasDerivedCategory.{max v w} C] [HasDerivedCategory.{w'} (ModuleCat.{max v w} A)]
  [HasDerivedCategory.{w₁} (LevelSystem.{max v w} A G)]
  [HasDerivedCategory.{w₂} (SmoothRep.{max v w} A G)]
  {F : CosetSpaceCat G ⥤ CochainComplex C ℤ}

variable (A F) in
/-- The cohomology in degree `n` of `X(M) = colim_K RHom(F_K, M)` is the smooth representation
`colim_K Hom(F_K, M⟦n⟧)`, without any shift. -/
noncomputable def homologyDerivedHomColimitIso (M : DerivedCategory C) (n : ℤ) :
    (homologyFunctor _ n).obj ((derivedHomColimit A F).obj M) ≅
      (colimitFunctor A G).obj (ofLinearYoneda A (F ⋙ Q) (M⟦n⟧)) :=
  ((colimitFunctor.{max v w} A G).mapDerivedCategoryCompHomologyFunctorIso n).app _ ≪≫
    (colimitFunctor A G).mapIso (homologyDerivedHomDiagramIso A F M n)

variable (A F) in
/-- The description of the cohomology of `X(M)` is the exactness of the passage to infinite level,
followed by the description of the cohomology of `K ↦ RHom(F_K, M)`. -/
theorem homologyDerivedHomColimitIso_hom (M : DerivedCategory C) (n : ℤ) :
    (homologyDerivedHomColimitIso A F M n).hom =
      ((colimitFunctor.{max v w} A G).mapDerivedCategoryCompHomologyFunctorIso n).hom.app
          ((derivedHomDiagram A F).obj M) ≫
        (colimitFunctor A G).map (homologyDerivedHomDiagramIso A F M n).hom :=
  (rfl)

variable (A F) in
/-- The description of the cohomology of `X(M)` is natural in `M`: a morphism `g : M ⟶ M'` acts on
`colim_K Hom(F_K, M⟦n⟧)` by composition with `g⟦n⟧`. -/
@[reassoc]
theorem homologyDerivedHomColimitIso_hom_naturality {M M' : DerivedCategory C} (g : M ⟶ M')
    (n : ℤ) :
    (homologyFunctor (SmoothRep.{max v w} A G) n).map ((derivedHomColimit A F).map g) ≫
        (homologyDerivedHomColimitIso.{w', w₁, w₂, w} A F M' n).hom =
      (homologyDerivedHomColimitIso.{w', w₁, w₂, w} A F M n).hom ≫
        (colimitFunctor.{max v w} A G).map
          (Functor.whiskerLeft (F ⋙ Q).op ((linearYoneda A (DerivedCategory C)).map (g⟦n⟧'))) := by
  have h := ((colimitFunctor.{max v w} A
    G).mapDerivedCategoryCompHomologyFunctorIso n).hom.naturality ((derivedHomDiagram A F).map g)
  simp only [Functor.comp_map] at h
  -- By definition, `derivedHomColimit A F` is `derivedHomDiagram A F` followed by the derived
  -- functor of `colimitFunctor A G`.
  refine (congrArg (_ ≫ ·) (homologyDerivedHomColimitIso_hom A F M' n)).trans <|
    ((reassoc_of% h) _).trans ?_
  rw [homologyDerivedHomColimitIso_hom, ← Functor.map_comp,
    homologyDerivedHomDiagramIso_hom_naturality, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

variable (F) in
/-- **The canonical map on cohomology.** In degree `n`, the map `RHom(F_K, M) ⟶ X(M)^K` is the
canonical map `Hom(F_K, M⟦n⟧) ⟶ (colim_L Hom(F_L, M⟦n⟧))^K`. -/
theorem homologyFunctor_map_derivedHomToInvariants_app (K : CompactOpenSubgroup G)
    (hK : HasUnitProOrder A K.toSubgroup) (M : DerivedCategory C) (n : ℤ) :
    (homologyFunctor (ModuleCat.{max v w} A) n).map ((derivedHomToInvariants F K hK).app M) ≫
        (SmoothRep.derivedInvariantsCompHomologyFunctorIso.{max v w} K.toSubgroup hK n).hom.app
            ((derivedHomColimit A F).obj M) ≫
          (SmoothRep.invariantsFunctor.{max v w} A K.toSubgroup).map
            (homologyDerivedHomColimitIso.{w', w₁, w₂, w} A F M n).hom =
      (derivedHomHomologyLinearEquiv A (Q.obj (F.obj ⟨K⟩)) M n).toModuleIso.hom ≫
        (toColimitInvariantsNatTrans.{w} A K).app (ofLinearYoneda A (F ⋙ Q) (M⟦n⟧)) := by
  have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} K.toSubgroup hK
  let I := SmoothRep.invariantsFunctor.{max v w} A K.toSubgroup
  let D := (derivedHomDiagram A F).obj M
  let φ := (homologyDerivedHomDiagramIso A F M n).hom
  let e := (derivedHomDiagramCompEvaluationIso A F ⟨K⟩).app M
  have h₁ := Functor.homologyFunctor_map_mapDerivedCategoryCompIso_hom_app
    (colimitFunctor.{max v w} A G) I D n
  have h₂ := NatTrans.homologyFunctor_map_mapDerivedCategory_app
    (toColimitInvariantsNatTrans.{w} A K) D n
  have h₃ : ((colimitFunctor.{max v w} A
        G ⋙ I).mapDerivedCategoryCompHomologyFunctorIso n).hom.app D =
      (homologyFunctor _ n).map
          ((Functor.mapDerivedCategoryCompIso (colimitFunctor A G) I).inv.app D) ≫
        (I.mapDerivedCategoryCompHomologyFunctorIso n).hom.app _ ≫
          I.map (((colimitFunctor A G).mapDerivedCategoryCompHomologyFunctorIso n).hom.app D) := by
    rw [← h₁, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  calc
    _ = (homologyFunctor _ n).map (e.inv ≫
            (NatTrans.mapDerivedCategory (toColimitInvariantsNatTrans.{w} A K)).app D ≫
              (Functor.mapDerivedCategoryCompIso (colimitFunctor A G) I).inv.app D) ≫
          (I.mapDerivedCategoryCompHomologyFunctorIso n).hom.app _ ≫
            I.map (((colimitFunctor A G).mapDerivedCategoryCompHomologyFunctorIso n).hom.app D ≫
              (colimitFunctor A G).map φ) := by
      rw [derivedHomToInvariants_app, homologyDerivedHomColimitIso_hom,
        SmoothRep.derivedInvariantsCompHomologyFunctorIso_eq]
      -- `derivedHomColimit` is by definition `derivedHomDiagram` followed by a derived functor.
      rfl
    _ = (homologyFunctor _ n).map e.inv ≫
          (homologyFunctor _ n).map
            ((NatTrans.mapDerivedCategory (toColimitInvariantsNatTrans.{w} A K)).app D) ≫
          ((colimitFunctor A G ⋙ I).mapDerivedCategoryCompHomologyFunctorIso n).hom.app D ≫
          (colimitFunctor A G ⋙ I).map φ := by
      simp only [h₃, Functor.map_comp, Functor.comp_map, Category.assoc]
    _ = (homologyFunctor _ n).map e.inv ≫
          (((evaluation _ (ModuleCat.{max v w} A)).obj
            (op ⟨K⟩)).mapDerivedCategoryCompHomologyFunctorIso n).hom.app D ≫
          φ.app (op ⟨K⟩) ≫
            (toColimitInvariantsNatTrans.{w} A K).app (ofLinearYoneda A (F ⋙ Q) (M⟦n⟧)) := by
      rw [reassoc_of% h₂, ← NatTrans.naturality]
      -- Evaluation at `K` sends `φ` to `φ.app (op ⟨K⟩)` by definition.
      rfl
    _ = _ := by
      rw [homologyDerivedHomDiagramIso_hom_app]
      simp only [D, Category.assoc, Iso.hom_inv_id_app_assoc]
      exact ((homologyFunctor _ n).mapIso e).inv_hom_id_assoc _

/-- **Descent from infinite level.** If the tower `F_K` has a transfer in the derived category and
the pro-order of `K` is invertible in `A`, then `RHom(F_K, M) ⟶ X(M)^K` is an isomorphism. -/
theorem isIso_derivedHomToInvariants (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (K : CompactOpenSubgroup G) (hK : HasUnitProOrder A K.toSubgroup) :
    IsIso (derivedHomToInvariants F K hK) := by
  have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} K.toSubgroup hK
  refine (NatTrans.isIso_iff_isIso_app _).2 fun M ↦ ?_
  -- On cohomology, this is descent for the level system `K ↦ Hom(F_K, M⟦n⟧)`.
  have : IsIso ((NatTrans.mapDerivedCategory (toColimitInvariantsNatTrans.{w} A K)).app
      ((derivedHomDiagram A F).obj M)) := by
    refine (NatTrans.isIso_mapDerivedCategory_app_iff _ _).2 fun n ↦ ?_
    rw [NatTrans.isIso_app_iff_of_iso _ (homologyDerivedHomDiagramIso A F M n)]
    exact (S.homTrace A (M⟦n⟧)).isIso_toColimitInvariantsNatTrans_app hK
  have : IsIso ((Functor.mapDerivedCategoryCompIso (colimitFunctor.{max v w} A G)
      (SmoothRep.invariantsFunctor A K.toSubgroup)).inv.app ((derivedHomDiagram A F).obj M)) :=
    NatIso.inv_app_isIso _ _
  rw [derivedHomToInvariants_app]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ‹_› this)

/-- For a tower `F_K` with a transfer in the derived category and a level `K` of pro-order
invertible in `A`, the isomorphism `RHom(F_K, M) ≅ X(M)^K`, natural in `M`. -/
noncomputable def derivedHomInvariantsIso (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (K : CompactOpenSubgroup G) (hK : HasUnitProOrder A K.toSubgroup) :
    (derivedHom A C).obj (op (Q.obj (F.obj ⟨K⟩))) ≅
      derivedHomColimit A F ⋙ SmoothRep.derivedInvariants K.toSubgroup hK :=
  have := isIso_derivedHomToInvariants S K hK
  asIso (derivedHomToInvariants F K hK)

/-- The descent isomorphism is the canonical map `RHom(F_K, M) ⟶ X(M)^K`. -/
@[simp]
theorem derivedHomInvariantsIso_hom (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (K : CompactOpenSubgroup G) (hK : HasUnitProOrder A K.toSubgroup) :
    (derivedHomInvariantsIso S K hK).hom = derivedHomToInvariants F K hK :=
  (rfl)

open DerivedDeRham in
/-- For a tower `F_K` with a transfer in the derived category, `X(M)` has perfect invariants exactly
when `RHom(F_K, M)` is perfect for every level `K` of pro-order invertible in `A`. -/
theorem hasPerfectInvariants_derivedHomColimit_obj_iff (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (M : DerivedCategory C) :
    SmoothRep.HasPerfectInvariants.{max v w, w'} A G ((derivedHomColimit A F).obj M) ↔
      ∀ K : CompactOpenSubgroup G, HasUnitProOrder A K.toSubgroup →
        IsPerfect A (((derivedHom A C).obj (op (Q.obj (F.obj ⟨K⟩)))).obj M) :=
  (SmoothRep.hasPerfectInvariants_iff _).trans <| forall_congr' fun K ↦ forall_congr' fun hK ↦
    ObjectProperty.prop_iff_of_iso (IsPerfect A) ((derivedHomInvariantsIso S K hK).app M).symm

end Transfer

section SmoothRep

variable {A : Type u} [CommRing A] {G J : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [Group J] [TopologicalSpace J] [SeparatelyContinuousMul J]
  [HasDerivedCategory.{max u v} (SmoothRep.{max u v} A J)]
  [HasDerivedCategory.{w'} (ModuleCat.{max u v} A)]
  [HasDerivedCategory.{w₁} (LevelSystem.{max u v} A G)]
  [HasDerivedCategory.{w₂} (SmoothRep.{max u v} A G)]
  {F : CosetSpaceCat G ⥤ CochainComplex (SmoothRep.{max u v} A J) ℤ}

/-- **Admissibility at infinite level.** Let `F_K` be a tower of complexes of smooth representations
of `J` with a transfer in the derived category, such that `F_K` is a compact object for every `K` of
pro-order invertible in `A`. Suppose that every open subgroup of `J` contains a compact open
subgroup of pro-order invertible in `A`, which holds if `TauCeti.HasCofinalUnitProOrder A J`. If `ρ`
has perfect invariants, then so does the complex `X(ρ) = colim_K RHom(F_K, ρ)` of smooth
representations of `G`. -/
theorem hasPerfectInvariants_derivedHomColimit_obj (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (hJ : ∀ U : OpenSubgroup J, ∃ K : OpenSubgroup J,
      IsCompact (K : Set J) ∧ HasUnitProOrder A K ∧ K ≤ U)
    (hF : ∀ K : CompactOpenSubgroup G, HasUnitProOrder A K.toSubgroup →
      IsCompactForCoproducts (Q.obj (F.obj ⟨K⟩)))
    {ρ : DerivedCategory (SmoothRep.{max u v} A J)}
    (hρ : SmoothRep.HasPerfectInvariants.{max u v, w'} A J ρ) :
    SmoothRep.HasPerfectInvariants.{max u v, w'} A G ((derivedHomColimit A F).obj ρ) :=
  (hasPerfectInvariants_derivedHomColimit_obj_iff S ρ).2 fun K hK ↦
    (SmoothRep.hasPerfectInvariants_iff_forall_isCompactForCoproducts hJ ρ).1 hρ _ (hF K hK)

end SmoothRep

end TauCeti.LevelSystem
