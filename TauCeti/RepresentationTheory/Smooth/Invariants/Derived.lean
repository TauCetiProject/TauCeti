/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.RepresentationTheory.Smooth.Grothendieck
public import TauCeti.RepresentationTheory.Smooth.Invariants.CompactOpen
public import TauCeti.RepresentationTheory.Smooth.Invariants.Exact
public import TauCeti.RepresentationTheory.Smooth.Invariants.HomComplex
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import TauCeti.RepresentationTheory.Smooth.Projective

/-!
# Invariants on the derived category, at levels of invertible pro-order

Let `K` be a compact subgroup of a topological group `G` whose pro-order is invertible in the
commutative ring `A`. Then `V ↦ V^K` is an exact functor on smooth representations, so it induces a
functor `X ↦ X^K` on derived categories, computed by taking invariants in every degree of a complex.
If `K` is moreover open, this functor is `X ↦ RHom(A[G ⧸ K], X)`.

The constructions take the invertibility of the pro-order as an explicit argument, because the
exactness of `V ↦ V^K` depends on it.

## Main definitions

* `TauCeti.SmoothRep.derivedInvariants K hK`: the functor `X ↦ X^K` on derived categories.
* `TauCeti.SmoothRep.derivedInvariantsFactors`,
  `TauCeti.SmoothRep.derivedInvariantsCompHomologyFunctorIso`,
  `TauCeti.SmoothRep.derivedInvariantsSingleFunctorIso`: its values on complexes, its cohomology,
  and its values on representations placed in one degree.
* `TauCeti.SmoothRep.derivedInvariantsOfLE`: the map `X^L ⟶ X^K` for `K ≤ L`.
* `TauCeti.SmoothRep.derivedHomOfMulActionQuotientIso`: the isomorphism `RHom(A[G ⧸ K], X) ≅ X^K`,
  natural in `X`.

## Main results

* `TauCeti.SmoothRep.derivedInvariantsOfLE_app_Q_obj_comp_derivedInvariantsFactors_hom_app`,
  `TauCeti.SmoothRep.homologyFunctor_map_derivedInvariantsOfLE_app`: on complexes and on
  cohomology, the map `X^L ⟶ X^K` is given by the inclusions of invariants.
* `TauCeti.SmoothRep.derivedHomOfMulActionQuotientIso_hom_app_Q_obj`: the isomorphism
  `RHom(A[G ⧸ K], X) ≅ X^K` on complexes.
* `TauCeti.SmoothRep.derivedHom_map_cosetProjection_comp_derivedHomOfMulActionQuotientIso_hom`: for
  `K ≤ L`, the projection `A[G ⧸ K] ⟶ A[G ⧸ L]` corresponds to the map `X^L ⟶ X^K`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §V.1 and §V.7.
-/

public section

open CategoryTheory Limits Opposite Representation DerivedCategory

universe w w' u v t

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

section Invariants

variable [HasDerivedCategory.{t} (SmoothRep.{w} A G)] [HasDerivedCategory.{w'} (ModuleCat.{w} A)]

section

variable (K : Subgroup G) [CompactSpace K] (hK : HasUnitProOrder A K)

/-- For a compact subgroup `K` of invertible pro-order in `A`, the functor `X ↦ X^K` from the
derived category of smooth representations to that of `A`-modules induced by the exact functor of
`K`-invariants. -/
-- Exposed: the statements below that identify its structure maps with those of the derived functor
-- of an exact functor, such as `derivedInvariantsOfLE_eq`, only typecheck through this definition.
@[expose]
noncomputable def derivedInvariants :
    DerivedCategory (SmoothRep.{w} A G) ⥤ DerivedCategory (ModuleCat.{w} A) :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  (invariantsFunctor A K).mapDerivedCategory

/-- On complexes, `TauCeti.SmoothRep.derivedInvariants` takes invariants in every degree. -/
noncomputable def derivedInvariantsFactors :
    Q ⋙ derivedInvariants.{w, w'} K hK ≅
      (invariantsFunctor.{w} A K).mapHomologicalComplex (.up ℤ) ⋙ Q :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  (invariantsFunctor A K).mapDerivedCategoryFactors

/-- The values of `X ↦ X^K` on complexes are those of the derived functor of the exact functor of
`K`-invariants. -/
theorem derivedInvariantsFactors_eq :
    have := preservesFiniteColimits_invariantsFunctor.{w} K hK
    derivedInvariantsFactors.{w, w'} K hK = (invariantsFunctor A K).mapDerivedCategoryFactors :=
  (rfl)

/-- The cohomology of `X^K` consists of the `K`-invariants of the cohomology of `X`. -/
noncomputable def derivedInvariantsCompHomologyFunctorIso (n : ℤ) :
    derivedInvariants.{w, w'} K hK ⋙ homologyFunctor _ n ≅
      homologyFunctor _ n ⋙ invariantsFunctor A K :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  (invariantsFunctor A K).mapDerivedCategoryCompHomologyFunctorIso n

/-- The description of the cohomology of `X^K` is the one for the derived functor of the exact
functor of `K`-invariants. -/
theorem derivedInvariantsCompHomologyFunctorIso_eq (n : ℤ) :
    have := preservesFiniteColimits_invariantsFunctor.{w} K hK
    derivedInvariantsCompHomologyFunctorIso.{w, w'} K hK n =
      (invariantsFunctor A K).mapDerivedCategoryCompHomologyFunctorIso n :=
  (rfl)

/-- For a smooth representation `V` placed in degree `n`, the derived invariants are `V^K` placed in
degree `n`. -/
noncomputable def derivedInvariantsSingleFunctorIso (n : ℤ) :
    singleFunctor _ n ⋙ derivedInvariants.{w, w'} K hK ≅
      invariantsFunctor A K ⋙ singleFunctor _ n :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  (invariantsFunctor A K).mapDerivedCategorySingleFunctor n

/-- The values of `X ↦ X^K` on representations placed in degree `n` are those of the derived functor
of the exact functor of `K`-invariants. -/
theorem derivedInvariantsSingleFunctorIso_eq (n : ℤ) :
    have := preservesFiniteColimits_invariantsFunctor.{w} K hK
    derivedInvariantsSingleFunctorIso.{w, w'} K hK n =
      (invariantsFunctor A K).mapDerivedCategorySingleFunctor n :=
  (rfl)

/-- The functor `X ↦ X^K` commutes with shifts. -/
noncomputable instance : (derivedInvariants.{w, w'} K hK).CommShift ℤ :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  inferInstanceAs ((invariantsFunctor A K).mapDerivedCategory.CommShift ℤ)

/-- The functor `X ↦ X^K` is triangulated. -/
instance : (derivedInvariants.{w, w'} K hK).IsTriangulated :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  inferInstanceAs ((invariantsFunctor A K).mapDerivedCategory.IsTriangulated)

end

section OfLE

variable {K L M : Subgroup G} [CompactSpace K] [CompactSpace L] [CompactSpace M]
  (hK : HasUnitProOrder A K) (hL : HasUnitProOrder A L) (hM : HasUnitProOrder A M)

/-- For `K ≤ L`, the map `X^L ⟶ X^K` induced by the inclusions of invariants, natural in the object
`X` of the derived category. -/
noncomputable def derivedInvariantsOfLE (h : K ≤ L) :
    derivedInvariants.{w, w'} L hL ⟶ derivedInvariants K hK :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  have := preservesFiniteColimits_invariantsFunctor.{w} L hL
  NatTrans.mapDerivedCategory (invariantsInclusion A h)

/-- The map `X^L ⟶ X^K` is the transformation of derived functors induced by the inclusions of
invariants. -/
theorem derivedInvariantsOfLE_eq (h : K ≤ L) :
    have := preservesFiniteColimits_invariantsFunctor.{w} K hK
    have := preservesFiniteColimits_invariantsFunctor.{w} L hL
    derivedInvariantsOfLE.{w, w'} hK hL h = NatTrans.mapDerivedCategory (invariantsInclusion A h) :=
  (rfl)

/-- The map `X^K ⟶ X^K` for `K ≤ K` is the identity. -/
@[simp]
theorem derivedInvariantsOfLE_refl : derivedInvariantsOfLE.{w, w'} hK hK le_rfl = 𝟙 _ := by
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  rw [derivedInvariantsOfLE_eq, invariantsInclusion_refl]
  -- It remains to unfold `derivedInvariants K hK`, the functor whose identity is on the right.
  exact NatTrans.mapDerivedCategory_id

/-- The maps `X^M ⟶ X^L ⟶ X^K` for `K ≤ L ≤ M` compose. -/
@[reassoc (attr := simp)]
theorem derivedInvariantsOfLE_comp_derivedInvariantsOfLE (h : K ≤ L) (h' : L ≤ M) :
    derivedInvariantsOfLE.{w, w'} hL hM h' ≫ derivedInvariantsOfLE hK hL h =
      derivedInvariantsOfLE hK hM (h.trans h') := by
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  have := preservesFiniteColimits_invariantsFunctor.{w} L hL
  have := preservesFiniteColimits_invariantsFunctor.{w} M hM
  rw [derivedInvariantsOfLE_eq, derivedInvariantsOfLE_eq, derivedInvariantsOfLE_eq,
    ← invariantsInclusion_comp A h' h]
  -- It remains to unfold `derivedInvariants` in the types of the morphisms.
  exact (NatTrans.mapDerivedCategory_comp _ _).symm

/-- On a complex, the map `X^L ⟶ X^K` is the inclusion of invariants in every degree. -/
@[reassoc]
theorem derivedInvariantsOfLE_app_Q_obj_comp_derivedInvariantsFactors_hom_app (h : K ≤ L)
    (X : CochainComplex (SmoothRep.{w} A G) ℤ) :
    (derivedInvariantsOfLE.{w, w'} hK hL h).app (Q.obj X) ≫
        (derivedInvariantsFactors K hK).hom.app X =
      (derivedInvariantsFactors L hL).hom.app X ≫
        Q.map ((NatTrans.mapHomologicalComplex (invariantsInclusion A h) (.up ℤ)).app X) := by
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  have := preservesFiniteColimits_invariantsFunctor.{w} L hL
  have h' := NatTrans.mapDerivedCategory_app_Q_obj (invariantsInclusion.{w} A h) X
  rw [← Category.assoc, ← Iso.app_inv, Iso.eq_comp_inv] at h'
  rw [derivedInvariantsOfLE_eq, derivedInvariantsFactors_eq, derivedInvariantsFactors_eq]
  -- It remains to unfold `derivedInvariants` in the types of the morphisms.
  exact h'

/-- On cohomology, the map `X^L ⟶ X^K` is the inclusion `Hⁿ(X)^L ⟶ Hⁿ(X)^K`. -/
@[reassoc]
theorem homologyFunctor_map_derivedInvariantsOfLE_app (h : K ≤ L)
    (X : DerivedCategory (SmoothRep.{w} A G)) (n : ℤ) :
    (homologyFunctor _ n).map ((derivedInvariantsOfLE.{w, w'} hK hL h).app X) ≫
        (derivedInvariantsCompHomologyFunctorIso K hK n).hom.app X =
      (derivedInvariantsCompHomologyFunctorIso L hL n).hom.app X ≫
        (invariantsInclusion A h).app ((homologyFunctor _ n).obj X) := by
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  have := preservesFiniteColimits_invariantsFunctor.{w} L hL
  rw [derivedInvariantsOfLE_eq, derivedInvariantsCompHomologyFunctorIso_eq,
    derivedInvariantsCompHomologyFunctorIso_eq]
  -- It remains to unfold `derivedInvariants` in the types of the morphisms.
  exact NatTrans.homologyFunctor_map_mapDerivedCategory_app (invariantsInclusion.{w} A h) X n

/-- For a smooth representation `V` placed in degree `n`, the map `X^L ⟶ X^K` is the inclusion
`V^L ⟶ V^K` placed in degree `n`. -/
@[reassoc]
theorem derivedInvariantsOfLE_app_singleFunctor_obj_comp_derivedInvariantsSingleFunctorIso_hom_app
    (h : K ≤ L) (V : SmoothRep.{w} A G) (n : ℤ) :
    (derivedInvariantsOfLE.{w, w'} hK hL h).app ((singleFunctor _ n).obj V) ≫
        (derivedInvariantsSingleFunctorIso K hK n).hom.app V =
      (derivedInvariantsSingleFunctorIso L hL n).hom.app V ≫
        (singleFunctor _ n).map ((invariantsInclusion A h).app V) := by
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  have := preservesFiniteColimits_invariantsFunctor.{w} L hL
  have h' := NatTrans.mapDerivedCategory_app_singleFunctor_obj (invariantsInclusion.{w} A h) V n
  rw [← Category.assoc, ← Iso.app_inv, Iso.eq_comp_inv] at h'
  rw [derivedInvariantsOfLE_eq, derivedInvariantsSingleFunctorIso_eq,
    derivedInvariantsSingleFunctorIso_eq]
  -- It remains to unfold `derivedInvariants` in the types of the morphisms.
  exact h'

end OfLE

end Invariants

section DerivedHom

/-- For a compact open subgroup `K` of invertible pro-order in `A`, the representation `A[G ⧸ K]`
placed in degree zero is a K-projective complex. -/
theorem isKProjective_singleFunctor_ofMulAction_quotient (K : CompactOpenSubgroup G)
    (hK : HasUnitProOrder A K.toSubgroup) :
    ((CochainComplex.singleFunctor _ 0).obj
      (SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ K.toSubgroup)))).IsKProjective :=
  have : CompactSpace K.toOpenSubgroup := K.compactSpace_toSubgroup
  have := projective_ofMulAction_quotient.{u, v} K.toOpenSubgroup hK
  CochainComplex.isKProjective_of_projective _ 0

variable [HasDerivedCategory.{t} (SmoothRep.{max u v} A G)]
  [HasDerivedCategory.{w'} (ModuleCat.{max u v} A)]
  (K : CompactOpenSubgroup G) (hK : HasUnitProOrder A K.toSubgroup)

/-- **The representation `A[G ⧸ K]` represents derived invariants**: for a compact open subgroup `K`
of invertible pro-order in `A`, there is an isomorphism `RHom(A[G ⧸ K], X) ≅ X^K`, natural in the
object `X` of the derived category of smooth representations. -/
noncomputable def derivedHomOfMulActionQuotientIso :
    (derivedHom A (SmoothRep.{max u v} A G)).obj (op ((singleFunctor _ 0).obj
        (SmoothRep.of (ofMulAction A G (G ⧸ K.toSubgroup))))) ≅
      derivedInvariants K.toSubgroup hK :=
  let P := (CochainComplex.singleFunctor _ 0).obj
    (SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ K.toSubgroup)))
  have : P.IsKProjective := isKProjective_singleFunctor_ofMulAction_quotient K hK
  let e : (derivedHom A _).obj (op (Q.obj P)) ≅ derivedInvariants K.toSubgroup hK :=
    Localization.liftNatIso Q (HomologicalComplex.quasiIso (SmoothRep.{max u v} A G) (.up ℤ))
      (Q ⋙ (derivedHom A _).obj (op (Q.obj P)))
      (Q ⋙ derivedInvariants K.toSubgroup hK) _ _
      (NatIso.ofComponents (F := Q ⋙ (derivedHom A _).obj (op (Q.obj P)))
          (G := (linearHomComplexFunctor A).obj (op P) ⋙ Q)
          (fun X ↦ derivedHomQObjIsoOfIsKProjective A P X)
          (fun ψ ↦ derivedHomQObjIsoOfIsKProjective_hom_naturality_right A P ψ) ≪≫
        Functor.isoWhiskerRight (linearHomComplexOfMulActionQuotientIso A K.toOpenSubgroup) Q ≪≫
        (derivedInvariantsFactors K.toSubgroup hK).symm)
  (derivedHom A _).mapIso ((singleFunctorIsoCompQ _ 0).app _).symm.op ≪≫ e

/-- On a complex `X`, the isomorphism `RHom(A[G ⧸ K], X) ≅ X^K` is computed by the isomorphism of
`Hom^•(A[G ⧸ K], X)` with the complex of `K`-invariants, which evaluates cochains at the coset
`K`. -/
theorem derivedHomOfMulActionQuotientIso_hom_app_Q_obj (X : CochainComplex (SmoothRep A G) ℤ) :
    have := isKProjective_singleFunctor_ofMulAction_quotient K hK
    (derivedHomOfMulActionQuotientIso K hK).hom.app (Q.obj X) ≫
        (derivedInvariantsFactors K.toSubgroup hK).hom.app X =
      ((derivedHom A _).map ((singleFunctorIsoCompQ _ 0).inv.app
          (SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ K.toSubgroup)))).op).app (Q.obj X) ≫
        (derivedHomQObjIsoOfIsKProjective A ((CochainComplex.singleFunctor _ 0).obj
          (SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ K.toSubgroup)))) X).hom ≫
          Q.map ((linearHomComplexOfMulActionQuotientIso A K.toOpenSubgroup).hom.app X) := by
  have := isKProjective_singleFunctor_ofMulAction_quotient K hK
  simp only [Functor.comp_obj, derivedHomOfMulActionQuotientIso, Iso.op_symm, Functor.mapIso_symm,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv, Iso.app_inv,
    Localization.liftNatIso_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Localization.liftNatTrans_app, Localization.Lifting.compLeft_iso, Iso.refl_hom,
    NatTrans.id_app, Functor.whiskerRight_app, Iso.refl_inv, Category.comp_id, Category.id_comp,
    Category.assoc, Iso.inv_hom_id_app]
  -- On the left, `derivedHomQObjIsoOfIsKProjective` is the component at `X` of a
  -- `NatIso.ofComponents`. The source functor of that isomorphism is the expected one only after
  -- unfolding `⋙`, so `NatIso.ofComponents_hom_app` does not apply as a rewrite.
  rfl

variable {K} {L : CompactOpenSubgroup G} (hL : HasUnitProOrder A L.toSubgroup)

/-- For `K ≤ L`, the projection `A[G ⧸ K] ⟶ A[G ⧸ L]` induces the map `X^L ⟶ X^K`. -/
@[reassoc]
theorem derivedHom_map_cosetProjection_comp_derivedHomOfMulActionQuotientIso_hom
    (h : K.toSubgroup ≤ L.toSubgroup) :
    (derivedHom A (SmoothRep.{max u v} A G)).map ((singleFunctor (SmoothRep.{max u v} A G) 0).map
        (ObjectProperty.homMk (Rep.ofHom (cosetProjection A h)) :
          SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ K.toSubgroup)) ⟶
            SmoothRep.of (ofMulAction A G (G ⧸ L.toSubgroup)))).op ≫
      (derivedHomOfMulActionQuotientIso K hK).hom =
    (derivedHomOfMulActionQuotientIso L hL).hom ≫ derivedInvariantsOfLE hK hL h := by
  have := isKProjective_singleFunctor_ofMulAction_quotient K hK
  have := isKProjective_singleFunctor_ofMulAction_quotient L hL
  let π : SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ K.toSubgroup)) ⟶
    SmoothRep.of (ofMulAction A G (G ⧸ L.toSubgroup)) :=
      ObjectProperty.homMk (Rep.ofHom (cosetProjection A h))
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso _ (.up ℤ)) fun X ↦ ?_
  have h₁ : Q.map (linearHomComplexPrecomp A ((CochainComplex.singleFunctor _ 0).map π) X) ≫
        Q.map ((linearHomComplexOfMulActionQuotientIso A K.toOpenSubgroup).hom.app X) =
      Q.map ((linearHomComplexOfMulActionQuotientIso A L.toOpenSubgroup).hom.app X) ≫
        Q.map ((NatTrans.mapHomologicalComplex (invariantsInclusion A h) (.up ℤ)).app X) := by
    -- `linearHomComplexPrecomp` is by definition the action of `linearHomComplexFunctor` on maps.
    exact (Q.map_comp _ _).symm.trans <| (congrArg (Q.map ·) <| NatTrans.congr_app
      (linearHomComplexOfMulActionQuotientIso_hom_naturality_cosetProjection A
        (U := L.toOpenSubgroup) (U' := K.toOpenSubgroup) h) X).trans (Q.map_comp _ _)
  have h₂ := derivedHomQObjIsoOfIsKProjective_hom_naturality_left A
    ((CochainComplex.singleFunctor _ 0).map π) X
  have h₃ := congrArg (fun f ↦ ((derivedHom A _).map f.op).app (Q.obj X))
    ((singleFunctorIsoCompQ (SmoothRep.{max u v} A G) 0).inv.naturality π)
  have hK' := derivedHomOfMulActionQuotientIso_hom_app_Q_obj K hK X
  have hL' := derivedHomOfMulActionQuotientIso_hom_app_Q_obj L hL X
  rw [← cancel_mono ((derivedInvariantsFactors K.toSubgroup hK).hom.app X)]
  simp only [NatTrans.comp_app, Category.assoc, op_comp, Functor.map_comp, Functor.comp_map]
    at h₃ hK' hL' ⊢
  rw [hK', derivedInvariantsOfLE_app_Q_obj_comp_derivedInvariantsFactors_hom_app,
    reassoc_of% hL']
  -- Paste the three commutative squares.
  exact (CommSq.vert_comp ⟨h₃.symm⟩ (CommSq.vert_comp ⟨h₂⟩ ⟨h₁⟩)).w.trans <|
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end DerivedHom

end TauCeti.SmoothRep
