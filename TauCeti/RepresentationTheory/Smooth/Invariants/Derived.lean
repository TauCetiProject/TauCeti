/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.RepresentationTheory.Smooth.Grothendieck
public import TauCeti.RepresentationTheory.Smooth.Invariants.CompactOpen
public import TauCeti.RepresentationTheory.Smooth.Invariants.Exact
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import TauCeti.RepresentationTheory.Smooth.Invariants.HomComplex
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
-- Exposed: the constructions for exact functors apply to this functor through its definition.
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

/-- The cohomology of `X^K` consists of the `K`-invariants of the cohomology of `X`. -/
noncomputable def derivedInvariantsCompHomologyFunctorIso (n : ℤ) :
    derivedInvariants.{w, w'} K hK ⋙ homologyFunctor _ n ≅
      homologyFunctor _ n ⋙ invariantsFunctor A K :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  (invariantsFunctor A K).mapDerivedCategoryCompHomologyFunctorIso n

/-- For a smooth representation `V` placed in degree `n`, the derived invariants are `V^K` placed in
degree `n`. -/
noncomputable def derivedInvariantsSingleFunctorIso (n : ℤ) :
    singleFunctor _ n ⋙ derivedInvariants.{w, w'} K hK ≅
      invariantsFunctor A K ⋙ singleFunctor _ n :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  (invariantsFunctor A K).mapDerivedCategorySingleFunctor n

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
-- Exposed for the same reason as `derivedInvariants`.
@[expose]
noncomputable def derivedInvariantsOfLE (h : K ≤ L) :
    derivedInvariants.{w, w'} L hL ⟶ derivedInvariants K hK :=
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  have := preservesFiniteColimits_invariantsFunctor.{w} L hL
  NatTrans.mapDerivedCategory (invariantsInclusion A h)

/-- The map `X^K ⟶ X^K` for `K ≤ K` is the identity. -/
@[simp]
theorem derivedInvariantsOfLE_refl : derivedInvariantsOfLE.{w, w'} hK hK le_rfl = 𝟙 _ := by
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  exact (congrArg NatTrans.mapDerivedCategory (invariantsInclusion_refl A K)).trans
    NatTrans.mapDerivedCategory_id

/-- The maps `X^M ⟶ X^L ⟶ X^K` for `K ≤ L ≤ M` compose. -/
@[reassoc (attr := simp)]
theorem derivedInvariantsOfLE_comp_derivedInvariantsOfLE (h : K ≤ L) (h' : L ≤ M) :
    derivedInvariantsOfLE.{w, w'} hL hM h' ≫ derivedInvariantsOfLE hK hL h =
      derivedInvariantsOfLE hK hM (h.trans h') := by
  have := preservesFiniteColimits_invariantsFunctor.{w} K hK
  have := preservesFiniteColimits_invariantsFunctor.{w} L hL
  have := preservesFiniteColimits_invariantsFunctor.{w} M hM
  exact (NatTrans.mapDerivedCategory_comp _ _).symm.trans
    (congrArg NatTrans.mapDerivedCategory (invariantsInclusion_comp A h' h))

end OfLE

end Invariants

section DerivedHom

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
  have : CompactSpace K.toOpenSubgroup := K.compactSpace_toSubgroup
  have := projective_ofMulAction_quotient.{u, v} K.toOpenSubgroup hK
  let P := (CochainComplex.singleFunctor _ 0).obj
    (SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ K.toSubgroup)))
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective _ 0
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

end DerivedHom

end TauCeti.SmoothRep
