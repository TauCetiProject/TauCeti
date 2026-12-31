/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Contravariant
public import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
public import TauCeti.RepresentationTheory.Smooth.Dual.Exact

/-!
# The smooth dual on the derived category

Let `k` be a field and `G` a topological group with a compact open subgroup of pro-order invertible
in `k`. The smooth dual `V ↦ V^∨` is then exact, so it induces a contravariant functor `𝔻` of the
unbounded derived category of smooth representations, which does not depend on the subgroup.
This file constructs `𝔻`, computes its homology, and proves that the natural map `X → 𝔻 𝔻 X` is an
isomorphism exactly when all homology representations of `X` are admissible.

## Main definitions

* `TauCeti.SmoothRep.derivedSmoothDual`: the functor `𝔻`.
* `TauCeti.SmoothRep.derivedSmoothDualFactors`: on complexes, `𝔻` is the smooth dual in each degree,
  with the degrees reversed.
* `TauCeti.SmoothRep.derivedSmoothDualCompHomologyFunctorIso`: `Hⁿ(𝔻 X) ≅ (H⁻ⁿ X)^∨`.
* `TauCeti.SmoothRep.derivedSmoothDualSingleIso`: the value of `𝔻` on a representation placed in
  one degree, naturally in the representation.
* `TauCeti.SmoothRep.derivedSmoothDualAdjunction`: the natural bijection
  `Hom(Y, 𝔻 X) ≃ Hom(X, 𝔻 Y)`, whose unit is the natural map `X → 𝔻 𝔻 X`.

## Main results

* `TauCeti.SmoothRep.derivedSmoothDualAdjunction_unit_app_Q_obj`: on complexes, the natural map
  `X → 𝔻 𝔻 X` is the evaluation map `V → V^∨∨` in each degree.
* `TauCeti.SmoothRep.isIso_derivedSmoothDualAdjunction_unit_app_iff`: the biduality criterion.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Chapter V, §1,
  Corollary V.1.4.
* J. Bernstein, *Representations of p-adic groups*, Chapter I, §2.2.
-/

public section

open CategoryTheory Limits Opposite Representation DerivedCategory

universe w₁ w₂ w u v

namespace TauCeti.SmoothRep

attribute [local instance] preservesFiniteLimits_leftOp preservesFiniteColimits_leftOp

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

variable [HasDerivedCategory.{w₁} (SmoothRep.{max u w} k G)]
  [HasDerivedCategory.{w₂} (SmoothRep.{max u w} k G)ᵒᵖ]
  {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder k U₀)

/-- **Derived smooth duality** `𝔻` over a field: the contravariant functor of the unbounded derived
category of smooth representations that is induced by the exact functor `V ↦ V^∨`. -/
noncomputable def derivedSmoothDual :
    (DerivedCategory (SmoothRep.{max u w} k G))ᵒᵖ ⥤ DerivedCategory (SmoothRep.{max u w} k G) :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
  (smoothDualFunctor.{w} k G).mapDerivedCategoryLeftOp

/-- On complexes, `𝔻` reverses the degrees and applies the smooth dual functor to each term. -/
noncomputable def derivedSmoothDualFactors :
    Q.op ⋙ derivedSmoothDual.{w₁, w₂, w} hU₀ hA ≅
      ((CochainComplex.opEquivalence (SmoothRep.{max u w} k G)).functor ⋙
        (smoothDualFunctor.{w} k G).leftOp.mapHomologicalComplex (.up ℤ)) ⋙ Q :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
  (smoothDualFunctor.{w} k G).mapDerivedCategoryLeftOpFactors

/-- **The homology of the derived smooth dual**: `Hⁿ(𝔻 X)` is the smooth dual of `H⁻ⁿ(X)`,
naturally in `X`. -/
noncomputable def derivedSmoothDualCompHomologyFunctorIso (n : ℤ) :
    derivedSmoothDual.{w₁, w₂, w} hU₀ hA ⋙ homologyFunctor _ n ≅
      (homologyFunctor _ (-n)).op ⋙ (smoothDualFunctor.{w} k G).leftOp :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
  (smoothDualFunctor.{w} k G).mapDerivedCategoryLeftOpCompHomologyFunctorIso n

/-- On a complex, `derivedSmoothDualCompHomologyFunctorIso` is the comparison
`CategoryTheory.ShortComplex.mapHomologyIso` for the opposite complex, followed by the smooth dual
of `CochainComplex.opEquivalenceCompHomologyFunctorIso`, up to the identifications of homology in
the derived category with homology of complexes. -/
@[simp]
theorem derivedSmoothDualCompHomologyFunctorIso_hom_app_op_Q_obj (n : ℤ)
    (K : CochainComplex (SmoothRep.{max u w} k G) ℤ) :
    haveI := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
    (derivedSmoothDualCompHomologyFunctorIso.{w₁, w₂, w} hU₀ hA n).hom.app (op (Q.obj K)) =
      (homologyFunctor (SmoothRep.{max u w} k G) n).map
          ((derivedSmoothDualFactors.{w₁, w₂, w} hU₀ hA).hom.app (op K)) ≫
        (homologyFunctorFactors (SmoothRep.{max u w} k G) n).hom.app _ ≫
          ((((CochainComplex.opEquivalence (SmoothRep.{max u w} k G)).functor.obj
            (op K)).sc n).mapHomologyIso (smoothDualFunctor.{w} k G).leftOp).hom ≫
            (smoothDualFunctor.{w} k G).leftOp.map
              ((CochainComplex.opEquivalenceCompHomologyFunctorIso
                  (SmoothRep.{max u w} k G) n).hom.app (op K) ≫
                ((homologyFunctorFactors (SmoothRep.{max u w} k G) (-n)).hom.app K).op) :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
  (smoothDualFunctor.{w} k G).mapDerivedCategoryLeftOpCompHomologyFunctorIso_hom_app_op_Q_obj n K

/-- The derived smooth dual of a smooth representation `V` placed in degree `n` is `V^∨` placed in
degree `-n`, naturally in `V`. -/
noncomputable def derivedSmoothDualSingleIso (n : ℤ) :
    (singleFunctor _ n).op ⋙ derivedSmoothDual.{w₁, w₂, w} hU₀ hA ≅
      (smoothDualFunctor.{w} k G).leftOp ⋙ singleFunctor _ (-n) :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
  (smoothDualFunctor.{w} k G).mapDerivedCategoryLeftOpSingleIso n

/-- `derivedSmoothDualSingleIso` is induced by an isomorphism of complexes: reverse the degrees of
the single complex (`CochainComplex.opEquivalenceSingleIso`), then apply the smooth dual to its only
nonzero term. -/
theorem derivedSmoothDualSingleIso_hom_app (n : ℤ) (V : (SmoothRep.{max u w} k G)ᵒᵖ) :
    (derivedSmoothDualSingleIso.{w₁, w₂, w} hU₀ hA n).hom.app V =
      (derivedSmoothDualFactors.{w₁, w₂, w} hU₀ hA).hom.app
          (op ((HomologicalComplex.single _ (.up ℤ) n).obj V.unop)) ≫
        Q.map (((smoothDualFunctor.{w} k G).leftOp.mapHomologicalComplex (.up ℤ)).map
            (CochainComplex.opEquivalenceSingleIso n V.unop).hom ≫
          (HomologicalComplex.singleMapHomologicalComplex (smoothDualFunctor.{w} k G).leftOp
            (.up ℤ) (-n)).hom.app V) :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
  (smoothDualFunctor.{w} k G).mapDerivedCategoryLeftOpSingleIso_hom_app n V

/-- **Derived smooth duality is adjoint to itself on the right**: `Hom(Y, 𝔻 X) ≃ Hom(X, 𝔻 Y)`,
naturally in the unbounded complexes `X` and `Y`. The unit is the natural map `X → 𝔻 𝔻 X`. -/
noncomputable def derivedSmoothDualAdjunction :
    (derivedSmoothDual.{w₁, w₂, w} hU₀ hA).rightOp ⊣ derivedSmoothDual.{w₁, w₂, w} hU₀ hA :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
  (smoothDualAdjunction.{w} k G).mapDerivedCategoryLeftOp

/-- **The derived biduality map on complexes.** At a complex `K` of smooth representations, the
natural map `K → 𝔻 𝔻 K` is the unit of `smoothDualAdjunction` in each degree, that is the evaluation
map `Representation.smoothDualEval` (`smoothDualAdjunction_unit_app_hom_hom`), up to the
identification of the terms in degrees `n` and `- -n` and the comparison
`derivedSmoothDualFactors`. -/
theorem derivedSmoothDualAdjunction_unit_app_Q_obj
    (K : CochainComplex (SmoothRep.{max u w} k G) ℤ) :
    (derivedSmoothDualAdjunction.{w₁, w₂, w} hU₀ hA).unit.app (Q.obj K) =
      Q.map (((smoothDualAdjunction.{w} k G).mapHomologicalComplex (.up ℤ)).unit.app K ≫
          ((smoothDualFunctor.{w} k G).leftOp.mapHomologicalComplex (.up ℤ)).map
            ((smoothDualFunctor.{w} k G).mapCochainComplexLeftOpRightOpIso.inv.app K)) ≫
        (derivedSmoothDualFactors.{w₁, w₂, w} hU₀ hA).inv.app
          (op (((smoothDualFunctor.{w} k G).leftOp.mapHomologicalComplex (.up ℤ)).obj
            ((CochainComplex.opEquivalence (SmoothRep.{max u w} k G)).functor.obj (op K)))) ≫
          (derivedSmoothDual.{w₁, w₂, w} hU₀ hA).map
            ((derivedSmoothDualFactors.{w₁, w₂, w} hU₀ hA).hom.app (op K)).op :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
  (smoothDualAdjunction.{w} k G).mapDerivedCategoryLeftOp_unit_app_Q_obj K

/-- **Derived smooth biduality.** For an unbounded complex `X` of smooth representations over a
field, the natural map `X → 𝔻 𝔻 X` is an isomorphism exactly when every homology representation of
`X` is admissible, provided that some compact open subgroup has invertible pro-order. -/
theorem isIso_derivedSmoothDualAdjunction_unit_app_iff
    (X : DerivedCategory (SmoothRep.{max u w} k G)) :
    IsIso ((derivedSmoothDualAdjunction.{w₁, w₂, w} hU₀ hA).unit.app X) ↔
      ∀ n : ℤ, IsAdmissible ((homologyFunctor (SmoothRep.{max u w} k G) n).obj X).obj.ρ := by
  have := preservesFiniteLimits_smoothDualFunctor.{w} hU₀ hA
  exact ((smoothDualAdjunction.{w} k G).isIso_mapDerivedCategoryLeftOp_unit_app_iff X).trans
    (forall_congr' fun n ↦ isIso_smoothDualAdjunction_unit_app_iff.{w} hU₀ hA _)

end TauCeti.SmoothRep
