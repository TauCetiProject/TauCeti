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

Let `k` be a field and `G` a topological group in which the compact open subgroups of pro-order
invertible in `k` form a neighbourhood basis of `1`. The smooth dual `V ↦ V^∨` is then exact, so it
induces a contravariant functor `𝔻` of the unbounded derived category of smooth representations.
This file constructs `𝔻`, computes its homology, and proves that the natural map `X → 𝔻 𝔻 X` is an
isomorphism exactly when all homology representations of `X` are admissible.

## Main definitions

* `TauCeti.SmoothRep.derivedSmoothDual`: the functor `𝔻`.
* `TauCeti.SmoothRep.derivedSmoothDualCompHomologyFunctorIso`: `Hⁿ(𝔻 X) ≅ (H⁻ⁿ X)^∨`.
* `TauCeti.SmoothRep.derivedSmoothDualSingleIso`: the value of `𝔻` on a representation placed in
  one degree.
* `TauCeti.SmoothRep.derivedSmoothDualAdjunction`: the natural bijection
  `Hom(Y, 𝔻 X) ≃ Hom(X, 𝔻 Y)`, whose unit is the natural map `X → 𝔻 𝔻 X`.

## Main results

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

/-- The smooth dual functor preserves finite colimits, because it is a left adjoint. -/
instance preservesFiniteColimits_smoothDualFunctor {A : Type u} [CommRing A] {G : Type v} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] :
    PreservesFiniteColimits (smoothDualFunctor.{w} A G) :=
  have : PreservesColimitsOfSize.{0, 0} (smoothDualFunctor.{w} A G) :=
    (smoothDualAdjunction.{w} A G).leftAdjoint_preservesColimits
  inferInstance

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- The evaluation map `V → V^∨∨` of a smooth representation over a field, as the unit of the smooth
duality adjunction, is an isomorphism exactly when `V` is admissible, provided the compact open
subgroups of invertible pro-order form a neighbourhood basis of `1`. -/
theorem isIso_smoothDualAdjunction_unit_app_iff (hG : HasCofinalUnitProOrder k G)
    (V : SmoothRep.{max u w} k G) :
    IsIso ((smoothDualAdjunction.{w} k G).unit.app V) ↔ IsAdmissible V.obj.ρ := by
  refine (isIso_iff_mono_and_epi _).trans
    (((mono_iff_injective _).and (epi_iff_surjective _)).trans ?_)
  rw [smoothDualAdjunction_unit_app_hom_hom]
  exact V.obj.ρ.smoothDualEval_bijective_iff_isAdmissible hG

/-- Over a field, the smooth dual functor preserves finite limits when compact open subgroups of
invertible pro-order are cofinal. -/
theorem preservesFiniteLimits_smoothDualFunctor (hG : HasCofinalUnitProOrder k G) :
    PreservesFiniteLimits (smoothDualFunctor.{w} k G) :=
  have := preservesHomology_smoothDualFunctor.{w} hG
  (smoothDualFunctor.{w} k G).preservesFiniteLimits_of_preservesHomology

variable [HasDerivedCategory.{w₁} (SmoothRep.{max u w} k G)]
  [HasDerivedCategory.{w₂} (SmoothRep.{max u w} k G)ᵒᵖ] (hG : HasCofinalUnitProOrder k G)

/-- **Derived smooth duality** `𝔻` over a field: the contravariant functor of the unbounded derived
category of smooth representations that is induced by the exact functor `V ↦ V^∨`. -/
noncomputable def derivedSmoothDual :
    (DerivedCategory (SmoothRep.{max u w} k G))ᵒᵖ ⥤ DerivedCategory (SmoothRep.{max u w} k G) :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hG
  (smoothDualFunctor.{w} k G).mapDerivedCategoryLeftOp

/-- **The homology of the derived smooth dual**: `Hⁿ(𝔻 X)` is the smooth dual of `H⁻ⁿ(X)`,
naturally in `X`. -/
noncomputable def derivedSmoothDualCompHomologyFunctorIso (n : ℤ) :
    derivedSmoothDual.{w₁, w₂, w} hG ⋙ homologyFunctor _ n ≅
      (homologyFunctor _ (-n)).op ⋙ (smoothDualFunctor.{w} k G).leftOp :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hG
  (smoothDualFunctor.{w} k G).mapDerivedCategoryLeftOpCompHomologyFunctorIso n

/-- The derived smooth dual of a smooth representation `V` placed in degree `n` is `V^∨` placed in
degree `-n`. -/
noncomputable def derivedSmoothDualSingleIso (n : ℤ) (V : SmoothRep.{max u w} k G) :
    (derivedSmoothDual.{w₁, w₂, w} hG).obj (op ((singleFunctor _ n).obj V)) ≅
      (singleFunctor _ (-n)).obj (smoothDualObj V) :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hG
  (smoothDualFunctor.{w} k G).mapDerivedCategoryLeftOpSingleIso n V

/-- **Derived smooth duality is adjoint to itself on the right**: `Hom(Y, 𝔻 X) ≃ Hom(X, 𝔻 Y)`,
naturally in the unbounded complexes `X` and `Y`. The unit is the natural map `X → 𝔻 𝔻 X`. -/
noncomputable def derivedSmoothDualAdjunction :
    (derivedSmoothDual.{w₁, w₂, w} hG).rightOp ⊣ derivedSmoothDual.{w₁, w₂, w} hG :=
  have := preservesFiniteLimits_smoothDualFunctor.{w} hG
  (smoothDualAdjunction.{w} k G).mapDerivedCategoryLeftOp

/-- **Derived smooth biduality.** For an unbounded complex `X` of smooth representations over a
field, the natural map `X → 𝔻 𝔻 X` is an isomorphism exactly when every homology representation of
`X` is admissible, provided the compact open subgroups of invertible pro-order form a neighbourhood
basis of `1`. -/
theorem isIso_derivedSmoothDualAdjunction_unit_app_iff
    (X : DerivedCategory (SmoothRep.{max u w} k G)) :
    IsIso ((derivedSmoothDualAdjunction.{w₁, w₂, w} hG).unit.app X) ↔
      ∀ n : ℤ, IsAdmissible ((homologyFunctor (SmoothRep.{max u w} k G) n).obj X).obj.ρ := by
  have := preservesFiniteLimits_smoothDualFunctor.{w} hG
  exact ((smoothDualAdjunction.{w} k G).isIso_mapDerivedCategoryLeftOp_unit_app_iff X).trans
    (forall_congr' fun n ↦ isIso_smoothDualAdjunction_unit_app_iff.{w} hG _)

end TauCeti.SmoothRep
