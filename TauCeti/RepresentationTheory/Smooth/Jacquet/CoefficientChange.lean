/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Coinvariants.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic

/-!
# The Jacquet functor commutes with change of coefficients

Let `B` be a commutative algebra over the commutative ring `A`. The unnormalised Jacquet functor
`V ↦ V_N` commutes with the scalar extension `V ↦ B ⊗_A V` of smooth representations, by
`b ⊗ [v] ↦ [b ⊗ v]`. Neither flatness of `B` nor invertibility of any pro-order is needed. The
comparison is that of `TauCeti.SmoothRep.quotientToCoinvariantsExtendScalarsIso`, restricted along
`M → P ⧸ N`.

## Main definitions

* `TauCeti.SmoothRep.jacquetFunctorExtendScalarsIso`: the natural isomorphism
  `B ⊗_A V_N ≅ (B ⊗_A V)_N`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.2.
-/

public section

open CategoryTheory Representation
open scoped TensorProduct

namespace TauCeti.SmoothRep

universe w u v

variable {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B] {P M : Type*} [Group P]
  [TopologicalSpace P] [SeparatelyContinuousMul P] [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] (N : Subgroup P) [N.Normal] (φ : M →ₜ* P)

/-- **The Jacquet functor commutes with scalar extension**: the isomorphisms
`B ⊗_A V_N ≅ (B ⊗_A V)_N` of smooth representations of `M`, natural in the smooth representation
`V` of `P`. The algebra `B` need not be flat over `A`. -/
noncomputable def jacquetFunctorExtendScalarsIso :
    jacquetFunctor A N φ ⋙ extendScalars B ≅
      extendScalars.{w} B ⋙ jacquetFunctor B N φ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (quotientToCoinvariantsFunctor A N)
      (resFunctorExtendScalarsIso B ((QuotientTopGroup.mk N).comp φ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (quotientToCoinvariantsExtendScalarsIso B N)
      (resFunctor B ((QuotientTopGroup.mk N).comp φ)) ≪≫
    Functor.associator _ _ _

/-- The components of the comparison: `M` acts through `M → P ⧸ N`, scalar extension commutes with
this restriction, and the rest is `TauCeti.SmoothRep.quotientToCoinvariantsExtendScalarsIso`. -/
theorem jacquetFunctorExtendScalarsIso_hom_app (V : SmoothRep.{max v w} A P) :
    (jacquetFunctorExtendScalarsIso B N φ).hom.app V =
      (resFunctorExtendScalarsIso B ((QuotientTopGroup.mk N).comp φ)).hom.app
          ((quotientToCoinvariantsFunctor A N).obj V) ≫
        (resFunctor B ((QuotientTopGroup.mk N).comp φ)).map
          ((quotientToCoinvariantsExtendScalarsIso B N).hom.app V) :=
  -- The associators are identities, so both sides have the same underlying linear map.
  (rfl)

-- The evaluation lemmas are not `@[simp]`, like those of
-- `Rep.quotientToCoinvariantsExtendScalarsIso`: `simp` first rewrites the functor objects in the
-- types of their left sides.

/-- The comparison sends `b ⊗ [v]` to `[b ⊗ v]`. -/
theorem jacquetFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_mk
    (V : SmoothRep.{max v w} A P) (b : B) (v : V.obj) :
    ((jacquetFunctorExtendScalarsIso B N φ).hom.app V).hom.hom
        (b ⊗ₜ[A] Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      Coinvariants.mk ((V.obj.ρ.baseChange B).comp N.subtype) (b ⊗ₜ[A] v) := by
  rw [jacquetFunctorExtendScalarsIso_hom_app]
  -- The first factor is the identity of `B ⊗_A V_N`.
  exact congr(($(quotientToCoinvariantsExtendScalarsIso_hom_app_hom B N V)).hom
    (b ⊗ₜ[A] Coinvariants.mk (V.obj.ρ.comp N.subtype) v)).trans
      (Rep.quotientToCoinvariantsExtendScalarsIso_hom_app_hom_tmul_mk B N V.obj b v)

/-- The inverse of the comparison sends `[b ⊗ v]` to `b ⊗ [v]`. -/
theorem jacquetFunctorExtendScalarsIso_inv_app_hom_hom_apply_mk_tmul
    (V : SmoothRep.{max v w} A P) (b : B) (v : V.obj) :
    ((jacquetFunctorExtendScalarsIso B N φ).inv.app V).hom.hom
        (Coinvariants.mk ((V.obj.ρ.baseChange B).comp N.subtype) (b ⊗ₜ[A] v)) =
      b ⊗ₜ[A] Coinvariants.mk (V.obj.ρ.comp N.subtype) v := by
  rw [← jacquetFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_mk B N φ V b v]
  -- Composites and identities of smooth representations are those of the underlying linear maps.
  exact congr(($((jacquetFunctorExtendScalarsIso B N φ).hom_inv_id_app V)).hom.hom
    (b ⊗ₜ[A] Coinvariants.mk (V.obj.ρ.comp N.subtype) v))

end TauCeti.SmoothRep
