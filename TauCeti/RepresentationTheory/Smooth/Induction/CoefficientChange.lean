/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import TauCeti.RepresentationTheory.Smooth.CompactInduction.CoefficientChange
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Comparison

/-!
# Smooth induction and parabolic induction commute with change of coefficients

Let `H` be a subgroup of a topological group `G` such that `G ⧸ H` is compact and Hausdorff and
`G → G ⧸ H` has a continuous section. If `G` is locally profinite and `H` is closed, there is a
section by `Subgroup.exists_continuous_section_of_weaklyLocallyCompactSpace`. Let `B` be a
commutative algebra over `A`, and let `σ` be a smooth representation of `H` over `A`. Then

`B ⊗_A Ind_H^G(σ) ≅ Ind_H^G(B ⊗_A σ)`

by `b ⊗ f ↦ (g ↦ b ⊗ f(g))`, naturally in `σ`. Since `G ⧸ H` is compact, this is the statement for
compact induction. The algebra `B` need not be flat over `A`. Unnormalised parabolic induction is
the composite of an inflation and a smooth induction, so it commutes with scalar extension too.

## Main definitions

* `TauCeti.SmoothRep.indFunctorExtendScalarsIso`: the natural isomorphism for smooth induction.
* `TauCeti.SmoothRep.parabolicIndExtendScalarsIso`: the natural isomorphism for unnormalised
  parabolic induction.

## References

* M.-F. Vignéras, *Représentations `l`-modulaires d'un groupe réductif `p`-adique avec `l ≠ p`*,
  Progress in Mathematics 137, Birkhäuser (1996), Ch. I §5, for
  smooth and compact induction over general coefficient rings.
-/

public section

open CategoryTheory Representation
open scoped TensorProduct

namespace TauCeti.SmoothRep

universe u b v v' w

variable {A : Type u} [CommRing A] (B : Type b) [CommRing B] [Algebra A B] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

-- The evaluation lemmas below are not `@[simp]`, as those for `indFunctor`: `simp` first normalizes
-- the functor objects in the types of their left sides.

section Induction

variable {H : Subgroup G} [CompactSpace (G ⧸ H)] [T2Space (G ⧸ H)]
  (hs : ∃ s : G ⧸ H → G, Continuous s ∧ ∀ q, (s q : G ⧸ H) = q)

/-- **Smooth induction commutes with scalar extension** if `G ⧸ H` is compact and Hausdorff and
`G → G ⧸ H` has a continuous section: the isomorphisms `B ⊗_A Ind_H^G(σ) ≅ Ind_H^G(B ⊗_A σ)`,
natural in the smooth representation `σ` of `H`. The algebra `B` need not be flat over `A`. -/
noncomputable def indFunctorExtendScalarsIso :
    indFunctor.{u, v, max b w} A H ⋙ extendScalars.{max v w} B ≅
      extendScalars.{max v w} B ⋙ indFunctor.{b, v, max b w} B H :=
  Functor.isoWhiskerRight (cIndFunctorIsoIndFunctor.{max b w, u, v} (A := A) (H := H)).symm
      (extendScalars.{max v w} B) ≪≫
    cIndFunctorExtendScalarsIso.{u, b, v, w} B hs ≪≫
    Functor.isoWhiskerLeft (extendScalars.{max v w} B) cIndFunctorIsoIndFunctor.{max b w, b, v}

variable (X : SmoothRep.{max b v w} A H) (b : B)
  (f : ((indFunctor.{u, v, max b w} A H).obj X).obj)

/-- The comparison for smooth induction sends `b ⊗ f` to `g ↦ b ⊗ f(g)`. -/
theorem indFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val (g : G) :
    (((indFunctorExtendScalarsIso.{u, b, v, w} B hs).hom.app X).hom.hom (b ⊗ₜ[A] f)).val.val g =
      b ⊗ₜ[A] f.val.val g := by
  rw [indFunctorExtendScalarsIso, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Rep.hom_comp, Rep.hom_comp, IntertwiningMap.comp_apply, IntertwiningMap.comp_apply,
    cIndFunctorIsoIndFunctor_hom_app_apply, extendScalars_map_hom, Rep.extendScalars_map_hom_tmul,
    cIndFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val,
    cIndFunctorIsoIndFunctor_inv_app_apply]

/-- The inverse of the comparison for smooth induction sends the function `g ↦ b ⊗ f(g)` to
`b ⊗ f`. -/
theorem indFunctorExtendScalarsIso_inv_app_hom_hom_apply_eq
    (F : ((indFunctor.{b, v, max b w} B H).obj ((extendScalars.{max v w} B).obj X)).obj)
    (hF : ∀ g, F.val.val g = b ⊗ₜ[A] f.val.val g) :
    ((indFunctorExtendScalarsIso.{u, b, v, w} B hs).inv.app X).hom.hom F = b ⊗ₜ[A] f :=
  ((ι B G).map_inv_apply_eq_iff
    ((indFunctorExtendScalarsIso.{u, b, v, w} B hs).app X)).2 <|
      indFunctor_obj_ext.{b, v, max b w} fun g ↦
        (indFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val B hs X b f g).trans
          (hF g).symm

end Induction

section Parabolic

variable {P : Subgroup G} [CompactSpace (G ⧸ P)] [T2Space (G ⧸ P)]
  (hs : ∃ s : G ⧸ P → G, Continuous s ∧ ∀ q, (s q : G ⧸ P) = q)
  {M : Type v'} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M] (φ : P →ₜ* M)

/-- **Unnormalised parabolic induction commutes with scalar extension** if `G ⧸ P` is compact and
Hausdorff and `G → G ⧸ P` has a continuous section: the isomorphisms
`B ⊗_A Ind_P^G(σ) ≅ Ind_P^G(B ⊗_A σ)`, natural in the smooth representation `σ` of `M`,
which is inflated to `P` along `φ`. The algebra `B` need not be flat over `A`. -/
noncomputable def parabolicIndExtendScalarsIso :
    parabolicInd.{u, v, v', max b w} A P φ ⋙ extendScalars.{max v w} B ≅
      extendScalars.{max v w} B ⋙ parabolicInd.{b, v, v', max b w} B P φ :=
  Functor.isoWhiskerLeft (resFunctor A φ) (indFunctorExtendScalarsIso.{u, b, v, w} B hs) ≪≫
    Functor.isoWhiskerRight (resFunctorExtendScalarsIso.{max v w} B φ)
      (indFunctor.{b, v, max b w} B P)

variable (W : SmoothRep.{max b v w} A M) (b : B)
  (f : ((parabolicInd.{u, v, v', max b w} A P φ).obj W).obj)

/-- The comparison for unnormalised parabolic induction sends `b ⊗ f` to `g ↦ b ⊗ f(g)`. -/
theorem parabolicIndExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val (g : G) :
    (((parabolicIndExtendScalarsIso.{u, b, v, v', w} B hs φ).hom.app W).hom.hom
      (b ⊗ₜ[A] f)).val.val g = b ⊗ₜ[A] f.val.val g := by
  rw [parabolicIndExtendScalarsIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply,
    indFunctor_map_hom_hom_apply_val_val]
  -- The second factor is induced by an identity of modules. It is composed as an equation, since
  -- `rw` does not see that inflation along `φ` keeps the module.
  exact (resFunctorExtendScalarsIso_hom_app_hom_hom_apply.{max v w} B φ W _).trans
    (indFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val.{u, b, v, w} B hs
      ((resFunctor A φ).obj W) b f g)

/-- The inverse of the comparison for unnormalised parabolic induction sends the function
`g ↦ b ⊗ f(g)` to `b ⊗ f`. -/
theorem parabolicIndExtendScalarsIso_inv_app_hom_hom_apply_eq
    (F : ((parabolicInd.{b, v, v', max b w} B P φ).obj ((extendScalars.{max v w} B).obj W)).obj)
    (hF : ∀ g, F.val.val g = b ⊗ₜ[A] f.val.val g) :
    ((parabolicIndExtendScalarsIso.{u, b, v, v', w} B hs φ).inv.app W).hom.hom F = b ⊗ₜ[A] f :=
  ((ι B G).map_inv_apply_eq_iff
    ((parabolicIndExtendScalarsIso.{u, b, v, v', w} B hs φ).app W)).2 <|
      indFunctor_obj_ext.{b, v, max b w} fun g ↦
        (parabolicIndExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val B hs φ W b f g).trans
          (hF g).symm

end Parabolic

end TauCeti.SmoothRep
