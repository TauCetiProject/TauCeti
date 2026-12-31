/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import TauCeti.RepresentationTheory.Smooth.Induction.CoefficientChange
import TauCeti.RepresentationTheory.Smooth.Twist.CoefficientChange

/-!
# Normalized parabolic induction commutes with change of coefficients

Let `P` be a subgroup of a topological group `G` such that `G ⧸ P` is compact and Hausdorff and
`G → G ⧸ P` has a continuous section, let `φ : P →ₜ* M` be a continuous homomorphism, and let `B` be
a commutative algebra over `A`. If `G` is locally profinite and `P` is closed, there is a section by
`Subgroup.exists_continuous_section_of_weaklyLocallyCompactSpace`. Parabolic induction twisted by a
smooth character `δ : P → Aˣ` commutes with scalar extension: for a smooth representation `σ` of `M`
over `A`,

`B ⊗_A Ind_P^G(δ ⊗ σ) ≅ Ind_P^G(δ_B ⊗ (B ⊗_A σ))`

by `b ⊗ f ↦ (g ↦ b ⊗ f(g))`, where `δ_B` is the composite of `δ` with `Aˣ → Bˣ`.

For normalized parabolic induction `δ` is the square root `δ_P^{1/2}` attached to a unit `r` of `A`
with `r² = q`, and `δ_B` is the square root attached to the image of `r` in `B`. So the comparison
relates the two normalized functors for compatible choices of `√q`. A different square root of `q`
in `B` can give a different normalized functor.

## Main definitions

* `TauCeti.SmoothRep.twistedParabolicIndExtendScalarsIso`: the natural isomorphism for parabolic
  induction twisted by a smooth character.
* `TauCeti.SmoothRep.normalizedParabolicIndExtendScalarsIso`: the natural isomorphism for normalized
  parabolic induction.

The case of the standard parabolic subgroups of `GL m F`, for a nonarchimedean local field `F`, is
`TauCeti.SmoothRep.normalizedParabolicIndGLExtendScalarsIso`.

## References

* M.-F. Vignéras, *Représentations `l`-modulaires d'un groupe réductif `p`-adique avec `l ≠ p`*,
  Progress in Mathematics 137, Birkhäuser (1996), Ch. I §5, for
  smooth and compact induction over general coefficient rings.
-/

public section

open CategoryTheory Representation
open scoped TensorProduct NNRat

namespace TauCeti.SmoothRep

universe u b v v' w

variable {A : Type u} [CommRing A] (B : Type b) [CommRing B] [Algebra A B]

-- The evaluation lemmas below are not `@[simp]`, as those for `indFunctor`: `simp` first normalizes
-- the functor objects in the types of their left sides.

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Subgroup G} [CompactSpace (G ⧸ P)] [T2Space (G ⧸ P)]
  (hs : ∃ s : G ⧸ P → G, Continuous s ∧ ∀ q, (s q : G ⧸ P) = q)
  {M : Type v'} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M] (φ : P →ₜ* M)

section Twisted

variable {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ) {ε : P →* Bˣ} (hε : IsSmoothCharacter ε)
  (h : ∀ p, (ε p : B) = algebraMap A B (δ p))

/-- **Twisted parabolic induction commutes with scalar extension** if `G ⧸ P` is compact and
Hausdorff and `G → G ⧸ P` has a continuous section: the isomorphisms
`B ⊗_A Ind_P^G(δ ⊗ σ) ≅ Ind_P^G(ε ⊗ (B ⊗_A σ))`, natural in the smooth representation `σ` of `M`,
for a smooth character `δ` of `P` with values in `A` and its composite `ε` with `Aˣ → Bˣ`. The
algebra `B` need not be flat over `A`. -/
noncomputable def twistedParabolicIndExtendScalarsIso :
    twistedParabolicInd.{u, v, v', max b w} A P φ hδ ⋙ extendScalars.{max v w} B ≅
      extendScalars.{max v w} B ⋙ twistedParabolicInd.{b, v, v', max b w} B P φ hε :=
  Functor.isoWhiskerLeft (resFunctor A φ ⋙ twist δ hδ)
      (indFunctorExtendScalarsIso.{u, b, v, w} B hs) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (resFunctor A φ) (twistExtendScalarsIso.{u, b, max v w} B hδ hε h) ≪≫
        Functor.isoWhiskerRight (resFunctorExtendScalarsIso.{max v w} B φ) (twist ε hε))
      (indFunctor.{b, v, max b w} B P)

variable (W : SmoothRep.{max b v w} A M) (b : B)
  (f : ((twistedParabolicInd.{u, v, v', max b w} A P φ hδ).obj W).obj)

/-- The comparison for twisted parabolic induction sends `b ⊗ f` to `g ↦ b ⊗ f(g)`. -/
theorem twistedParabolicIndExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val (g : G) :
    (((twistedParabolicIndExtendScalarsIso.{u, b, v, v', w} B hs φ hδ hε h).hom.app W).hom.hom
      (b ⊗ₜ[A] f)).val.val g = b ⊗ₜ[A] f.val.val g := by
  rw [twistedParabolicIndExtendScalarsIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply,
    indFunctor_map_hom_hom_apply_val_val, ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp,
    IntertwiningMap.comp_apply, twist_map_hom_hom_apply]
  -- The second factor is induced by two identities of modules. They are composed as equations,
  -- since `rw` does not see that inflation along `φ` keeps the module.
  exact (resFunctorExtendScalarsIso_hom_app_hom_hom_apply.{max v w} B φ W _).trans <|
    (twistExtendScalarsIso_hom_app_hom_hom_apply.{u, b, max v w} B hδ hε h
      ((resFunctor A φ).obj W) _).trans
        (indFunctorExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val.{u, b, v, w} B hs
          ((twist δ hδ).obj ((resFunctor A φ).obj W)) b f g)

/-- The inverse of the comparison for twisted parabolic induction sends the function
`g ↦ b ⊗ f(g)` to `b ⊗ f`. -/
theorem twistedParabolicIndExtendScalarsIso_inv_app_hom_hom_apply_eq
    (F : ((twistedParabolicInd.{b, v, v', max b w} B P φ hε).obj
      ((extendScalars.{max v w} B).obj W)).obj)
    (hF : ∀ g, F.val.val g = b ⊗ₜ[A] f.val.val g) :
    ((twistedParabolicIndExtendScalarsIso.{u, b, v, v', w} B hs φ hδ hε h).inv.app W).hom.hom F =
      b ⊗ₜ[A] f :=
  ((ι B G).map_inv_apply_eq_iff
    ((twistedParabolicIndExtendScalarsIso.{u, b, v, v', w} B hs φ hδ hε h).app W)).2 <|
      indFunctor_obj_ext.{b, v, max b w} fun g ↦
        (twistedParabolicIndExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val B hs φ hδ hε h W b f
          g).trans (hF g).symm

end Twisted

section Normalized

variable {N : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  (hN : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
  (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hN p) = (q : ℚ≥0) ^ k) (r : Aˣ)

/-- **Normalized parabolic induction commutes with scalar extension** if `G ⧸ P` is compact and
Hausdorff and `G → G ⧸ P` has a continuous section: the isomorphisms
`B ⊗_A i_P^G(σ) ≅ i_P^G(B ⊗_A σ)`, natural in the smooth representation `σ` of `M`. The
functor over `A` is normalized by `r`, which stands for a square root of `q`, and the functor over
`B` by the image of `r` in `B`. The algebra `B` need not be flat over `A`. -/
noncomputable def normalizedParabolicIndExtendScalarsIso :
    normalizedParabolicInd.{u, v, v', max b w} A φ hN hq h r ⋙ extendScalars.{max v w} B ≅
      extendScalars.{max v w} B ⋙ normalizedParabolicInd.{b, v, v', max b w} B φ hN hq h
        (Units.map (algebraMap A B : A →* B) r) :=
  twistedParabolicIndExtendScalarsIso.{u, b, v, v', w} B hs φ _ _ fun p ↦ by
    simp [← Subgroup.unitsMap_comp_modulusChar]

variable (W : SmoothRep.{max b v w} A M) (b : B)
  (f : ((normalizedParabolicInd.{u, v, v', max b w} A φ hN hq h r).obj W).obj)

/-- The comparison for normalized parabolic induction sends `b ⊗ f` to `g ↦ b ⊗ f(g)`. -/
theorem normalizedParabolicIndExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val (g : G) :
    (((normalizedParabolicIndExtendScalarsIso.{u, b, v, v', w} B hs φ hN hq h r).hom.app W).hom.hom
      (b ⊗ₜ[A] f)).val.val g = b ⊗ₜ[A] f.val.val g := by
  unfold normalizedParabolicIndExtendScalarsIso
  exact twistedParabolicIndExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val B hs φ _ _ _ W b f g

/-- The inverse of the comparison for normalized parabolic induction sends the function
`g ↦ b ⊗ f(g)` to `b ⊗ f`. -/
theorem normalizedParabolicIndExtendScalarsIso_inv_app_hom_hom_apply_eq
    (F : ((normalizedParabolicInd.{b, v, v', max b w} B φ hN hq h
      (Units.map (algebraMap A B : A →* B) r)).obj ((extendScalars.{max v w} B).obj W)).obj)
    (hF : ∀ g, F.val.val g = b ⊗ₜ[A] f.val.val g) :
    ((normalizedParabolicIndExtendScalarsIso.{u, b, v, v', w} B hs φ hN hq h r).inv.app W).hom.hom
      F = b ⊗ₜ[A] f := by
  unfold normalizedParabolicIndExtendScalarsIso
  exact twistedParabolicIndExtendScalarsIso_inv_app_hom_hom_apply_eq B hs φ _ _ _ W b f F hF

end Normalized

end TauCeti.SmoothRep
