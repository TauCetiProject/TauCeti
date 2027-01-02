/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.ShortExact
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.LaurentLine.Gluing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.LaurentLine.Perfect
public import TauCeti.RingTheory.Perfect.TensorProduct
public import TauCeti.RingTheory.Perfectoid.PadicTest.AlmostDescent.Cover
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.FlatBaseChange
public import TauCeti.Algebra.Order.Ring.ULift

/-!
# The perfect projective line on `p`-adic tests

Let `R` be an integral perfectoid ring, `O♭ = PreTilt R p`, and `G` a linearly ordered additive
commutative group on which multiplication by `p` is bijective (for instance `ULift ℚ`). For a
`p`-adic test `c`, take `ψ = c♭ ⊗ -` on `O♭`-algebras. The gluing morphism
`CategoryTheory.LaurentLine.gluing tilt ψ : ℤ[torus ⊔ point] ⟶ ℤ[two discs]` of the cover of the
perfect projective line by two perfect discs is then formed with the perfect algebras
`c♭ ⊗ O♭[G]`, `c♭ ⊗ O♭` and `c♭ ⊗ O♭[G₊]` (twice), whose points are taken in tilts of tests.

* `TauCeti.PadicTest.perfectRing_tensorLeft_tilt_obj`: `c♭ ⊗ A` is perfect for perfect `A`.
* `TauCeti.PadicTest.hasFlatBaseChange_free_pointsSum_tilt`: the free abelian functor on the points
  of two perfect algebras in tilts of tests has flat base change;
  `TauCeti.PadicTest.hasFlatBaseChange_gluing_source` and
  `TauCeti.PadicTest.hasFlatBaseChange_gluing_target` apply it to the source and the target of the
  gluing morphism.
* `TauCeti.PadicTest.isExtEquivFor_gluing_tilt`: if every perfect `O♭`-algebra is tilt acyclic
  for the coefficients `D ↦ D ⊗ N`, then the gluing morphism is an `Ext`-equivalence for the
  coefficients `S ↦ S♭ ⊗ N`; `TauCeti.PadicTest.isExtEquivFor_gluing_tilt_ulift_rat` is the case
  `G = ULift ℚ`.

The `Ext`-equivalence is `CategoryTheory.LaurentLine.isExtEquivFor_gluing_of_iso` for `T = tilt`:
`ψ` followed by `D ↦ D ⊗ N` is the additive functor `M ↦ (c♭ ⊗ M) ⊗ N` of the underlying module,
and the four algebras are perfect, hence tilt acyclic by hypothesis.

## Provenance

Adapted from https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0),
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean`
(`New.Variety.PerfectLine.perfectRing_tensorLeft_tilt`,
`New.Variety.PerfectLine.hasFlatBaseChange_freeAb_tiltPointsSum`,
`New.Variety.PerfectLine.hasFlatBaseChange_freeAb_twoDiscs`,
`New.Variety.PerfectLine.hasFlatBaseChange_freeAb_tiltPointsSum_pointOrTorus` and
`New.Variety.PerfectLine.isCohomEquiv_gluing_tilt`), generalized from `ℚ` to any linearly ordered
group on which multiplication by `p` is bijective.
-/

public section

universe u t t'

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.LaurentLine
open MonoidalCategory Opposite

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Perfectoid.IsIntegralPerfectoid p R]
  {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

local notation "O♭" => PreTilt R p

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- The tensor product of the tilt of a test with a perfect `O♭`-algebra is perfect. -/
instance perfectRing_tensorLeft_tilt_obj (c : PadicTest p R) (A : CommAlgCat.{u} O♭)
    [PerfectRing A p] : PerfectRing ((tensorLeft (tilt.obj c)).obj A) p :=
  have : PerfectRing (tilt.obj c) p :=
    c.perfectRing_tilt_and_exists_associated_untilt_isLeftRegular.1
  inferInstanceAs (PerfectRing (TensorProduct O♭ (tilt.obj c) A) p)

/-- The points of an `O♭`-algebra `A` in tilts of tests, lifted by `uliftCoyoneda`, are the
`O♭`-algebra maps from `A` to the tilts. -/
noncomputable def uliftCoyonedaTiltIso (A : CommAlgCat.{u} O♭) :
    tilt ⋙ uliftCoyoneda.{u}.obj (op A) ≅ homTilt (p := p) (R := R) A :=
  NatIso.ofComponents (fun _ ↦ (Equiv.ulift.trans
    { toFun f := f.hom, invFun := CommAlgCat.ofHom, left_inv _ := rfl, right_inv _ := rfl }).toIso)
    fun _ ↦ rfl

variable [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u})]

/-- The free abelian functor on the points of two perfect `O♭`-algebras in tilts of tests has flat
base change. -/
theorem hasFlatBaseChange_free_pointsSum_tilt (B : Bool → CommAlgCat.{u} O♭)
    [∀ b, PerfectRing (B b) p] :
    HasFlatBaseChange.{t'} (pointsSum.{u} tilt B ⋙ AddCommGrpCat.free) := by
  have := (Adjunction.whiskerRight (PadicTest p R)
    AddCommGrpCat.adj.{u}).leftAdjoint_preservesColimits.{0, 0}
  have hc : IsColimit (Cofan.mk _ (pointsSumCofan.{u} tilt B).inj) :=
    (isColimitPointsSumCofan tilt B).ofIsoColimit
      (Cofan.ext (Iso.refl _) fun _ ↦ Category.comp_id _)
  refine HasFlatBaseChange.of_isColimit_cofan (isColimitCofanMkObjOfIsColimit
    ((whiskeringRight _ _ _).obj AddCommGrpCat.free) _ _ hc) fun b ↦ ?_
  exact HasFlatBaseChange.of_iso (isoWhiskerRight (uliftCoyonedaTiltIso (B b)).symm _)
    (hasFlatBaseChange_homTilt (B b))

omit [LinearOrder G] [IsOrderedAddMonoid G] in
/-- The source `ℤ[torus ⊔ point]` of the gluing morphism for `ψ = c♭ ⊗ -` has flat base change. -/
theorem hasFlatBaseChange_gluing_source (hG : Function.Bijective fun g : G ↦ p • g)
    (c : PadicTest p R) :
    HasFlatBaseChange.{t'} (pointsSum.{u} tilt
      (fun b ↦ (tensorLeft (tilt.obj c)).obj (torusOrPoint O♭ G b)) ⋙ AddCommGrpCat.free) :=
  have := perfectRing_torusOrPoint (S := O♭) hG
  hasFlatBaseChange_free_pointsSum_tilt _

/-- The target `ℤ[two discs]` of the gluing morphism for `ψ = c♭ ⊗ -` has flat base change. -/
theorem hasFlatBaseChange_gluing_target (hG : Function.Bijective fun g : G ↦ p • g)
    (c : PadicTest p R) :
    HasFlatBaseChange.{t'} (pointsSum.{u} tilt
      (fun b ↦ (tensorLeft (tilt.obj c)).obj (twoDiscs O♭ G b)) ⋙ AddCommGrpCat.free) :=
  have := perfectRing_twoDiscs (S := O♭) hG
  hasFlatBaseChange_free_pointsSum_tilt _

variable [HasExt.{t} (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})]
  [EnoughInjectives (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})]
  [EnoughInjectives (PadicTest p R ⥤ AddCommGrpCat.{u})]

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- **The perfect projective line for tilted coefficients.** Let `N` be an `O♭`-module such that
every perfect `O♭`-algebra is tilt acyclic for the coefficients `D ↦ D ⊗ N`. For every test `c`,
the gluing morphism `ℤ[torus ⊔ point] ⟶ ℤ[two discs]` formed with `ψ = c♭ ⊗ -` is an
`Ext`-equivalence for the coefficients `S ↦ S♭ ⊗ N`. -/
theorem isExtEquivFor_gluing_tilt (hG : Function.Bijective fun g : G ↦ p • g)
    (N : ModuleCat.{u} O♭)
    (hN : ∀ (A : CommAlgCat.{u} O♭) [PerfectRing A p],
      IsTiltAcyclic.{u, t, t'} (CommAlgCat.tensorModule O♭ N ⋙ forget₂ _ AddCommGrpCat) A)
    (c : PadicTest p R) :
    IsExtEquivFor.{t'} (tilt ⋙ CommAlgCat.tensorModule O♭ N ⋙ forget₂ _ AddCommGrpCat)
      (gluing.{u} (G := G) tilt (tensorLeft (tilt.obj c))) :=
  have := perfectRing_torusOrPoint (S := O♭) hG
  have := perfectRing_twoDiscs (S := O♭) hG
  isExtEquivFor_gluing_of_iso.{t, t'} tilt _ _
    (tensorLeft (ModuleCat.of O♭ (tilt.obj c)) ⋙ tensorRight N ⋙ forget₂ _ AddCommGrpCat)
    (isoWhiskerRight (CommAlgCat.tensorLeftCompTensorModuleIso (tilt.obj c) N)
      (forget₂ _ AddCommGrpCat)) (𝟙 _)
    (fun _ ↦ (isExtComparisonBijective_coyoneda_iff_uliftCoyoneda tilt _ _).1 (hN _))
    (fun _ ↦ (isExtComparisonBijective_coyoneda_iff_uliftCoyoneda tilt _ _).1 (hN _))

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- **The perfect projective line over `ULift ℚ` for tilted coefficients.** Let `N` be an
`O♭`-module such that every perfect `O♭`-algebra is tilt acyclic for the coefficients `D ↦ D ⊗ N`.
For every test `c`, the gluing morphism formed with `G = ULift ℚ` and `ψ = c♭ ⊗ -` is an
`Ext`-equivalence for the coefficients `S ↦ S♭ ⊗ N`. -/
theorem isExtEquivFor_gluing_tilt_ulift_rat (N : ModuleCat.{u} O♭)
    (hN : ∀ (A : CommAlgCat.{u} O♭) [PerfectRing A p],
      IsTiltAcyclic.{u, t, t'} (CommAlgCat.tensorModule O♭ N ⋙ forget₂ _ AddCommGrpCat) A)
    (c : PadicTest p R) :
    IsExtEquivFor.{t'} (tilt ⋙ CommAlgCat.tensorModule O♭ N ⋙ forget₂ _ AddCommGrpCat)
      (gluing.{u} (G := ULift.{u} ℚ) tilt (tensorLeft (tilt.obj c))) :=
  isExtEquivFor_gluing_tilt (by
    simpa only [Nat.cast_smul_eq_nsmul] using (IsUnit.mk0 (p : ℚ)
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).smul_bijective (β := ULift.{u} ℚ)) N hN c

end TauCeti.PadicTest
