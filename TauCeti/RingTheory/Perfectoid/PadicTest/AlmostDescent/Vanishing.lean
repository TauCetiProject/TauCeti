/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.AlmostDescent.FaithfullyFlat
public import TauCeti.RingTheory.Perfect.AlmostDescent.Points
public import TauCeti.RingTheory.Perfectoid.PadicTest.ValuationCover
import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Basic
import TauCeti.RingTheory.Valuation.IdempotentMaximalIdeal
import TauCeti.RingTheory.Flat.Descent

/-!
# Vanishing of relative almost cohomology for surjections on tilt points

Let `R` be an integral perfectoid ring with tilt `O♭ = PreTilt R p`, with maximal ideal `𝔪`, and
`N` an `O♭`-module killed by a choice of `p♭`. Let `y : b ⟶ b'` be a map of perfect
`O♭`-algebras such that every map from `b` to the tilt of a `p`-adic test factors through `y`.
Then the image of the points of `b'` in the points of `b` has the same cohomology as the points of
`b`, for the coefficients `D ↦ D ⊗ (N ⊗ 𝔪)`. This is the v-descent statement of almost descent for
perfect algebras.

The proof is by contradiction from a nonzero relative class of least degree: it survives in a
perfect valuation ring, which maps faithfully flatly to the tilt of a test, and there the class
vanishes because the point lifts along `y`.

* `TauCeti.PadicTest.isExtEquivFor_range_of_surjective_tiltPoints`: the image of the points of
  `b'` has the cohomology of the points of `b`.

## Provenance

Adapted from `New.Variety.isCover_of_points` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u t

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor CategoryTheory.Limits
open IsLocalRing TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [Perfectoid.IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)]

local notation "B" => PreTilt R p

variable [IsDomain (PreTilt R p)] [ValuationRing (PreTilt R p)]
  {S : Type u} [CommRing S] [Algebra (PreTilt R p) S] [PerfectRing S p]
  [HasExt.{t} (PerfectAlgCat p S ⥤ AddCommGrpCat.{u})]

/-- A perfect `S`-algebra is a `B`-algebra through `S`. -/
noncomputable local instance (D : PerfectAlgCat p S) : Algebra B D.obj :=
  Algebra.compHom D.obj (algebraMap B S)

/-- The base algebra is initial among perfect algebras over it. -/
private noncomputable def initialPerfectAlgebra : PerfectAlgCat p S :=
  ⟨CommAlgCat.of S S, inferInstance⟩

private noncomputable def initialPerfectAlgebraIsInitial :
    IsInitial (initialPerfectAlgebra (p := p) (S := S)) :=
  IsInitial.ofUniqueHom
    (fun D ↦ ⟨CommAlgCat.ofHom (Algebra.ofId S D.obj)⟩)
    (fun _ f ↦ ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun s ↦
      f.hom.hom.commutes s)

local notation "I₀" => initialPerfectAlgebra (p := p) (S := S)

/-- A map of perfect algebras over the initial perfect `S`-algebra which is onto on points in the
tilts of tests has trivial relative cohomology for these almost coefficients in every degree. -/
private theorem subsingleton_relativeAlmostCoeff_of_surjective_tiltPoints
    (N : ModuleCat.{u} B) {t₀ : B} (ht₀ : Associated t₀.untilt (p : R)) (hnt : t₀ ≠ 0)
    (hN : ∀ x : N, t₀ • x = 0) (hfg : ¬ (maximalIdeal B).FG)
    (hrad : ∀ t : B, t ≠ 0 → maximalIdeal B ≤ (Ideal.span {t}).radical)
    {D : PerfectAlgCat p S} (y : I₀ ⟶ D)
    (hcover : ∀ (c : PadicTest p R) (s : S →ₐ[B] c.TiltRing),
      ∃ g : D.obj →ₐ[B] c.TiltRing, g.toRingHom.comp (algebraMap S D.obj) = s.toRingHom)
    (hflat : HasFlatBaseChange.{t} (relativeFreeOfHom y)) (n : ℕ) (A : PerfectAlgCat p S) :
    Subsingleton (Ext.{t} (relativeFreeOfHom y) (tensorCoeff (perfectAlmostCoeff N) A.obj) n) := by
  let K := relativeFreeOfHom y
  have hp : (p : S) = 0 := by rw [← map_natCast (algebraMap B S), CharP.cast_eq_zero B p, map_zero]
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    by_contra hz
    obtain ⟨W, hW, hWval, α, hα⟩ := exists_tensorPush_ne_zero_valuation N K hp hfg hrad hflat
      (fun m hm E ↦ ih m hm E) hz
    have : IsDomain W.obj := hW
    have : ValuationRing W.obj := hWval
    have hnrad : ¬ IsRadical (algebraMap B W.obj t₀) := by
      intro h
      have hne := tensorPush_quotient_ne_zero_of_almost N K
        (ValuationRing.isIdempotentElem_maximalIdeal_of_not_fg hfg) (hrad t₀ hnt)
        hN hα ⊤ (.inr h)
      exact hne (by
        simp [Subsingleton.eq_zero ((Ideal.Quotient.mkₐ S (⊤ : Ideal W.obj)).toLinearMap)])
    have hWne : algebraMap B W.obj t₀ ≠ 0 := fun h ↦
      hnrad (h.symm ▸ (zero_isRadical_iff.mpr inferInstance))
    have hWu : ¬ IsUnit (algebraMap B W.obj t₀) := fun h ↦ hnrad fun _ _ _ ↦ h.dvd
    have hpW : (p : W.obj) = 0 := by rw [← map_natCast (algebraMap S W.obj), hp, map_zero]
    have : CharP W.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hpW
    obtain ⟨c, f, hf, hker⟩ := exists_faithfullyFlat_kerLift_tiltRing ht₀ hWne hWu
    let J := RingHom.ker (f : W.obj →+* c.TiltRing)
    let s : S →ₐ[B] c.TiltRing := f.comp
      { toRingHom := algebraMap S W.obj, commutes' := fun _ ↦ rfl }
    obtain ⟨g, hg⟩ := hcover c s
    let _ : Algebra S c.TiltRing := s.toRingHom.toAlgebra
    let E : PerfectAlgCat p S := ⟨CommAlgCat.of S c.TiltRing,
      c.perfectRing_tilt_and_exists_associated_untilt_isLeftRegular.1⟩
    let _ : Algebra (W.obj ⧸ J) E.obj := (f : W.obj →+* c.TiltRing).kerLift.toAlgebra
    have : IsScalarTower S (W.obj ⧸ J) E.obj := IsScalarTower.of_algebraMap_eq' <|
      RingHom.ext fun _ ↦ rfl
    have : Module.FaithfullyFlat (W.obj ⧸ J) E.obj := RingHom.faithfullyFlat_algebraMap_iff.mp hf
    let g' : D ⟶ E := ⟨CommAlgCat.ofHom { g.toRingHom with
      commutes' := fun a ↦ RingHom.congr_fun hg a }⟩
    have hs := PerfectAlgCat.subsingleton_ext_relative_almost_of_faithfullyFlat hp N
      initialPerfectAlgebraIsInitial y g' hflat (L := W.obj ⧸ J) n
    exact tensorPush_quotient_ne_zero_of_almost N K
      (ValuationRing.isIdempotentElem_maximalIdeal_of_not_fg hfg) (hrad t₀ hnt)
      hN hα J (.inl hker) (hs.elim _ _)


end TauCeti.PadicTest

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [Perfectoid.IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)]
  [IsDomain (PreTilt R p)] [ValuationRing (PreTilt R p)]
  [HasExt.{t} (PerfectAlgCat p (PreTilt R p) ⥤ AddCommGrpCat.{u})]

local notation "B" => PreTilt R p

private noncomputable def tensorCoeffBaseIso {C : Type*} [Category C] {S : Type u} [CommRing S]
    (Φ : C ⥤ ModuleCat.{u} S) : tensorCoeff Φ S ≅ moduleCoeff Φ :=
  NatIso.ofComponents (fun c ↦ (TensorProduct.lid S (Φ.obj c)).toAddEquiv.toAddCommGrpIso)
    fun {c d} f ↦ AddCommGrpCat.hom_ext <| by
      change
        ((TensorProduct.lid S (Φ.obj d)).toLinearMap ∘ₗ (Φ.map f).hom.lTensor S).toAddMonoidHom =
          ((Φ.map f).hom ∘ₗ (TensorProduct.lid S (Φ.obj c)).toLinearMap).toAddMonoidHom
      apply congrArg LinearMap.toAddMonoidHom
      exact TensorProduct.ext' fun s x ↦ ((Φ.map f).hom.map_smul s x).symm

private noncomputable def almostCoeffOverIso (A : PerfectAlgCat p B) (N : ModuleCat.{u} B) :
    A.perfectAlgToPoints ⋙ (Elements.π (coyoneda.obj (Opposite.op A)) ⋙
      moduleCoeff (perfectAlmostCoeff N)) ≅
      moduleCoeff (perfectAlmostCoeff (S := A.obj) N) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (A.perfectAlgToPointsCompForgetIso) _ ≪≫
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Relative cohomology vanishes for almost coefficients when a map of perfect algebras is
surjective on points in all tilts of tests. -/
theorem isExtEquivFor_range_of_surjective_tiltPoints
    (N : ModuleCat.{u} B) {t₀ : B} (ht₀ : Associated t₀.untilt (p : R)) (hnt : t₀ ≠ 0)
    (hN : ∀ x : N, t₀ • x = 0) (hfg : ¬ (maximalIdeal B).FG)
    (hrad : ∀ t : B, t ≠ 0 → maximalIdeal B ≤ (Ideal.span {t}).radical)
    {A D : PerfectAlgCat p B} (y : A ⟶ D)
    (hcover : ∀ (c : PadicTest p R) (s : A.obj →ₐ[B] c.TiltRing),
      ∃ g : D.obj →ₐ[B] c.TiltRing, g.comp y.hom.hom = s) :
    IsExtEquivFor.{t} (moduleCoeff (perfectAlmostCoeff N)) (Functor.whiskerRight
      (Subfunctor.range (coyoneda.map y.op)).ι AddCommGrpCat.free) := by
  refine (isExtEquivFor_iff_of_shortExact (Subfunctor.range (coyoneda.map y.op)).shortExact_free).2
    fun n ↦ ?_
  let _ := HasExt.standard (PerfectAlgCat p A.obj ⥤ AddCommGrpCat.{u})
  let D' := PerfectAlgCat.over y
  let I := initialPerfectAlgebra (p := p) (S := A.obj)
  let hI := initialPerfectAlgebraIsInitial (p := p) (S := A.obj)
  let i : I ⟶ D' := hI.to D'
  have hp : (p : A.obj) = 0 := by
    rw [← map_natCast (algebraMap B A.obj), CharP.cast_eq_zero B p, map_zero]
  let _ (m : ℕ) : HasColimitsOfShape (WidePushoutShape (Fin (m + 1))) (PerfectAlgCat p A.obj) :=
    PerfectAlgCat.hasColimitsOfShape hp _
  have hcover' (c : PadicTest p R) (s : A.obj →ₐ[B] c.TiltRing) :
      let _ : Algebra B D'.obj := Algebra.compHom D'.obj (algebraMap B A.obj)
      ∃ g : D'.obj →ₐ[B] c.TiltRing,
        g.toRingHom.comp (algebraMap A.obj D'.obj) = s.toRingHom := by
    obtain ⟨g, hg⟩ := hcover c s
    let g₀ : D.obj →+* c.TiltRing := g.toRingHom
    have hg₀ : g₀.comp y.hom.hom.toRingHom = s.toRingHom := congrArg AlgHom.toRingHom hg
    have hbase (b : B) : g₀ (y.hom.hom (algebraMap B A.obj b)) = algebraMap B c.TiltRing b :=
      (congrArg g₀ (y.hom.hom.commutes b)).trans (g.commutes b)
    let _ : Algebra B D'.obj := Algebra.compHom D'.obj (algebraMap B A.obj)
    let f : D'.obj →ₐ[B] c.TiltRing :=
      { toRingHom := g₀
        commutes' := hbase }
    exact ⟨f, hg₀⟩
  have h := subsingleton_relativeAlmostCoeff_of_surjective_tiltPoints N ht₀ hnt hN hfg hrad i
    hcover' (hasFlatBaseChange_relativeFreeOfHom i) n I
  apply PerfectAlgCat.subsingleton_relativeFreeOfHom_of_over y hI i _ n
  let e := almostCoeffOverIso A N ≪≫ (tensorCoeffBaseIso (perfectAlmostCoeff (S := A.obj) N)).symm
  exact ⟨fun x y ↦ (extAddEquivOfIso (Iso.refl _) e n).injective (h.elim _ _)⟩

end TauCeti.PadicTest
