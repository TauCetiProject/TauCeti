/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.AlmostDescent.FaithfullyFlat
public import TauCeti.RingTheory.Perfect.AlmostDescent.Points
public import TauCeti.RingTheory.Perfect.AlmostDescent.Valuation
public import TauCeti.RingTheory.Perfectoid.PadicTest.ValuationCover
import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Basic
import TauCeti.RingTheory.Perfectoid.PreTilt.MaximalIdeal
import TauCeti.RingTheory.Valuation.IdempotentMaximalIdeal

import TauCeti.Algebra.CharP.Lemmas

/-!
# Vanishing of relative almost cohomology for surjections on tilt points

Let `R` be an integral perfectoid ring with tilt `O♭ = PreTilt R p`, with maximal ideal `𝔪`, and
`N` an `O♭`-module killed by a choice `p♭` of an element whose untilt is associated to `p`.
Throughout, `O♭` is a valuation domain whose maximal ideal lies in the radical of `(p♭)`, and
`p♭ ≠ 0`; the maximal ideal is then not finitely generated (`PreTilt.not_fg_maximalIdeal`) and lies
in the radical of every nonzero principal ideal
(`PreTilt.maximalIdeal_le_radical_span_of_associated_untilt`). Let `y : b ⟶ b'` be a map of perfect
`O♭`-algebras such that every map from `b` to the tilt of a `p`-adic test factors through `y`.
Then the image of the points of `b'` in the points of `b` has the same cohomology as the points of
`b`, for the coefficients `D ↦ D ⊗ (N ⊗ 𝔪)`. This is the v-descent statement of almost descent for
perfect algebras.

The proof is by contradiction from a nonzero relative class of least degree: it survives in a
perfect valuation ring `W`. The image of `p♭` in `W` is neither zero nor a unit, since otherwise
the class would vanish. So there is a map from `W` to the tilt of some test such that the quotient
of `W` by its kernel maps faithfully flatly to the tilt and `p♭` divides every element of the
kernel (`TauCeti.PadicTest.exists_faithfullyFlat_kerLift_tiltRing`). The class survives in this
quotient by the divisibility, but its relative cohomology group vanishes because the point lifts
along `y`.

* `TauCeti.PadicTest.isCoverFor_of_surjective_tiltPoints`: the points of `b'` cover the points
  of `b`, that is, the image has the cohomology of the points of `b`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Theorem 4.1: v-descent on perfect schemes.
* O. Gabber, S. Kelly, *Points in algebraic geometry*, J. Pure Appl. Algebra 219 (2015),
  Theorem 2.3: the argument by points.

The statement here is adapted from these to the cohomology of functors on perfect algebras, with `𝔪`
in the coefficients.

## Provenance

Adapted from `New.Variety.isCover_of_points` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u t

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor CategoryTheory.Limits
open IsLocalRing TensorProduct
open TauCeti.CommAlgCat

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [Perfectoid.IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)]

local notation "B" => PreTilt R p

variable [IsDomain (PreTilt R p)] [ValuationRing (PreTilt R p)]
  {S : Type u} [CommRing S] [Algebra (PreTilt R p) S] [PerfectRing S p]
  [HasExt.{t} (PerfectFpAlgCat.{u} p S ⥤ AddCommGrpCat.{u})] (hp : (p : S) = 0)

attribute [local instance] CommAlgCat.baseAlgebra

local notation "I₀" => PerfectFpAlgCat.ofPerfectRing (p := p) (S := S) hp

/-- A map of perfect algebras over the initial perfect `S`-algebra which is onto on points in the
tilts of tests has trivial relative cohomology for these almost coefficients in every degree. -/
private theorem subsingleton_ext_relativeFreeOfHom_perfectAlmostCoeff_of_surjective_tiltPoints
    (N : ModuleCat.{u} B) {t₀ : B} (ht₀ : Associated t₀.untilt (p : R)) (hnt : t₀ ≠ 0)
    (hN : ∀ x : N, t₀ • x = 0)
    (hrad : maximalIdeal B ≤ (Ideal.span {t₀}).radical)
    {D : PerfectFpAlgCat.{u} p S} (y : I₀ ⟶ D)
    (hcover : ∀ (c : PadicTest p R) (s : S →ₐ[B] c.TiltRing),
      ∃ g : D.obj →ₐ[B] c.TiltRing, g.toRingHom.comp (algebraMap S D.obj) = s.toRingHom)
    (hflat : HasFlatBaseChange.{t} (relativeFreeOfHom y)) (n : ℕ) (A : PerfectFpAlgCat.{u} p S) :
    Subsingleton (Ext.{t} (relativeFreeOfHom y) (tensorCoeff (perfectAlmostCoeff N) A.obj) n) := by
  have hfg := PreTilt.not_fg_maximalIdeal ht₀ hnt
  have hrad' := fun t (ht : t ≠ 0) ↦
    PreTilt.maximalIdeal_le_radical_span_of_associated_untilt ht₀ hrad ht
  let K := relativeFreeOfHom y
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    by_contra hz
    obtain ⟨W, hW, hWval, α, hα⟩ := exists_valuationRing_tensorPush_ne_zero N K hp hfg hrad' hflat
      (fun m hm E ↦ ih m hm E) hz
    have : IsDomain W.obj := hW
    have : ValuationRing W.obj := hWval
    have hnrad : ¬ IsRadical (algebraMap B W.obj t₀) := by
      intro h
      have hne := tensorPush_perfectAlmostCoeff_quotient_ne_zero N K
        (ValuationRing.isIdempotentElem_maximalIdeal_of_not_fg hfg) hrad
        hN hα ⊤ (.inr h)
      exact hne (by
        simp [Subsingleton.eq_zero ((Ideal.Quotient.mkₐ S (⊤ : Ideal W.obj)).toLinearMap)])
    have hWne : algebraMap B W.obj t₀ ≠ 0 := fun h ↦
      hnrad (h.symm ▸ (zero_isRadical_iff.mpr inferInstance))
    have hWu : ¬ IsUnit (algebraMap B W.obj t₀) := fun h ↦ hnrad fun _ _ _ ↦ h.dvd
    have : CharP W.obj p := charP_of_ringHom_of_prime (algebraMap B W.obj) p
    obtain ⟨c, f, hf, hker⟩ := exists_faithfullyFlat_kerLift_tiltRing ht₀ hWne hWu
    let J := RingHom.ker (f : W.obj →+* c.TiltRing)
    let s : S →ₐ[B] c.TiltRing := f.comp
      { toRingHom := algebraMap S W.obj, commutes' := fun _ ↦ rfl }
    obtain ⟨g, hg⟩ := hcover c s
    let _ : Algebra S c.TiltRing := s.toRingHom.toAlgebra
    let E : PerfectFpAlgCat.{u} p S := ⟨CommAlgCat.of S c.TiltRing,
      CommAlgCat.isPerfectFpAlgebra_iff.2
        ⟨c.perfectRing_tilt_and_exists_associated_untilt_isLeftRegular.1,
          natCast_eq_zero_of_algebra hp _⟩⟩
    let _ : Algebra (W.obj ⧸ J) E.obj := (f : W.obj →+* c.TiltRing).kerLift.toAlgebra
    have : IsScalarTower S (W.obj ⧸ J) E.obj := IsScalarTower.of_algebraMap_eq' <|
      RingHom.ext fun _ ↦ rfl
    have : Module.FaithfullyFlat (W.obj ⧸ J) E.obj := RingHom.faithfullyFlat_algebraMap_iff.mp hf
    let g' : D ⟶ E := ⟨CommAlgCat.ofHom { g.toRingHom with
      commutes' := fun a ↦ RingHom.congr_fun hg a }⟩
    have hs :=
      PerfectFpAlgCat.subsingleton_ext_relativeFreeOfHom_perfectTensorCoeff_of_faithfullyFlat
        hp (ModuleCat.of B (N ⊗[B] maximalIdeal B)) (PerfectFpAlgCat.isInitialOfPerfectRing hp)
        y g' hflat (L := W.obj ⧸ J) n
    exact tensorPush_perfectAlmostCoeff_quotient_ne_zero N K
      (ValuationRing.isIdempotentElem_maximalIdeal_of_not_fg hfg) hrad
      hN hα J (.inl hker) (hs.elim _ _)

end TauCeti.PadicTest

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [Perfectoid.IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)]
  [IsDomain (PreTilt R p)] [ValuationRing (PreTilt R p)]
  [HasExt.{t} (PerfectFpAlgCat.{u} p (PreTilt R p) ⥤ AddCommGrpCat.{u})]

local notation "B" => PreTilt R p

private noncomputable def almostCoeffOverIso (A : PerfectFpAlgCat.{u} p B) (N : ModuleCat.{u} B) :
    A.perfectAlgToPoints ⋙ (Elements.π (coyoneda.obj (Opposite.op A)) ⋙
      moduleCoeff (perfectAlmostCoeff N)) ≅
      moduleCoeff (perfectAlmostCoeff (S := A.obj) N) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (A.perfectAlgToPointsCompForgetIso) _ ≪≫
      -- the two sides tensor `N` with the same ring; their `B`-algebra structures agree after
      -- unfolding `Algebra.compHom` along `algebraMap B A.obj` and `RingHom.id`, so the components
      -- are identities and naturality holds by unfolding
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Let `N` be killed by `t₀`, whose untilt is associated to `p`, with `t₀ ≠ 0`, and let the
maximal ideal of the valuation domain `O♭` lie in the radical of `(t₀)`. If
every map from `A` to the tilt of a test factors through `y : A ⟶ D`, then the range of the points
of `D` in the points of `A` is a cover for the almost coefficients of `N`. -/
theorem isCoverFor_of_surjective_tiltPoints
    (N : ModuleCat.{u} B) {t₀ : B} (ht₀ : Associated t₀.untilt (p : R)) (hnt : t₀ ≠ 0)
    (hN : ∀ x : N, t₀ • x = 0)
    (hrad : maximalIdeal B ≤ (Ideal.span {t₀}).radical)
    {A D : PerfectFpAlgCat.{u} p B} (y : A ⟶ D)
    (hcover : ∀ (c : PadicTest p R) (s : A.obj →ₐ[B] c.TiltRing),
      ∃ g : D.obj →ₐ[B] c.TiltRing, g.comp y.hom.hom = s) :
    IsCoverFor.{t} (moduleCoeff (perfectAlmostCoeff N)) (coyoneda.map y.op) := by
  refine (isCoverFor_iff _).2 <| (isExtEquivFor_iff_of_shortExact
    (Subfunctor.range (coyoneda.map y.op)).shortExact_free).2 fun n ↦ ?_
  let _ := HasExt.standard (PerfectFpAlgCat.{u} p A.obj ⥤ AddCommGrpCat.{u})
  let D' := PerfectFpAlgCat.over y
  have hp := A.property.natCast_eq_zero
  let I := PerfectFpAlgCat.ofPerfectRing hp
  let hI := PerfectFpAlgCat.isInitialOfPerfectRing hp
  let i : I ⟶ D' := hI.to D'
  let _ (m : ℕ) : HasColimitsOfShape (WidePushoutShape (Fin (m + 1)))
      (PerfectFpAlgCat.{u} p A.obj) :=
    hasColimitsOfShape_of_reflective (ObjectProperty.ι _)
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
    -- `algebraMap A.obj D'.obj` is `y.hom.hom` by definition of `over y`, and the structure map
    -- of `Algebra.compHom` is `y.hom.hom ∘ algebraMap B A.obj`; so `hbase` and `hg₀` apply as is
    let f : D'.obj →ₐ[B] c.TiltRing :=
      { toRingHom := g₀
        commutes' := hbase }
    exact ⟨f, hg₀⟩
  have h := subsingleton_ext_relativeFreeOfHom_perfectAlmostCoeff_of_surjective_tiltPoints hp N
    ht₀ hnt hN hrad i hcover' (hasFlatBaseChange_relativeFreeOfHom i) n I
  apply PerfectFpAlgCat.subsingleton_ext_relativeFreeOfHom_of_over y hI i _ n
  let e := almostCoeffOverIso A N ≪≫
    moduleCoeffIsoTensorCoeffSelf (perfectAlmostCoeff (S := A.obj) N)
  exact ⟨fun x y ↦ (extAddEquivOfIso (Iso.refl _) e n).injective (h.elim _ _)⟩

end TauCeti.PadicTest
