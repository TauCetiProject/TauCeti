/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Category.CommAlgCat.TensorModule
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.EllAdic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.RingPair
public import TauCeti.RingTheory.Perfectoid.PadicTest.PeriodAlgebra
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.PrimitiveAlgebra
import Mathlib.RingTheory.Regular.Category
import TauCeti.Algebra.Category.Ring.Perfect
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Regular.NatCast
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.BaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.ExtendScalars
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.PeriodCoefficients
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.CompletedBaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Push.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Along
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Flat
import TauCeti.RingTheory.WittVector.BaseChange
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.PadicInt
import TauCeti.RingTheory.WittVector.Tensor.Regular

/-!
# The primitive map with period coefficients

Let `R` be a ring with tilt `R♭`, let `Λ` be an algebra over `A_inf = W(R♭)` and `K` a
`Λ`-algebra. For a `p`-adic test `S` over `R` with generic ring `T`, the primitive map
`R♭ ⊗ LC(T, 𝔽_p) → S♭` compares the locally constant `𝔽_p`-valued functions on `Spec T` with the
tilt of `S`. Taking Witt vectors, and completing the base change to `Λ`, it gives a map from the
coefficients `ℤ_p = W(LC(-, 𝔽_p))` on test rings to the period coefficients `K ⊗_Λ P_Λ(S♭)`, where
`P_Λ(S♭)` is the `p`-adic completion of `Λ ⊗_{A_inf} W(S♭)`. This file constructs the map

`K ⊗_{ℤ_p} W(LC(T, 𝔽_p)) → Ψ(S)`

for a functor `Ψ` isomorphic to the period coefficients, and proves that it is bijective on
cohomology when the primitive map is so with almost coefficients.

The proof factors the map through `K ⊗_Λ P_Λ(R♭ ⊗ LC(T, 𝔽_p))`. The first factor comes from
`Λ ⊗_{ℤ_p} W(LC(A)) → P_Λ(R♭ ⊗ LC(A))`, for `A` a test ring. It is an isomorphism modulo `p`, and
its target is `p`-complete and `p`-torsion-free, so completed base change applies as soon as the
cohomology with coefficients `ℤ_p` is finitely generated. The second factor is the primitive map
with period coefficients (`CategoryTheory.Functor.IsExtComparisonBijective.periodCoeff_of_ideal`).

## Main definitions

* `TauCeti.PadicTest.primitivePeriodMap`: the natural map
  `K ⊗_{ℤ_p} W(LC(T, 𝔽_p)) → Ψ(S)` on `p`-adic tests `S` with generic ring `T`.

## Main results

* `TauCeti.PadicTest.primitivePeriodMap_app_tmul`: the map sends `a ⊗ w` to the image of
  `a ⊗ 1 ⊗ W(LC(T, 𝔽_p) → S♭)(w)`.
* `TauCeti.PadicTest.whiskerLeft_tensorLeftMk_mul_comp_primitivePeriodMap`: the map is `K`-linear.
* `TauCeti.PadicTest.isExtComparisonBijective_primitivePeriodMap`: the map is bijective on
  cohomology.

## Provenance

Adapted from `New.Variety.primitivePeriodMap`, `New.Variety.primitivePeriodMap_app_tmul` and
`New.Variety.primitivePeriodMap_isBijective` in `src/Lib/PadicComparison/Primitive/Periods.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open CategoryTheory TensorProduct

universe t t'

namespace TauCeti

section Witt

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] [PerfectRing B p]

/-- The structure map is the only ring homomorphism `ℤ_p → W(B)`. -/
private theorem algebraMap_padicInt_witt [Algebra ℤ_[p] (WittVector p B)] :
    algebraMap ℤ_[p] (WittVector p B) = WittVector.padicIntHom p B :=
  PadicInt.ringHom_eq_of_isHausdorff _ _

variable [Algebra ℤ_[p] (WittVector p B)] [Algebra (ZMod p) B]
  {X : Type*} [TopologicalSpace X]

/-- The two maps `ℤ_p → W(B ⊗ LC(X))`, through `W(LC(X))` and through `W(B)`, agree. -/
private theorem map_includeRight_algebraMap
    [Algebra (WittVector p B) (WittVector p (B ⊗[ZMod p] LocallyConstant X (ZMod p)))]
    (hW : ∀ r, algebraMap (WittVector p B)
      (WittVector p (B ⊗[ZMod p] LocallyConstant X (ZMod p))) r =
        WittVector.map (algebraMap B _) r) (w : ℤ_[p]) :
    _root_.WittVector.map (Algebra.TensorProduct.includeRight (R := ZMod p) (A := B)
        (B := LocallyConstant X (ZMod p))).toRingHom
        (algebraMap ℤ_[p] (WittVector p (LocallyConstant X (ZMod p))) w) =
      algebraMap (WittVector p B) (WittVector p (B ⊗[ZMod p] LocallyConstant X (ZMod p)))
        (algebraMap ℤ_[p] (WittVector p B) w) := by
  rw [hW, algebraMap_padicInt_witt (B := B), WittVector.algebraMap_locallyConstant]
  ext n
  simp only [_root_.WittVector.map_coeff, WittVector.coeff_padicIntHom]
  exact RingHom.congr_fun (Subsingleton.elim
    (((Algebra.TensorProduct.includeRight (R := ZMod p) (A := B)
      (B := LocallyConstant X (ZMod p))).toRingHom.comp LocallyConstant.constRingHom).comp
        (ZMod.castHom dvd_rfl (ZMod p)))
    ((algebraMap B (B ⊗[ZMod p] LocallyConstant X (ZMod p))).comp (ZMod.castHom dvd_rfl B))) _

variable {Λ : Type*} [CommRing Λ] [Algebra (WittVector p B) Λ] [Algebra ℤ_[p] Λ]
  [IsScalarTower ℤ_[p] (WittVector p B) Λ]
  [Algebra (WittVector p B) (WittVector p (B ⊗[ZMod p] LocallyConstant X (ZMod p)))]
  (hW : ∀ r, algebraMap (WittVector p B)
    (WittVector p (B ⊗[ZMod p] LocallyConstant X (ZMod p))) r =
      _root_.WittVector.map (algebraMap B _) r)

variable (Λ) in
/-- The base change `Λ ⊗ W(LC(X)) → Λ ⊗_{W(B)} W(B ⊗ LC(X))`. -/
private noncomputable def wittLocallyConstantBaseChange :
    Λ ⊗[ℤ_[p]] WittVector p (LocallyConstant X (ZMod p)) →ₗ[Λ]
      Λ ⊗[WittVector p B] WittVector p (B ⊗[ZMod p] LocallyConstant X (ZMod p)) :=
  (_root_.WittVector.tensorBaseChange p (map_includeRight_algebraMap hW)).toLinearMap

/-- `wittLocallyConstantBaseChange` sends `l ⊗ w` to `l ⊗ W(LC(X) → B ⊗ LC(X))(w)`. -/
private theorem wittLocallyConstantBaseChange_tmul (l : Λ)
    (w : _root_.WittVector p (LocallyConstant X (ZMod p))) :
    wittLocallyConstantBaseChange Λ hW (l ⊗ₜ w) =
      l ⊗ₜ _root_.WittVector.map (Algebra.TensorProduct.includeRight (R := ZMod p) (A := B)
        (B := LocallyConstant X (ZMod p))).toRingHom w :=
  _root_.WittVector.tensorBaseChange_tmul ..

/-- Reductions modulo `p` of `Λ ⊗_{W(B)} W(B ⊗ LC(X))` restrict to reductions modulo `p` of
`Λ ⊗ W(LC(X))`. -/
private theorem isSMulReductionMod_comp_wittLocallyConstantBaseChange {Y : Type*} [AddCommGroup Y]
    {q : Λ ⊗[WittVector p B] WittVector p (B ⊗[ZMod p] LocallyConstant X (ZMod p)) →+ Y}
    (hq : IsSMulReductionMod p q) :
    IsSMulReductionMod p (q ∘ wittLocallyConstantBaseChange Λ hW) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : Subsingleton (LocallyConstant X (ZMod p)) := inferInstance
    have : Subsingleton (B ⊗[ZMod p] LocallyConstant X (ZMod p)) := inferInstance
    have : Subsingleton (_root_.WittVector p (LocallyConstant X (ZMod p))) := inferInstance
    have : Subsingleton (_root_.WittVector p (B ⊗[ZMod p] LocallyConstant X (ZMod p))) :=
      inferInstance
    have : Subsingleton Y := ((isSMulReductionMod_iff _ _).1 hq).1.subsingleton
    exact (isSMulReductionMod_iff _ _).2 ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
      fun x ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩
  let c := (_root_.WittVector.constantCoeff (p := p) (R := ZMod p)).comp
    (_root_.WittVector.fromPadicInt p)
  -- `ℤ_p` acts on `𝔽_p`-algebras through the zeroth coordinate, and `W(B)` acts on `B` and
  -- `B ⊗ LC(X)` in the same way.
  let : Algebra ℤ_[p] (ZMod p) := c.toAlgebra
  let : Algebra ℤ_[p] B := ((algebraMap (ZMod p) B).comp c).toAlgebra
  let : Algebra (_root_.WittVector p B) B :=
    (_root_.WittVector.constantCoeff (p := p) (R := B)).toAlgebra
  let : Algebra (_root_.WittVector p B) (B ⊗[ZMod p] LocallyConstant X (ZMod p)) :=
    Algebra.compHom _ (_root_.WittVector.constantCoeff (p := p) (R := B))
  have : IsScalarTower ℤ_[p] (ZMod p) B := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] (ZMod p) (LocallyConstant X (ZMod p)) :=
    ⟨fun a b f ↦ LocallyConstant.ext fun x ↦ smul_assoc a b (f x)⟩
  have hB (x : _root_.WittVector p B) : algebraMap (_root_.WittVector p B) B x = x.coeff 0 := rfl
  have : IsScalarTower ℤ_[p] (_root_.WittVector p B) B := .of_algebraMap_eq fun x ↦ by
    rw [hB, algebraMap_padicInt_witt (B := B), WittVector.coeff_padicIntHom]
    exact RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) B)
      (ZMod.castHom dvd_rfl B)) _
  obtain ⟨hsurj, hexact⟩ := (isSMulReductionMod_iff _ _).1 hq
  refine (isSMulReductionMod_iff _ _).2 <|
    _root_.WittVector.surjective_and_exact_comp_tensorBaseChange (k := ZMod p) p
      (map_includeRight_algebraMap hW) (surjective_frobenius B p)
      (ZMod.ringHom_surjective _) hB
      (_root_.WittVector.coeff_zero_smul_of_algebraMap_eq_coeff_zero p fun w ↦ ?_)
      (_root_.WittVector.coeff_zero_smul_of_algebraMap_eq_map p hW rfl)
      (surjective_frobenius (LocallyConstant X (ZMod p)) p) hsurj hexact
  rw [WittVector.algebraMap_locallyConstant, _root_.WittVector.map_coeff,
    WittVector.coeff_padicIntHom]
  exact LocallyConstant.ext fun x ↦ RingHom.congr_fun
    (Subsingleton.elim (RingHom.id (ZMod p)) (ZMod.castHom dvd_rfl (ZMod p))) _

end Witt

namespace PadicTest

open TestRingCat (ellAdicCoeff)
open scoped ChangeOfRings Pointwise

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Algebra (ZMod p) (PreTilt R p)]

/-- The ring `R♭ ⊗ LC(A)` is perfect. -/
private theorem perfectRing_tiltLocallyConstant (A : TestRingCat.{0}) :
    PerfectRing ((tiltLocallyConstant (p := p) (R := R)).obj A) p :=
  (isPerfectFpAlgebra_iff.1 <| isPerfectFpAlgebra.tensorProduct (A := ZMod p) (B := PreTilt R p)
    (C := LocallyConstant (PrimeSpectrum A.obj) (ZMod p))
    (isPerfectFpAlgebra_iff.2 ⟨inferInstance, CharP.cast_eq_zero _ p⟩)
    (isPerfectFpAlgebra_iff.2 ⟨inferInstance, CharP.cast_eq_zero _ p⟩)
    (isPerfectFpAlgebra_iff.2 ⟨inferInstance, by
      rw [← map_natCast (algebraMap (ZMod p) _), CharP.cast_eq_zero, map_zero]⟩)).1

variable (Λ : Type) [CommRing Λ] [Algebra (WittVector p (PreTilt R p)) Λ]

/-- The coefficients `A ↦ Λ ⊗ W(R♭ ⊗ LC(A))` on test rings. -/
private noncomputable abbrev wittTiltLocallyConstant : TestRingCat.{0} ⥤ ModuleCat.{0} Λ :=
  tiltLocallyConstant (p := p) (R := R) ⋙ CommAlgCat.wittVector p (PreTilt R p) ⋙
    CommAlgCat.extendScalars (WittVector p (PreTilt R p)) Λ ⋙
      forget₂ (CommAlgCat.{0} Λ) (AlgCat.{0} Λ) ⋙ forget₂ (AlgCat.{0} Λ) (ModuleCat.{0} Λ)

/-- If `p` is regular in `Λ`, it acts regularly on `Λ ⊗ W(R♭ ⊗ LC(A))`. -/
private theorem isSMulRegular_wittTiltLocallyConstant (hreg : IsSMulRegular Λ (p : Λ))
    (A : TestRingCat.{0}) :
    IsSMulRegular ((wittTiltLocallyConstant (p := p) (R := R) Λ).obj A) (p : Λ) := by
  rw [isSMulRegular_natCast_iff] at hreg ⊢
  have := perfectRing_tiltLocallyConstant (p := p) (R := R) A
  rcases subsingleton_or_nontrivial ((tiltLocallyConstant (p := p) (R := R)).obj A) with h | h
  · have : Subsingleton ((CommAlgCat.wittVector p (PreTilt R p)).obj
        (tiltLocallyConstant.obj A)) :=
      inferInstanceAs (Subsingleton (_root_.WittVector p (tiltLocallyConstant.obj A)))
    have : Subsingleton ((wittTiltLocallyConstant (p := p) (R := R) Λ).obj A) :=
      inferInstanceAs (Subsingleton (Λ ⊗[WittVector p (PreTilt R p)]
        (CommAlgCat.wittVector p (PreTilt R p)).obj (tiltLocallyConstant.obj A)))
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  · have : CharP ((tiltLocallyConstant (p := p) (R := R)).obj A) p :=
      charP_of_ringHom_of_prime (algebraMap (PreTilt R p) _) p
    have : Module.Flat (PreTilt R p) ((tiltLocallyConstant (p := p) (R := R)).obj A) :=
      inferInstanceAs (Module.Flat (PreTilt R p)
        (PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum A.obj) (ZMod p)))
    exact @_root_.WittVector.isSMulRegular_p_tensor p _ (PreTilt R p)
      ((tiltLocallyConstant (p := p) (R := R)).obj A) _ _ _ _ _ _ _
      ((CommAlgCat.wittVector p (PreTilt R p)).obj (tiltLocallyConstant.obj A)).algebra _ Λ _ _
      (RingHom.ext (CommAlgCat.algebraMap_wittVector_obj p (tiltLocallyConstant.obj A))) hreg

variable [Algebra ℤ_[p] (WittVector p (PreTilt R p))] [Algebra ℤ_[p] Λ]
  [IsScalarTower ℤ_[p] (WittVector p (PreTilt R p)) Λ]

/-- The base change `Λ ⊗ W(LC(A)) → Λ ⊗ W(R♭ ⊗ LC(A))` at a test ring `A`. -/
private noncomputable def ellAdicBaseChangeApp (A : TestRingCat.{0}) :
    Λ ⊗[ℤ_[p]] (ellAdicCoeff p).obj A →ₗ[Λ]
      (wittTiltLocallyConstant (p := p) (R := R) Λ).obj A :=
  @wittLocallyConstantBaseChange p _ (PreTilt R p) _ _ _ _ _ (PrimeSpectrum A.obj) _ Λ _ _ _ _
    ((CommAlgCat.wittVector p (PreTilt R p)).obj (tiltLocallyConstant.obj A)).algebra
    (CommAlgCat.algebraMap_wittVector_obj p (tiltLocallyConstant.obj A))

/-- `ellAdicBaseChangeApp` sends `l ⊗ w` to `l ⊗ W(LC(A) → R♭ ⊗ LC(A))(w)`. -/
private theorem ellAdicBaseChangeApp_tmul (A : TestRingCat.{0}) (l : Λ)
    (w : WittVector p (LocallyConstant (PrimeSpectrum A.obj) (ZMod p))) :
    ellAdicBaseChangeApp (R := R) Λ A (l ⊗ₜ w) =
      l ⊗ₜ[WittVector p (PreTilt R p)]
        (show (CommAlgCat.wittVector p (PreTilt R p)).obj (tiltLocallyConstant.obj A) from
          _root_.WittVector.map (Algebra.TensorProduct.includeRight (R := ZMod p)
            (A := PreTilt R p) (B := LocallyConstant (PrimeSpectrum A.obj) (ZMod p))).toRingHom
              w) :=
  @wittLocallyConstantBaseChange_tmul p _ (PreTilt R p) _ _ _ _ _ (PrimeSpectrum A.obj) _ Λ _ _ _ _
    ((CommAlgCat.wittVector p (PreTilt R p)).obj (tiltLocallyConstant.obj A)).algebra
    (CommAlgCat.algebraMap_wittVector_obj p (tiltLocallyConstant.obj A)) l w

/-- The maps `ellAdicBaseChangeApp` are natural in the test ring. -/
private theorem ellAdicBaseChangeApp_naturality {A A' : TestRingCat.{0}} (f : A ⟶ A')
    (x : Λ ⊗[ℤ_[p]] (ellAdicCoeff p).obj A) :
    ellAdicBaseChangeApp (R := R) Λ A' (((ellAdicCoeff p).map f).hom.lTensor Λ x) =
      ((wittTiltLocallyConstant (p := p) (R := R) Λ).map f).hom
        (ellAdicBaseChangeApp (R := R) Λ A x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul l w =>
    rw [LinearMap.lTensor_tmul]
    refine (ellAdicBaseChangeApp_tmul Λ A' l _).trans (.trans ?_
      (congrArg _ (ellAdicBaseChangeApp_tmul Λ A l w)).symm)
    refine congrArg (l ⊗ₜ[WittVector p (PreTilt R p)] ·) (.trans ?_
      (CommAlgCat.wittVector_map_hom_apply p
        ((tiltLocallyConstant (p := p) (R := R)).map f) _).symm)
    -- In coordinates, both sides send `w` to the pull-backs of the coordinates of `w`.
    refine _root_.WittVector.ext fun n ↦ (_root_.WittVector.map_coeff _ _ n).trans ?_
    refine (congrArg _ (LocallyConstant.coeff_wittComap p _ w n)).trans (.trans ?_
      ((_root_.WittVector.map_coeff _ _ n).trans
        (congrArg _ (_root_.WittVector.map_coeff _ w n))).symm)
    rfl

/-- The natural map `Λ ⊗ W(LC(A)) → (Λ ⊗ W(R♭ ⊗ LC(A)))^`. -/
private noncomputable def ellAdicToCompletion :
    (ellAdicCoeff p).scalarExtension Λ ⟶
      wittTiltLocallyConstant (p := p) (R := R) Λ ⋙
        ModuleCat.adicCompletion (Ideal.span {(p : Λ)}) :=
  { app A := (ModuleCat.extendScalarsAlgebraMapIso ((ellAdicCoeff p).obj A)).hom ≫
      ModuleCat.ofHom (ellAdicBaseChangeApp (R := R) Λ A)
    naturality A A' f := by
      refine (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality_assoc
        ((ellAdicCoeff p).map f) _).trans ?_
      rw [Category.assoc]
      exact congrArg (_ ≫ ·) (ModuleCat.hom_ext (LinearMap.ext
        (ellAdicBaseChangeApp_naturality Λ f))) } ≫
    (wittTiltLocallyConstant (p := p) (R := R) Λ).whiskerLeft
      (ModuleCat.adicCompletionOf (Ideal.span {(p : Λ)}))

/-- `ellAdicToCompletion` sends `l ⊗ w` to the class of its image in `Λ ⊗ W(R♭ ⊗ LC(A))`. -/
private theorem ellAdicToCompletion_app_tmul (A : TestRingCat.{0}) (l : Λ)
    (w : (ellAdicCoeff p).obj A) :
    ((ellAdicToCompletion (R := R) Λ).app A).hom (l ⊗ₜ[ℤ_[p], algebraMap ℤ_[p] Λ] w) =
      AdicCompletion.of (Ideal.span {(p : Λ)})
        ((wittTiltLocallyConstant (p := p) (R := R) Λ).obj A)
        (ellAdicBaseChangeApp (R := R) Λ A (l ⊗ₜ w)) :=
  (LinearMap.congr_fun (ModuleCat.adicCompletionOf_app_hom (Ideal.span {(p : Λ)})
      ((wittTiltLocallyConstant (p := p) (R := R) Λ).obj A)) _).trans <|
    congrArg (fun x ↦ AdicCompletion.of (Ideal.span {(p : Λ)})
        ((wittTiltLocallyConstant (p := p) (R := R) Λ).obj A)
          (ellAdicBaseChangeApp (R := R) Λ A x))
      (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul ((ellAdicCoeff p).obj A) l w)

/-- `ellAdicToCompletion`, as a map of `ℤ_p`-modules out of `Λ ⊗ W(LC(A))`. -/
private noncomputable def ellAdicToCompletionPadicInt :
    𝟭 TestRingCat.{0} ⋙ (ellAdicCoeff p ⋙ MonoidalCategory.tensorLeft (ModuleCat.of ℤ_[p] Λ)) ⟶
      (wittTiltLocallyConstant (p := p) (R := R) Λ ⋙
        ModuleCat.adicCompletion (Ideal.span {(p : Λ)})) ⋙
          ModuleCat.restrictScalars (algebraMap ℤ_[p] Λ) where
  app A := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (algebraMap ℤ_[p] Λ)).obj
      (((wittTiltLocallyConstant (p := p) (R := R) Λ) ⋙
        ModuleCat.adicCompletion (Ideal.span {(p : Λ)})).obj A))
    { toFun x := AdicCompletion.of (Ideal.span {(p : Λ)})
        ((wittTiltLocallyConstant (p := p) (R := R) Λ).obj A) (ellAdicBaseChangeApp (R := R) Λ A x)
      map_add' x y := (congrArg _ (map_add _ x y)).trans (map_add _ _ _)
      map_smul' r x := by
        rw [← algebraMap_smul Λ r x, map_smul, map_smul]
        rfl }
  naturality A A' f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (congrArg (AdicCompletion.of (Ideal.span {(p : Λ)})
      ((wittTiltLocallyConstant (p := p) (R := R) Λ).obj A'))
        (ellAdicBaseChangeApp_naturality Λ f x)).trans
      (AdicCompletion.map_of _ ((wittTiltLocallyConstant (p := p) (R := R) Λ).map f).hom _).symm

/-- The `ℤ_p`-module `W(LC(X, 𝔽_p))` is derived `p`-complete. -/
private theorem isDerivedComplete_witt (X : Type*) [TopologicalSpace X] :
    IsDerivedComplete (Ideal.span {(p : ℤ_[p])})
      (_root_.WittVector p (LocallyConstant X (ZMod p))) := by
  rw [← isDerivedComplete_map_iff (S := _root_.WittVector p (LocallyConstant X (ZMod p))),
    Ideal.map_span_natCast]
  rcases isEmpty_or_nonempty X with hX | hX
  · have : Subsingleton (LocallyConstant X (ZMod p)) := inferInstance
    have : Subsingleton (_root_.WittVector p (LocallyConstant X (ZMod p))) := inferInstance
    exact .of_isAdicComplete
  · have : CharP (LocallyConstant X (ZMod p)) p := inferInstance
    exact .of_isAdicComplete

/-- The `p`-adic completion of a `Λ`-module is derived `p`-complete over `ℤ_p`. -/
private theorem isDerivedComplete_restrictScalars_adicCompletion (M : ModuleCat.{0} Λ) :
    IsDerivedComplete (Ideal.span {(p : ℤ_[p])})
      ((ModuleCat.restrictScalars (algebraMap ℤ_[p] Λ)).obj
        ((ModuleCat.adicCompletion (Ideal.span {(p : Λ)})).obj M)) := by
  let : Module Λ ((ModuleCat.restrictScalars (algebraMap ℤ_[p] Λ)).obj
      ((ModuleCat.adicCompletion (Ideal.span {(p : Λ)})).obj M)) :=
    inferInstanceAs (Module Λ (AdicCompletion (Ideal.span {(p : Λ)}) M))
  have : IsScalarTower ℤ_[p] Λ ((ModuleCat.restrictScalars (algebraMap ℤ_[p] Λ)).obj
      ((ModuleCat.adicCompletion (Ideal.span {(p : Λ)})).obj M)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  rw [← isDerivedComplete_map_iff (S := Λ), Ideal.map_span_natCast]
  have := AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (p : Λ)) (M := M)
  exact IsDerivedComplete.of_isAdicComplete (I := Ideal.span {(p : Λ)})
    (M := AdicCompletion (Ideal.span {(p : Λ)}) M)

/-- The map `Λ ⊗ W(LC(A)) → (Λ ⊗ W(R♭ ⊗ LC(A)))^` is an isomorphism modulo `p`. -/
private theorem isSMulReductionMod_comp_ellAdicToCompletionPadicInt (A : TestRingCat.{0}) :
    IsSMulReductionMod (p : ℤ_[p]) fun x ↦ (Submodule.mkQ ((p : ℤ_[p]) •
      (⊤ : Submodule ℤ_[p] ((((wittTiltLocallyConstant (p := p) (R := R) Λ) ⋙
        ModuleCat.adicCompletion (Ideal.span {(p : Λ)})) ⋙
          ModuleCat.restrictScalars (algebraMap ℤ_[p] Λ)).obj A))))
            ((ellAdicToCompletionPadicInt (p := p) (R := R) Λ).app A x) := by
  let M := (wittTiltLocallyConstant (p := p) (R := R) Λ).obj A
  let X := (ModuleCat.restrictScalars (algebraMap ℤ_[p] Λ)).obj
    ((ModuleCat.adicCompletion (Ideal.span {(p : Λ)})).obj M)
  let q : AdicCompletion (Ideal.span {(p : Λ)}) M →+ X ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] X)) :=
    (Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] X))).toAddMonoidHom
  have h : IsSMulReductionMod (p : ℤ_[p])
      (Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] X))) :=
    (isSMulReductionMod_iff _ _).2
      ⟨Submodule.mkQ_surjective _, LinearMap.exact_lsmul_mkQ_smul_top (↑X) _⟩
  have h₁ : IsSMulReductionMod (p : Λ) q := by
    simp only [isSMulReductionMod_iff, Nat.cast_smul_eq_nsmul] at h ⊢
    exact h
  have h₂ : IsSMulReductionMod p
      (q.comp (AdicCompletion.of (Ideal.span {(p : Λ)}) M).toAddMonoidHom) := by
    have := h₁.comp_adicCompletionOf
    simp only [isSMulReductionMod_iff, Nat.cast_smul_eq_nsmul] at this ⊢
    exact this
  have h₃ := @isSMulReductionMod_comp_wittLocallyConstantBaseChange p _ (PreTilt R p) _ _ _ _ _
    (PrimeSpectrum A.obj) _ Λ _ _ _ _
    ((CommAlgCat.wittVector p (PreTilt R p)).obj (tiltLocallyConstant.obj A)).algebra
    (CommAlgCat.algebraMap_wittVector_obj p (tiltLocallyConstant.obj A)) _ _ _ h₂
  simp only [isSMulReductionMod_iff, Nat.cast_smul_eq_nsmul] at h₃ ⊢
  exact h₃

/-- Completed base change: the map `Λ ⊗ W(LC(A)) → (Λ ⊗ W(R♭ ⊗ LC(A)))^` is bijective on the
cohomology of `N`, when the cohomology with coefficients `ℤ_p` is finitely generated. -/
private theorem isExtComparisonBijective_ellAdicToCompletion
    [HasExt.{t} (TestRingCat.{0} ⥤ AddCommGrpCat.{0})]
    (hreg : IsSMulRegular Λ (p : Λ)) [IsAdicComplete (Ideal.span {(p : Λ)}) Λ]
    {N : TestRingCat.{0} ⥤ AddCommGrpCat.{0}} (hN : Functor.HasFlatBaseChange.{t} N)
    (hfin : ∀ n, Module.Finite ℤ_[p]
      (Abelian.ExtWithAction.{t} (Functor.moduleScalarAction (ellAdicCoeff p)) N n)) :
    Functor.IsExtComparisonBijective.{t, t} (𝟭 _)
      (Functor.moduleCoeffMap (φ := 𝟭 TestRingCat.{0})
        (ellAdicToCompletionPadicInt (p := p) (R := R) Λ)) (𝟙 N) := by
  have hregZ : IsSMulRegular Λ (p : ℤ_[p]) := by
    rw [isSMulRegular_natCast_iff] at hreg ⊢
    exact hreg
  have : Module.IsTorsionFree ℤ_[p] Λ := ⟨fun _ ha ↦ hregZ.of_isHausdorff ha.ne_zero⟩
  have : Module.Flat ℤ_[p] Λ := Module.Flat.of_isBezout
  refine hN.isExtComparisonBijective_of_isSMulReductionMod (π := (p : ℤ_[p]))
    .of_isAdicComplete ?_ (fun A ↦ ?_) (fun A ↦ ?_) (fun A ↦ ?_) (fun A ↦ ?_) _
    (fun n _ ↦ have := hfin n; Module.rank_lt_aleph0 _ _) fun A ↦ ?_
  · rw [map_natCast]
    exact .of_isAdicComplete
  · exact isDerivedComplete_witt _
  · exact isDerivedComplete_restrictScalars_adicCompletion Λ _
  · have h := WittVector.isSMulRegular_locallyConstant p (X := PrimeSpectrum A.obj) (R := ZMod p) 1
    rw [pow_one] at h
    exact h
  · have h := (isSMulRegular_wittTiltLocallyConstant (p := p) (R := R) Λ hreg A).adicCompletion
    rw [isSMulRegular_natCast_iff] at h ⊢
    exact h
  · exact isSMulReductionMod_comp_ellAdicToCompletionPadicInt Λ A

/-- The natural map `Λ ⊗ W(LC(A)) → P_Λ(R♭ ⊗ LC(A))` of `Λ`-modules. -/
private noncomputable def ellAdicToPeriod :
    (ellAdicCoeff p).scalarExtension Λ ⟶
      tiltLocallyConstant (p := p) (R := R) ⋙ CommAlgCat.periodAlg p (PreTilt R p) Λ ⋙
        forget₂ (CommAlgCat.{0} Λ) (AlgCat.{0} Λ) ⋙
          forget₂ (AlgCat.{0} Λ) (ModuleCat.{0} Λ) :=
  ellAdicToCompletion Λ ≫ (tiltLocallyConstant (p := p) (R := R)).whiskerLeft
    (CommAlgCat.periodAlgModuleIso p (PreTilt R p) Λ).hom

/-- The map `Λ ⊗ W(LC(A)) → P_Λ(R♭ ⊗ LC(A))` is bijective on the cohomology of `N`, when the
cohomology with coefficients `ℤ_p` is finitely generated. -/
private theorem isExtComparisonBijective_ellAdicToPeriod
    [HasExt.{t} (TestRingCat.{0} ⥤ AddCommGrpCat.{0})]
    (hreg : IsSMulRegular Λ (p : Λ)) [IsAdicComplete (Ideal.span {(p : Λ)}) Λ]
    {N : TestRingCat.{0} ⥤ AddCommGrpCat.{0}} (hN : Functor.HasFlatBaseChange.{t} N)
    (hfin : ∀ n, Module.Finite ℤ_[p]
      (Abelian.ExtWithAction.{t} (Functor.moduleScalarAction (ellAdicCoeff p)) N n)) :
    Functor.IsExtComparisonBijective.{t, t} (𝟭 _)
      (Functor.moduleCoeffMap (((ellAdicCoeff p).scalarExtension Λ).leftUnitor.hom ≫
        ellAdicToPeriod (p := p) (R := R) Λ)) (𝟙 N) := by
  refine (Functor.isExtComparisonBijective_iff_of_coeff_iso
    (Functor.scalarExtensionForgetIso (ellAdicCoeff p) Λ)
    (Functor.isoWhiskerRight ((tiltLocallyConstant (p := p) (R := R)).isoWhiskerLeft
      (CommAlgCat.periodAlgModuleIso p (PreTilt R p) Λ)) (forget₂ _ AddCommGrpCat.{0})).symm
        ?_).2 (isExtComparisonBijective_ellAdicToCompletion (R := R) Λ hreg hN hfin)
  refine NatTrans.ext <| funext fun A ↦ AddCommGrpCat.hom_ext ?_
  refine TensorAlong.addHom_ext (f := algebraMap ℤ_[p] Λ) fun l w ↦ ?_
  rw [TensorAlong.tmul_def]
  refine (Iso.hom_inv_id_apply ((CommAlgCat.periodAlgModuleIso p (PreTilt R p) Λ).app
    (tiltLocallyConstant.obj A)) _).trans ?_
  refine (ellAdicToCompletion_app_tmul (R := R) Λ A l w).trans ?_
  exact (congrArg ((ellAdicToCompletionPadicInt (p := p) (R := R) Λ).app A)
    (Functor.scalarExtensionForgetIso_hom_app_tmul (ellAdicCoeff p) Λ A l w)).symm

/-- The composite `Λ ⊗ W(LC(T)) → P_Λ(R♭ ⊗ LC(T)) → P_Λ(S♭)` sends `1 ⊗ w` to the class of
`1 ⊗ W(LC(T) → S♭)(w)`. -/
private theorem periodAlg_map_primitiveAlgebraMap_ellAdicToPeriod (c : PadicTest p R)
    (w : WittVector p (LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p))) :
    ((CommAlgCat.periodAlg p (PreTilt R p) Λ ⋙
      forget₂ (CommAlgCat.{0} Λ) (AlgCat.{0} Λ) ⋙ forget₂ (AlgCat.{0} Λ) (ModuleCat.{0} Λ)).map
        (primitiveAlgebraMap.app c)).hom
          (((ellAdicToPeriod (p := p) (R := R) Λ).app (genericTest.obj c)).hom
            ((1 : Λ) ⊗ₜ[ℤ_[p], algebraMap ℤ_[p] Λ]
              (show (ellAdicCoeff p).obj (genericTest.obj c) from w))) =
      (show (periodAlg Λ).obj c from
        AdicCompletion.of _ _ (1 ⊗ₜ[WittVector p (PreTilt R p)]
          (show (CommAlgCat.wittVector p (PreTilt R p)).obj (tilt.obj c) from
            _root_.WittVector.map c.locallyConstantToTiltRing w))) := by
  let A := genericTest.obj c
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((CommAlgCat.periodAlgModuleIso p (PreTilt R p) Λ).hom.naturality
      (primitiveAlgebraMap.app c))) _).symm.trans <| .trans (congrArg
        ((CommAlgCat.periodAlgModuleIso p (PreTilt R p) Λ).hom.app (tilt.obj c)).hom ?_)
          (CommAlgCat.periodAlgModuleIso_hom_app_of p (PreTilt R p) Λ (tilt.obj c) _)
  refine (congrArg _ (ellAdicToCompletion_app_tmul (R := R) Λ A 1 w)).trans ?_
  refine (AdicCompletion.map_of _ _ _).trans (congrArg _ ?_)
  refine (congrArg _ (ellAdicBaseChangeApp_tmul (R := R) Λ A 1 w)).trans ?_
  refine congrArg ((1 : Λ) ⊗ₜ[WittVector p (PreTilt R p)] ·) ?_
  refine (CommAlgCat.wittVector_map_hom_apply p (primitiveAlgebraMap.app c) _).trans ?_
  -- In coordinates, the primitive map sends `1 ⊗ f` to the image of `f` in `S♭`.
  refine _root_.WittVector.ext fun n ↦ (_root_.WittVector.map_coeff _ _ n).trans ?_
  refine (congrArg _ (_root_.WittVector.map_coeff _ w n)).trans
    (.trans ?_ (_root_.WittVector.map_coeff _ w n).symm)
  refine (AlgHom.congr_fun (primitiveAlgebraMap_app_hom c) _).trans
    ((c.primitiveMap_tmul 1 (w.coeff n)).trans ?_)
  rw [map_one, one_mul]
  rfl

variable (K : Type) [CommRing K] [Algebra Λ K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] Λ K]
  {Ψ : PadicTest p R ⥤ ModuleCat.{0} K}

/-- The primitive period map `K ⊗_{ℤ_p} W(LC(T)) → Ψ(S)`, as a map of functors to `K`-modules. -/
private noncomputable def primitivePeriodMapLinear (e : periodCoeff Λ K ≅ Ψ) :
    genericTest ⋙ (ellAdicCoeff p).scalarExtension K ⟶ Ψ :=
  genericTest.whiskerLeft
      ((Functor.scalarExtensionCompIso (ellAdicCoeff p) (IsScalarTower.toAlgHom ℤ_[p] Λ K)).inv ≫
        Functor.whiskerRight (ellAdicToPeriod (p := p) (R := R) Λ)
          (ModuleCat.extendScalars (algebraMap Λ K))) ≫
    Functor.whiskerRight primitiveAlgebraMap (CommAlgCat.periodCoeff p (PreTilt R p) Λ K) ≫ e.hom

variable {Λ K} in
/-- The **primitive map with period coefficients**. For a functor `Ψ` from `p`-adic tests to
`K`-modules with an isomorphism `e : K ⊗_Λ P_Λ(S♭) ≅ Ψ(S)`, it is the natural map
`K ⊗_{ℤ_p} W(LC(T, 𝔽_p)) → Ψ(S)`, where `T` is the generic ring of the test `S`, that sends `a ⊗ w`
to the image under `e` of `a ⊗ 1 ⊗ W(LC(T, 𝔽_p) → S♭)(w)` (`primitivePeriodMap_app_tmul`). -/
noncomputable def primitivePeriodMap (e : periodCoeff Λ K ≅ Ψ) :
    genericTest ⋙ (ellAdicCoeff p ⋙ MonoidalCategory.tensorLeft (ModuleCat.of ℤ_[p] K)) ⋙
        forget₂ (ModuleCat.{0} ℤ_[p]) AddCommGrpCat.{0} ⟶
      Ψ ⋙ forget₂ (ModuleCat.{0} K) AddCommGrpCat.{0} :=
  genericTest.whiskerLeft (Functor.scalarExtensionForgetIso (ellAdicCoeff p) K).inv ≫
    Functor.moduleCoeffMap (primitivePeriodMapLinear Λ K e)

variable {Λ K} in
/-- The primitive period map sends `a ⊗ w` to the image of `a ⊗ 1 ⊗ W(LC(T, 𝔽_p) → S♭)(w)`. -/
theorem primitivePeriodMap_app_tmul (e : periodCoeff Λ K ≅ Ψ) (c : PadicTest p R) (a : K)
    (w : WittVector p (LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p))) :
    (primitivePeriodMap e).app c (a ⊗ₜ[ℤ_[p]] w) =
      (e.hom.app c).hom (a ⊗ₜ[Λ, algebraMap Λ K]
        (show (periodAlg Λ).obj c from
          AdicCompletion.of _ _ (1 ⊗ₜ[WittVector p (PreTilt R p)]
            (show (CommAlgCat.wittVector p (PreTilt R p)).obj (tilt.obj c) from
              _root_.WittVector.map c.locallyConstantToTiltRing w)))) := by
  let Φ := ellAdicCoeff p
  let A := genericTest.obj c
  let w' : Φ.obj A := w
  let x : (Φ.scalarExtension Λ).obj A := (1 : Λ) ⊗ₜ[ℤ_[p], algebraMap ℤ_[p] Λ] w'
  have h₁ : (Functor.scalarExtensionForgetIso Φ K).inv.app A (a ⊗ₜ[ℤ_[p]] w') =
      a ⊗ₜ[ℤ_[p], algebraMap ℤ_[p] K] w' :=
    (congrArg _ (Functor.scalarExtensionForgetIso_hom_app_tmul Φ K A a w').symm).trans
      (Iso.hom_inv_id_app_apply (Functor.scalarExtensionForgetIso Φ K) A _)
  have h₂ : ((Functor.scalarExtensionCompIso Φ (IsScalarTower.toAlgHom ℤ_[p] Λ K)).inv.app A).hom
      (a ⊗ₜ[ℤ_[p], algebraMap ℤ_[p] K] w') = a ⊗ₜ[Λ, algebraMap Λ K] x :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (Functor.scalarExtensionCompIso_inv_app Φ _ A)) _).trans <|
        ModuleCat.extendScalarsComp'_hom_app_tmul (algebraMap ℤ_[p] Λ) (algebraMap Λ K)
          (algebraMap ℤ_[p] K) (IsScalarTower.algebraMap_eq _ _ _) (Φ.obj A) a w'
  refine (congrArg ((primitivePeriodMapLinear Λ K e).app c).hom h₁).trans ?_
  refine congrArg (e.hom.app c).hom ?_
  refine (congrArg ((CommAlgCat.periodCoeff p (PreTilt R p) Λ K).map
    (primitiveAlgebraMap.app c)).hom (congrArg ((ModuleCat.extendScalars (algebraMap Λ K)).map
      ((ellAdicToPeriod (p := p) (R := R) Λ).app A)).hom h₂)).trans ?_
  refine (congrArg _ (ModuleCat.ExtendScalars.map_tmul (algebraMap Λ K) _ a x)).trans ?_
  refine (ModuleCat.ExtendScalars.map_tmul (algebraMap Λ K) _ a _).trans ?_
  exact congrArg (a ⊗ₜ[Λ, algebraMap Λ K] ·)
    (periodAlg_map_primitiveAlgebraMap_ellAdicToPeriod Λ c w)

variable {Λ K} in
/-- The primitive period map is `K`-linear: evaluating it at `k * a` in the left tensor factor is
evaluating it at `a` and then acting by `k` on `Ψ`. -/
theorem whiskerLeft_tensorLeftMk_mul_comp_primitivePeriodMap (e : periodCoeff Λ K ≅ Ψ) (k a : K) :
    genericTest.whiskerLeft (Functor.tensorLeftMk (k * a) (ellAdicCoeff p)) ≫
        primitivePeriodMap e =
      genericTest.whiskerLeft (Functor.tensorLeftMk a (ellAdicCoeff p)) ≫
        primitivePeriodMap e ≫ (Functor.moduleScalarAction Ψ k).asHom := by
  refine NatTrans.ext <| funext fun c ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun w ↦ ?_
  refine (congrArg ((primitivePeriodMap e).app c)
    (Functor.tensorLeftMk_app_apply (k * a) (ellAdicCoeff p) (genericTest.obj c) w)).trans ?_
  refine (primitivePeriodMap_app_tmul e c (k * a) w).trans ?_
  refine .trans ?_ (congrArg ((Functor.moduleScalarAction Ψ k).asHom.app c)
    ((congrArg ((primitivePeriodMap e).app c)
      (Functor.tensorLeftMk_app_apply a (ellAdicCoeff p) (genericTest.obj c) w)).trans
        (primitivePeriodMap_app_tmul e c a w))).symm
  refine (congrArg (e.hom.app c).hom
    (ModuleCat.ExtendScalars.smul_tmul (f := algebraMap Λ K) k a _).symm).trans ?_
  exact ((e.hom.app c).hom.map_smul k _).trans (Functor.moduleScalarAction_app_apply Ψ k c _).symm

variable {Λ K} in
/-- **The primitive comparison with period coefficients.** Suppose that `R♭` is a valuation ring,
that `(Λ, K)` is a period ring pair with `K` flat over `Λ`, that `N` and `N'` have flat base change,
and that the cohomology of `N` with coefficients `ℤ_p` is finitely generated over `ℤ_p`. If the
primitive map is bijective on cohomology along `α : N' ⟶ genericTest ⋙ N` with the almost
coefficients `b ↦ b ⊗ (R♭ ⊗_{A_inf} Λ) ⊗ 𝔪`, then the primitive period map
`K ⊗_{ℤ_p} W(LC(T, 𝔽_p)) → Ψ(S)` is bijective on cohomology along `α`. -/
theorem isExtComparisonBijective_primitivePeriodMap
    [IsDomain (PreTilt R p)] [ValuationRing (PreTilt R p)]
    [IsAdicComplete (Ideal.span {(p : R)}) R]
    [Algebra (WittVector p (PreTilt R p)) (PreTilt R p)]
    (hcc : algebraMap (WittVector p (PreTilt R p)) (PreTilt R p) =
      _root_.WittVector.constantCoeff)
    {ε ϖ : PreTilt R p} (hϖ : Associated ϖ.untilt (p : R))
    (hK : Perfectoid.IsPeriodRingPair ε Λ K) [Module.Flat Λ K]
    [HasExt.{t} (TestRingCat.{0} ⥤ AddCommGrpCat.{0})]
    [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{0})]
    {N : TestRingCat.{0} ⥤ AddCommGrpCat.{0}} {N' : PadicTest p R ⥤ AddCommGrpCat.{0}}
    (hN : Functor.HasFlatBaseChange.{t} N) (hN' : Functor.HasFlatBaseChange.{t'} N')
    (hfin : ∀ n, Module.Finite ℤ_[p]
      (Abelian.ExtWithAction.{t} (Functor.moduleScalarAction (ellAdicCoeff p)) N n))
    {α : N' ⟶ genericTest ⋙ N}
    (h : Functor.IsExtComparisonBijective.{t, t'} genericTest (Functor.moduleCoeffMap
      ((Functor.associator genericTest (tiltLocallyConstant (p := p) (R := R))
          (CommAlgCat.tensorModule (PreTilt R p) (ModuleCat.of (PreTilt R p)
            ((PreTilt R p ⊗[WittVector p (PreTilt R p)] Λ) ⊗[PreTilt R p]
              IsLocalRing.maximalIdeal (PreTilt R p))))).inv ≫
        Functor.whiskerRight primitiveAlgebraMap
          (CommAlgCat.tensorModule (PreTilt R p) (ModuleCat.of (PreTilt R p)
            ((PreTilt R p ⊗[WittVector p (PreTilt R p)] Λ) ⊗[PreTilt R p]
              IsLocalRing.maximalIdeal (PreTilt R p)))))) α)
    (e : periodCoeff Λ K ≅ Ψ) :
    Functor.IsExtComparisonBijective.{t, t'} genericTest (primitivePeriodMap e) α := by
  have (A : TestRingCat.{0}) := perfectRing_tiltLocallyConstant (p := p) (R := R) A
  have (A : TestRingCat.{0}) :
      Module.Flat (PreTilt R p) ((tiltLocallyConstant (p := p) (R := R)).obj A) :=
    inferInstanceAs (Module.Flat (PreTilt R p)
      (PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum A.obj) (ZMod p)))
  have (c : PadicTest p R) : PerfectRing (tilt.obj c) p :=
    c.perfectRing_tilt_and_exists_associated_untilt_isLeftRegular.1
  have (c : PadicTest p R) : Module.Flat (PreTilt R p) (tilt.obj c) :=
    flat_tiltRing_of_associated_untilt hϖ c
  have : Module.Flat (PreTilt R p) (IsLocalRing.maximalIdeal (PreTilt R p)) :=
    Module.Flat.of_isBezout
  obtain ⟨t, ht, hu⟩ := hK.exists_mem_ideal_maximalIdeal_isUnit
  have hreg : IsSMulRegular Λ (p : Λ) := hK.isRegular_natCast.left.isSMulRegular
  have := hK.isAdicComplete
  have h₂ := Functor.IsExtComparisonBijective.periodCoeff_of_ideal hcc
    (IsLocalRing.maximalIdeal.isMaximal (PreTilt R p)).isPrime.isRadical hreg ht hu hN
    (fun G n ↦ hN'.bijective Λ K _ n) h
  have h₁ := (Functor.isExtComparisonBijective_extendScalars_iff_tensorLeft K).2 <|
    (isExtComparisonBijective_ellAdicToPeriod (R := R) Λ hreg hN hfin).tensorLeft K
      (hN.bijective Λ K _) (hN.bijective Λ K _)
  have hα : α ≫ genericTest.whiskerLeft (𝟙 N) = α := Category.comp_id α
  have h₃ := h₁.comp h₂
  rw [hα] at h₃
  exact (Functor.isExtComparisonBijective_iff_of_coeff_iso (φ := genericTest)
    ((Functor.scalarExtensionForgetIso (ellAdicCoeff p) K).symm ≪≫
      Functor.isoWhiskerRight (Functor.scalarExtensionCompIso (ellAdicCoeff p)
        (IsScalarTower.toAlgHom ℤ_[p] Λ K)).symm (forget₂ _ AddCommGrpCat.{0}))
    (Functor.isoWhiskerRight e.symm (forget₂ _ AddCommGrpCat.{0})) <|
        NatTrans.ext <| funext fun c ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦
          Iso.hom_inv_id_apply (e.app c) _).2 h₃

end PadicTest

end TauCeti
