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
import TauCeti.Algebra.Regular.NatCast
import TauCeti.Algebra.Regular.ReductionMod
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.BaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.ExtendScalars
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.CompletedBaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Push.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Along
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.AdicCompletion
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Comparison
import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Flat
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.LocallyConstant
import TauCeti.RingTheory.WittVector.Tensor.PadicInt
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
cohomology when the primitive map is so with almost coefficients. The bijectivity needs `R` to be
`p`-adically complete and `R♭` to be a valuation ring that contains an element whose untilt is
associated to `p`.

The proof factors the map through `K ⊗_Λ P_Λ(R♭ ⊗ LC(T, 𝔽_p))`. The first factor comes from
`Λ ⊗_{ℤ_p} W(LC(A)) → P_Λ(R♭ ⊗ LC(A))`, for `A` a test ring. It is an isomorphism modulo `p`, and
its target is `p`-complete and `p`-torsion-free, so completed base change applies as soon as the
cohomology with coefficients `ℤ_p` is finitely generated. The second factor is the primitive map
with period coefficients (`CategoryTheory.Functor.IsExtComparisonBijective.periodCoeff`).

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

namespace PadicTest

open TestRingCat (ellAdicCoeff)
open scoped ChangeOfRings Pointwise

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)]
  [Algebra (ZMod p) (PreTilt R p)]

/-- The `A_inf`-algebra structure of `W(R♭ ⊗ LC(A))`, seen as Witt vectors of a tensor product. -/
private noncomputable abbrev wittTiltAlgebra (A : TestRingCat.{0}) :
    Algebra (WittVector p (PreTilt R p)) (WittVector p
      (PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum A.obj) (ZMod p))) :=
  ((CommAlgCat.wittVector p (PreTilt R p)).obj (tiltLocallyConstant.obj A)).algebra

/-- `A_inf` acts on `W(R♭ ⊗ LC(A))` through the map induced by `R♭ → R♭ ⊗ LC(A)`. -/
private theorem algebraMap_wittTilt (A : TestRingCat.{0}) (r : WittVector p (PreTilt R p)) :
    letI := wittTiltAlgebra (p := p) (R := R) A
    algebraMap (WittVector p (PreTilt R p)) (WittVector p
        (PreTilt R p ⊗[ZMod p] LocallyConstant (PrimeSpectrum A.obj) (ZMod p))) r =
      _root_.WittVector.map (algebraMap (PreTilt R p) _) r :=
  CommAlgCat.algebraMap_wittVector_obj p (tiltLocallyConstant.obj A) r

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
  let := WittVector.mapAlgebra p (PreTilt R p) ((tiltLocallyConstant (p := p) (R := R)).obj A)
  exact isSMulRegular_natCast_iff.2 <| _root_.WittVector.isSMulRegular_p_tensor p
    (RingHom.ext (CommAlgCat.algebraMap_wittVector_obj p (tiltLocallyConstant.obj A)))
    (isSMulRegular_natCast_iff.1 hreg)

variable [Algebra ℤ_[p] (WittVector p (PreTilt R p))] [Algebra ℤ_[p] Λ]
  [IsScalarTower ℤ_[p] (WittVector p (PreTilt R p)) Λ]

/-- The base change `Λ ⊗ W(LC(A)) → Λ ⊗ W(R♭ ⊗ LC(A))` at a test ring `A`. -/
private noncomputable def ellAdicBaseChangeApp (A : TestRingCat.{0}) :
    Λ ⊗[ℤ_[p]] (ellAdicCoeff p).obj A →ₗ[Λ]
      (wittTiltLocallyConstant (p := p) (R := R) Λ).obj A :=
  letI := wittTiltAlgebra (p := p) (R := R) A
  _root_.WittVector.padicIntBaseChange p (algebraMap_wittTilt A) Λ

/-- `ellAdicBaseChangeApp` sends `l ⊗ w` to `l ⊗ W(LC(A) → R♭ ⊗ LC(A))(w)`. -/
private theorem ellAdicBaseChangeApp_tmul (A : TestRingCat.{0}) (l : Λ)
    (w : WittVector p (LocallyConstant (PrimeSpectrum A.obj) (ZMod p))) :
    ellAdicBaseChangeApp (R := R) Λ A (l ⊗ₜ w) =
      l ⊗ₜ[WittVector p (PreTilt R p)]
        (show (CommAlgCat.wittVector p (PreTilt R p)).obj (tiltLocallyConstant.obj A) from
          _root_.WittVector.map (Algebra.TensorProduct.includeRight (R := ZMod p)
            (A := PreTilt R p) (B := LocallyConstant (PrimeSpectrum A.obj) (ZMod p))).toRingHom
              w) :=
  -- `ellAdicBaseChangeApp Λ A` is `padicIntBaseChange` for this algebra structure, by definition.
  letI := wittTiltAlgebra (p := p) (R := R) A
  _root_.WittVector.padicIntBaseChange_tmul p (algebraMap_wittTilt A) Λ l w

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
    -- `tiltLocallyConstant.map f` is the identity of `R♭` tensored with the pull-back along `f`, by
    -- definition, so it sends `1 ⊗ g` to `1 ⊗` the pull-back of `g`.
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
      -- What remains is the naturality of `ellAdicBaseChangeApp`, as an equality of morphisms.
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
  -- By definition, the component is `extendScalarsAlgebraMapIso`, then `ellAdicBaseChangeApp`, then
  -- `adicCompletionOf`. The two steps give the values of the last and of the first of these maps.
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
        -- `ℤ_p` acts on the restriction of scalars through `ℤ_p → Λ`, by definition.
        rfl }
  -- Both composites are evaluated at `x`, where the components are the maps `toFun` above.
  naturality A A' f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (congrArg (AdicCompletion.of (Ideal.span {(p : Λ)})
      ((wittTiltLocallyConstant (p := p) (R := R) Λ).obj A'))
        (ellAdicBaseChangeApp_naturality Λ f x)).trans
      (AdicCompletion.map_of _ ((wittTiltLocallyConstant (p := p) (R := R) Λ).map f).hom _).symm

/-- The values of `ellAdicToCompletionPadicInt`: it sends `x` to the class of its image in
`Λ ⊗ W(R♭ ⊗ LC(A))`. -/
private theorem ellAdicToCompletionPadicInt_app_apply (A : TestRingCat.{0})
    (x : Λ ⊗[ℤ_[p]] (ellAdicCoeff p).obj A) :
    (ellAdicToCompletionPadicInt (p := p) (R := R) Λ).app A x =
      AdicCompletion.of (Ideal.span {(p : Λ)})
        ((wittTiltLocallyConstant (p := p) (R := R) Λ).obj A)
        (ellAdicBaseChangeApp (R := R) Λ A x) :=
  -- This is the `toFun` field in the definition of `ellAdicToCompletionPadicInt`.
  rfl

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
  -- Restriction of scalars keeps the underlying additive group, by definition. So `X` and the
  -- completion of `M` are the same additive group, and the natural number `p` acts on both in the
  -- same way. This is used for `q`, and to read `hp` as a statement on `q` in `h₁`.
  let q : AdicCompletion (Ideal.span {(p : Λ)}) M →+ X ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] X)) :=
    (Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] X))).toAddMonoidHom
  have h : IsSMulReductionMod (p : ℤ_[p])
      (Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] X))) :=
    (isSMulReductionMod_iff _ _).2
      ⟨Submodule.mkQ_surjective _, LinearMap.exact_lsmul_mkQ_smul_top (↑X) _⟩
  have hp : IsSMulReductionMod p (Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] X))) :=
    isSMulReductionMod_natCast_iff.1 h
  have h₁ : IsSMulReductionMod (p : Λ) q := isSMulReductionMod_natCast_iff.2 hp
  have h₂ : IsSMulReductionMod p
      (q.comp (AdicCompletion.of (Ideal.span {(p : Λ)}) M).toAddMonoidHom) :=
    isSMulReductionMod_natCast_iff.1 h₁.comp_adicCompletionOf
  refine (congrArg (IsSMulReductionMod (p : ℤ_[p])) (funext fun x ↦
    congrArg q (ellAdicToCompletionPadicInt_app_apply (R := R) Λ A x))).mpr ?_
  let := wittTiltAlgebra (p := p) (R := R) A
  -- `ellAdicBaseChangeApp Λ A` is `padicIntBaseChange` for this algebra structure, by definition.
  exact isSMulReductionMod_natCast_iff.2 <|
    _root_.WittVector.isSMulReductionMod_comp_padicIntBaseChange p (algebraMap_wittTilt A)
      PerfectRing.bijective_frobenius.2 PerfectRing.bijective_frobenius.2 h₂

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
  · -- The module `(ellAdicCoeff p).obj A` is `W(LC(A))` by definition.
    exact _root_.WittVector.isDerivedComplete_span_natCast ℤ_[p]
  · exact isDerivedComplete_restrictScalars_adicCompletion (Submodule.fg_span_singleton _)
      (Ideal.map_span_natCast _ p).le _
  · have h := WittVector.isSMulRegular_locallyConstant p (X := PrimeSpectrum A.obj) (R := ZMod p) 1
    rw [pow_one] at h
    -- The module `(ellAdicCoeff p).obj A` is `W(LC(A))` by definition.
    exact h
  · have h := (isSMulRegular_wittTiltLocallyConstant (p := p) (R := R) Λ hreg A).adicCompletion
    rw [isSMulRegular_natCast_iff] at h ⊢
    -- Restriction of scalars keeps the underlying additive group, by definition, so multiplication
    -- by the natural number `p` is the same map on both sides.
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

/-- The components of `ellAdicToPeriod`. -/
private theorem ellAdicToPeriod_app (A : TestRingCat.{0}) :
    (ellAdicToPeriod (p := p) (R := R) Λ).app A =
      (ellAdicToCompletion Λ).app A ≫
        (CommAlgCat.periodAlgModuleIso p (PreTilt R p) Λ).hom.app (tiltLocallyConstant.obj A) := by
  simp [ellAdicToPeriod]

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
  -- The goal evaluates composites of natural transformations at `l ⊗ w`. The steps below follow
  -- `l ⊗ w` through the maps of the left composite, in which `periodAlgModuleIso` cancels, and the
  -- last one through the maps of the right composite.
  refine (congrArg ((CommAlgCat.periodAlgModuleIso p (PreTilt R p) Λ).inv.app
    (tiltLocallyConstant.obj A)).hom (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ellAdicToPeriod_app (R := R) Λ A)) _)).trans ?_
  refine (Iso.hom_inv_id_apply ((CommAlgCat.periodAlgModuleIso p (PreTilt R p) Λ).app
    (tiltLocallyConstant.obj A)) _).trans ?_
  refine (ellAdicToCompletion_app_tmul (R := R) Λ A l w).trans ?_
  exact ((congrArg ((ellAdicToCompletionPadicInt (p := p) (R := R) Λ).app A)
    (Functor.scalarExtensionForgetIso_hom_app_tmul (ellAdicCoeff p) Λ A l w)).trans
      (ellAdicToCompletionPadicInt_app_apply (R := R) Λ A (l ⊗ₜ w))).symm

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
  rw [ellAdicToPeriod_app]
  -- Naturality moves `periodAlgModuleIso` to the last place, where its value is known. The steps
  -- after that follow `1 ⊗ w` through the other maps.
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
  -- Both sides are the value of `locallyConstantToTiltRing` at the coordinate: the algebra
  -- `tilt.obj c` is `c.TiltRing` by definition.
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
/-- The values of `primitivePeriodMap e`: on `K ⊗ W(LC(T))`, it is the identification with
`K ⊗_Λ (Λ ⊗ W(LC(T)))`, followed by the base changes to `K` of `ellAdicToPeriod` and of the map that
the primitive map induces on `P_Λ`, followed by `e`. -/
private theorem primitivePeriodMap_app_apply (e : periodCoeff Λ K ≅ Ψ) (c : PadicTest p R)
    (x : K ⊗[ℤ_[p]] (ellAdicCoeff p).obj (genericTest.obj c)) :
    (primitivePeriodMap e).app c x =
      (e.hom.app c).hom (((CommAlgCat.periodCoeff p (PreTilt R p) Λ K).map
        (primitiveAlgebraMap.app c)).hom (((ModuleCat.extendScalars (algebraMap Λ K)).map
          ((ellAdicToPeriod (p := p) (R := R) Λ).app (genericTest.obj c))).hom
            (((Functor.scalarExtensionCompIso (ellAdicCoeff p)
              (IsScalarTower.toAlgHom ℤ_[p] Λ K)).inv.app (genericTest.obj c)).hom
                ((Functor.scalarExtensionForgetIso (ellAdicCoeff p) K).inv.app
                  (genericTest.obj c) x)))) :=
  -- This unfolds `primitivePeriodMap` and `primitivePeriodMapLinear`, whose components are
  -- composites of the components of the whiskered maps, by definition.
  rfl

variable {Λ K} in
/-- The primitive period map sends `a ⊗ w` to the image of `a ⊗ 1 ⊗ W(LC(T, 𝔽_p) → S♭)(w)`. -/
@[simp]
theorem primitivePeriodMap_app_tmul (e : periodCoeff Λ K ≅ Ψ) (c : PadicTest p R) (a : K)
    (w : WittVector p (LocallyConstant (PrimeSpectrum c.GenericRing) (ZMod p))) :
    dsimp% only [Functor.comp_obj, MonoidalCategory.curriedTensor_obj_obj, ModuleCat.forget₂_obj]
      ((primitivePeriodMap e).app c (a ⊗ₜ[ℤ_[p]] w)) =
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
  refine (primitivePeriodMap_app_apply e c (a ⊗ₜ[ℤ_[p]] w')).trans
    (congrArg (e.hom.app c).hom ?_)
  refine (congrArg ((CommAlgCat.periodCoeff p (PreTilt R p) Λ K).map
    (primitiveAlgebraMap.app c)).hom (congrArg ((ModuleCat.extendScalars (algebraMap Λ K)).map
      ((ellAdicToPeriod (p := p) (R := R) Λ).app A)).hom ((congrArg _ h₁).trans h₂))).trans ?_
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
  -- The composites are evaluated at `w`, one map after the other.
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
/-- **The primitive comparison with period coefficients.** Suppose that `R` is `p`-adically
complete, that `R♭` is a valuation ring containing an element `ϖ` whose untilt is associated to `p`,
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
  have (c : PadicTest p R) : PerfectRing (tilt.obj c) p :=
    c.perfectRing_tilt_and_exists_associated_untilt_isLeftRegular.1
  have (c : PadicTest p R) : Module.Flat (PreTilt R p) (tilt.obj c) :=
    flat_tiltRing_of_associated_untilt hϖ c
  have hreg : IsSMulRegular Λ (p : Λ) := hK.isRegular_natCast.left.isSMulRegular
  have := hK.isAdicComplete
  have h₂ := Functor.IsExtComparisonBijective.periodCoeff hcc hK hN
    (fun G n ↦ hN'.bijective Λ K _ n) h
  have h₁ := (Functor.isExtComparisonBijective_extendScalars_iff_tensorLeft K).2 <|
    (isExtComparisonBijective_ellAdicToPeriod (R := R) Λ hreg hN hfin).tensorLeft K
      (hN.bijective Λ K _) (hN.bijective Λ K _)
  have h₃ := h₁.comp h₂
  rw [Functor.whiskerLeft_id', Category.comp_id] at h₃
  exact (Functor.isExtComparisonBijective_iff_of_coeff_iso (φ := genericTest)
    ((Functor.scalarExtensionForgetIso (ellAdicCoeff p) K).symm ≪≫
      Functor.isoWhiskerRight (Functor.scalarExtensionCompIso (ellAdicCoeff p)
        (IsScalarTower.toAlgHom ℤ_[p] Λ K)).symm (forget₂ _ AddCommGrpCat.{0}))
    (Functor.isoWhiskerRight e.symm (forget₂ _ AddCommGrpCat.{0})) <|
        NatTrans.ext <| funext fun c ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
          -- `e` cancels in the formula for `primitivePeriodMap`. The rest of the formula is, by
          -- the definition of whiskering, the composite of the maps in `h₁` and `h₂`.
          exact (congrArg (e.inv.app c).hom (primitivePeriodMap_app_apply e c x)).trans
            (Iso.hom_inv_id_apply (e.app c) _)).2 h₃

end PadicTest

end TauCeti
