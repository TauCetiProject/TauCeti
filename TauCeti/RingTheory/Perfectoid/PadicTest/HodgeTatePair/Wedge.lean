/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FunctorTensor.MulPairing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Cocycle.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.ContractionPow
import TauCeti.LinearAlgebra.ExteriorAlgebra.DegreeScaling

/-!
# The wedge product and the Leibniz rule for contraction on Hodge–Tate pairs

On Hodge–Tate pairs `P = (S, M)` (with `T = S[1/p]` and `M = Tⁿ`), this file defines the wedge
product `⋀ M ⊗ ⋀ M ⟶ ⋀ M` and the grade involution of `⋀ M`,
and proves that the contraction cocycle is a graded derivation of the wedge product: the wedge
product carries the tensor square of the cocycle to the cocycle. It also shows that the degree-zero
projection `⋀ M ⟶ T` is multiplicative (for the multiplication `T ⊗ T ⟶ T`, which is
`CategoryTheory.Functor.mulPairing` of the generic ring) and fixed by the grade involution, and
that the grade involution anticommutes with the contraction class `κ`.

These are some of the ingredients of the binomial rule for the contraction powers
`κ_l(x ∧ y) = ∑ h ≤ l, C(l, h) (-1) ^ ((a + h) (l - h)) κ_h(x) · κ_{l-h}(y)`, where `x` is a class
in `Ext^a(P, Λ)` from a functor `P` with flat values, `y` is a total `Ext` class from a functor `L`
to `Λ = ⋀ M`, and `·` is the external product followed by the multiplication of `T`. The rule also
needs the graded-commutativity sign `(-1) ^ a` for moving `κ` past a class of degree `a`, which is
not proved here. The flat values of `⋀ M` and `T` are in
`TauCeti/RingTheory/Perfectoid/PadicTest/HodgeTatePair/Flat.lean`.

## Main definitions and results

* `TauCeti.PadicTest.HodgeTatePair.wedgePairing` (`wedgePairing_app_tmul`): the wedge product
  `⋀ M ⊗ ⋀ M ⟶ ⋀ M`.
* `TauCeti.PadicTest.HodgeTatePair.genericMulPairing` (`genericMulPairing_app_tmul`): the
  multiplication `T ⊗ T ⟶ T`.
* `TauCeti.PadicTest.HodgeTatePair.gradeInvolution` (`gradeInvolution_app_apply`): the grade
  involution of `⋀ M`, induced by `m ↦ -m`.
* `TauCeti.PadicTest.HodgeTatePair.wedgePairing_app_comp_contractionCocycle_component`: the
  Leibniz rule for the contraction cocycle, as a naturality square from its tensor square to
  itself.
* `TauCeti.PadicTest.HodgeTatePair.wedgePairing_comp_exteriorProj`: the degree-zero projection
  is multiplicative.
* `TauCeti.PadicTest.HodgeTatePair.mk₀_gradeInvolution_comp_totalExtClass`: the grade involution
  anticommutes with the contraction class.

## Provenance

Adapted from `New.Variety.HodgeTatePair.wedgePairing` and
`New.Variety.HodgeTatePair.tensorContractionCocycle_comp_wedgePairing` in
`src/Lib/PadicComparison/HodgeTate/Map.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

universe w u

open CategoryTheory Limits Abelian ExteriorAlgebra

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

variable (p R) in
/-- The wedge product pairing `⋀ M ⊗ ⋀ M ⟶ ⋀ M` on Hodge–Tate pairs, sending `x ⊗ₜ y` to
`x * y`. -/
noncomputable def wedgePairing :
    ((objectwiseTensor _).obj (exteriorAlg p R)).obj (exteriorAlg p R) ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (LinearMap.mul' ℤ (ExteriorAlgebra P.GenericRing P.FreeModule)).toAddMonoidHom
  -- Both sides evaluate on `a ⊗ₜ b`, via `TensorProduct.map_tmul`, `LinearMap.mul'_apply` and the
  -- unfolding of `(exteriorAlg p R).map f` (`exteriorAlg_map_apply`) to `semilinearMap`, to
  -- `semilinearMap _ a * semilinearMap _ b` and `semilinearMap _ (a * b)`.
  naturality P Q f := AddCommGrpCat.tensor_hom_ext
    fun (a b : ExteriorAlgebra P.GenericRing P.FreeModule) ↦ (map_mul (semilinearMap
      (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom)) a b).symm

-- `x` and `y` live in `(exteriorAlg p R).obj P`, as in `objectwiseTensor.hom_ext`, so that the
-- left-hand side can be rewritten there; the product is taken in the exterior algebra.
/-- The wedge product sends `x ⊗ₜ y` to `x * y`. -/
@[simp]
theorem wedgePairing_app_tmul (P : HodgeTatePair p R) (x y : (exteriorAlg p R).obj P) :
    (wedgePairing p R).app P
      (show (((objectwiseTensor _).obj (exteriorAlg p R)).obj (exteriorAlg p R)).obj P from
        x ⊗ₜ y) =
      HMul.hMul (α := ExteriorAlgebra P.GenericRing P.FreeModule)
        (β := ExteriorAlgebra P.GenericRing P.FreeModule) x y :=
  LinearMap.mul'_apply (R := ℤ) (A := ExteriorAlgebra P.GenericRing P.FreeModule)

variable (p R) in
/-- The multiplication `T ⊗ T ⟶ T` of the generic ring on Hodge–Tate pairs: `Functor.mulPairing`
of the ring-valued functor that `genericAddCommGrp p R` is built from, with source and target
written through `genericAddCommGrp p R` so that it composes with `exteriorProj p R`. -/
noncomputable def genericMulPairing :
    ((objectwiseTensor _).obj (genericAddCommGrp p R)).obj (genericAddCommGrp p R) ⟶
      genericAddCommGrp p R :=
  (forgetTest p R ⋙ genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⋙
    forget₂ CommRingCat.{u} RingCat.{u}).mulPairing

/-- The multiplication of the generic ring sends `a ⊗ₜ b` to `a * b`. -/
@[simp]
theorem genericMulPairing_app_tmul (P : HodgeTatePair p R) (a b : (genericAddCommGrp p R).obj P) :
    (genericMulPairing p R).app P
      (show (((objectwiseTensor _).obj (genericAddCommGrp p R)).obj
        (genericAddCommGrp p R)).obj P from a ⊗ₜ b) =
      HMul.hMul (α := P.GenericRing) (β := P.GenericRing) a b :=
  -- `genericAddCommGrp p R` unfolds to the ring-valued functor followed by
  -- `forget₂ RingCat AddCommGrpCat`, the target of `Functor.mulPairing`.
  Functor.mulPairing_app_tmul (forgetTest p R ⋙ genericFunctor ⋙
    forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⋙ forget₂ CommRingCat.{u} RingCat.{u}) P a b

/-- The degree-zero projection `⋀ M ⟶ T` is multiplicative. -/
theorem wedgePairing_comp_exteriorProj :
    wedgePairing p R ≫ exteriorProj p R =
      ((objectwiseTensor _).map (exteriorProj p R)).app (exteriorAlg p R) ≫
        ((objectwiseTensor _).obj (genericAddCommGrp p R)).map (exteriorProj p R) ≫
          genericMulPairing p R :=
  objectwiseTensor.hom_ext fun P x y ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, objectwiseTensor.map_app_app_tmul,
      objectwiseTensor.obj_map_app_tmul, genericMulPairing_app_tmul, exteriorProj_app_apply p R P x,
      exteriorProj_app_apply p R P y, wedgePairing_app_tmul, exteriorProj_app_apply]
    exact map_mul (M := ExteriorAlgebra P.GenericRing P.FreeModule)
      (algebraMapInv (R := P.GenericRing) (M := P.FreeModule)) x y

/-- The constant family of scalars `-1` is natural. -/
theorem genericRingMap_neg_one {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    genericRingMap (c := P.test) f.testHom (-1) = -1 := by
  rw [map_neg, map_one]

variable (p R) in
/-- The grade involution of `⋀ M`, induced by `m ↦ -m` on `M`. -/
noncomputable def gradeInvolution : exteriorAlg p R ⟶ exteriorAlg p R :=
  scaleModule (fun P ↦ (-1 : P.GenericRing)) genericRingMap_neg_one

/-- The grade involution acts on each exterior algebra by `CliffordAlgebra.involute`. -/
@[simp]
theorem gradeInvolution_app_apply (P : HodgeTatePair p R)
    (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (gradeInvolution p R).app P x = CliffordAlgebra.involute x :=
  (scaleModule_app_apply _ _ P x).trans <| AlgHom.congr_fun
    ((congrArg ExteriorAlgebra.map (LinearMap.ext fun m ↦ by simp)).trans
      ExteriorAlgebra.map_neg_id) x

/-- The grade involution fixes the degree-zero projection. -/
@[reassoc (attr := simp)]
theorem gradeInvolution_comp_exteriorProj :
    gradeInvolution p R ≫ exteriorProj p R = exteriorProj p R :=
  scaleModule_comp_exteriorProj _ genericRingMap_neg_one

/-- **Leibniz rule for the contraction cocycle.** The wedge product intertwines the tensor square
of `contractionCocycle p R` with `contractionCocycle p R`, via the map
`(Λ ⊗ Λ) ⊞ (Λ ⊗ Λ) ⟶ Λ` which is the wedge product on the first summand and the wedge product
after the grade involution of the first factor on the second summand. Objectwise this is
`c(x ∧ y) = c(x) ∧ f(y) + involute (f x) ∧ c(y)`. This is the commuting square that
`TauCeti.FunctorCocycle.totalExtClass_naturality` takes as its hypothesis `h_comm`. -/
theorem wedgePairing_app_comp_contractionCocycle_component {P Q : HodgeTatePair p R}
    (f : P ⟶ Q) :
    (wedgePairing p R).app P ≫ (contractionCocycle p R).component f =
      ((contractionCocycle p R).tensor (contractionCocycle p R)).component f ≫
        (biprod.fst ≫ wedgePairing p R + biprod.snd ≫
          ((objectwiseTensor _).map (gradeInvolution p R)).app (exteriorAlg p R) ≫
            wedgePairing p R).app Q := by
  simp only [NatTrans.app_add, NatTrans.comp_app, Preadditive.comp_add,
    FunctorCocycle.tensor_component_comp_fst_assoc, FunctorCocycle.tensor_component_comp_snd_assoc]
  refine objectwiseTensor.obj_hom_ext fun x y ↦ ?_
  rw [ConcreteCategory.comp_apply, AddCommGrpCat.hom_add_apply, ConcreteCategory.comp_apply,
    objectwiseTensor.mapHom_tmul, ConcreteCategory.comp_apply, objectwiseTensor.mapHom_tmul,
    ConcreteCategory.comp_apply, objectwiseTensor.map_app_app_tmul]
  -- The wedge products are evaluated while their arguments are still typed as elements of
  -- `exteriorAlg p R`, before the components are rewritten to maps of exterior algebras.
  rw [wedgePairing_app_tmul P x y, wedgePairing_app_tmul Q, wedgePairing_app_tmul Q,
    contractionCocycle_component_apply p R f _, contractionCocycle_component_apply p R f x,
    contractionCocycle_component_apply p R f y, exteriorAlg_map_apply p R f x,
    exteriorAlg_map_apply p R f y, gradeInvolution_app_apply]
  exact (semilinearContraction_mul f.modHom x y).trans (add_comm _ _)

variable [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

/-- The grade involution anticommutes with the contraction class. -/
theorem mk₀_gradeInvolution_comp_totalExtClass :
    TotalExt.comp (TotalExt.mk₀ (gradeInvolution p R))
        ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) =
      -TotalExt.comp ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _)
        (TotalExt.mk₀ (gradeInvolution p R)) := by
  have hneg : exteriorScalarEnd (fun P : HodgeTatePair p R ↦ (-1 : P.GenericRing))
      genericRingMap_neg_one = -𝟙 _ := NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ by
    rw [exteriorScalarEnd_app_apply _ _ P x]
    simp only [NatTrans.app_neg, NatTrans.id_app]
    -- The `AddCommGrpCat` negation of the identity is negation in `⋀ M`.
    exact neg_one_smul P.GenericRing (show ExteriorAlgebra P.GenericRing P.FreeModule from x)
  rw [gradeInvolution, scaleModule_comp_totalExtClass, hneg, TotalExt.mk₀_neg, map_neg,
    TotalExt.comp_mk₀_id]

end TauCeti.PadicTest.HodgeTatePair
