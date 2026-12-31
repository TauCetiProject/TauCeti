/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect.TensorModule
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Push.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.Perfect.TensorProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.Relative.Vanishing
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

/-!
# Faithfully flat vanishing of relative cohomology with tensor coefficients

Let `S` be a perfect ring with `p = 0` and `E` a perfect `S`-algebra. If `A` is initial and
`y : A ⟶ D` is a map such that `E` receives a map from `D`, then the unit of
`TauCeti.CommAlgCat.PerfectFpAlgCat.tensorLeft` kills the relative free functor of `y`. When `E` is
faithfully flat over a ring `L` and the coefficients are `D ↦ L ⊗_S (D ⊗_B M)`, for a module `M`
over a ring `B` under `S`, and the relative free functor of `y` has flat base change, the
injectivity of `X → E ⊗ X` turns this into vanishing of the relative `Ext` groups.

* `PerfectFpAlgCat.subsingleton_ext_relativeFreeOfHom_perfectTensorCoeff_of_faithfullyFlat`:
  relative cohomology with tensor coefficients vanishes after a faithfully flat point.

## Provenance

Adapted from `New.Variety.faithfullyFlat_descent` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u t

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor CategoryTheory.Limits
open TensorProduct

namespace TauCeti.CommAlgCat.PerfectFpAlgCat

variable {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] [PerfectRing S p]
  {B L : Type u} [CommRing B] [Algebra B S] [CommRing L] [Algebra S L]

attribute [local instance] CommAlgCat.baseAlgebra CommAlgCat.baseScalarTower

/-- The multiplication `L ⊗ E → E` on coefficients at one perfect algebra `U`, from the tensor
coefficients of `E ⊗ U` tensored with `L` to those of `U` tensored with `E`. -/
private noncomputable def tensorLeftCoeffLinear (hp : (p : S) = 0) (M : ModuleCat.{u} B)
    (E : PerfectFpAlgCat.{u} p S) [Algebra L E.obj] [IsScalarTower S L E.obj]
    (U : PerfectFpAlgCat.{u} p S) :
    L ⊗[S] (perfectTensorCoeff M).obj ((tensorLeft hp E).obj U) →ₗ[S]
      E.obj ⊗[S] (perfectTensorCoeff M).obj U :=
  let hMul : L ⊗[S] E.obj →ₐ[S] E.obj :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S L E.obj) (AlgHom.id S E.obj)
      fun _ _ ↦ Commute.all _ _
  (hMul.toLinearMap.rTensor ((perfectTensorCoeff M).obj U)) ∘ₗ
    (TensorProduct.assoc S L E.obj ((perfectTensorCoeff M).obj U)).symm.toLinearMap
    ∘ₗ (AlgebraTensorModule.assoc B S S E.obj U.obj M).toLinearMap.lTensor L

/-- `tensorLeftCoeffLinear` maps `l ⊗ ((e ⊗ u) ⊗ z)` to `(l e) ⊗ (u ⊗ z)`. -/
private theorem tensorLeftCoeffLinear_tmul (hp : (p : S) = 0) (M : ModuleCat.{u} B)
    (E : PerfectFpAlgCat.{u} p S) [Algebra L E.obj] [IsScalarTower S L E.obj]
    (U : PerfectFpAlgCat.{u} p S)
    (l : L) (e : E.obj) (u : U.obj) (z : M) :
    tensorLeftCoeffLinear hp M E U (l ⊗ₜ[S] ((e ⊗ₜ[S] u) ⊗ₜ[B] z)) =
      (algebraMap L E.obj l * e) ⊗ₜ[S] (u ⊗ₜ[B] z) :=
  rfl

/-- The maps `tensorLeftCoeffLinear` are natural in the perfect algebra. -/
private noncomputable def tensorLeftCoeffMap (hp : (p : S) = 0) (M : ModuleCat.{u} B)
    (E : PerfectFpAlgCat.{u} p S) [Algebra L E.obj] [IsScalarTower S L E.obj] :
    tensorLeft hp E ⋙ tensorCoeff (perfectTensorCoeff M) L ⟶
      tensorCoeff (perfectTensorCoeff M) E.obj where
  app U := AddCommGrpCat.ofHom (tensorLeftCoeffLinear (L := L) hp M E U).toAddMonoidHom
  naturality U U' f := by
    let Φ : PerfectFpAlgCat.{u} p S ⥤ ModuleCat.{u} S := perfectTensorCoeff M
    let T := tensorLeft hp E
    apply AddCommGrpCat.hom_ext
    let l := tensorLeftCoeffLinear (L := L) hp M E U' ∘ₗ (Φ.map (T.map f)).hom.lTensor L
    let r := (Φ.map f).hom.lTensor E.obj ∘ₗ tensorLeftCoeffLinear (L := L) hp M E U
    -- both sides are the additive maps underlying the `S`-linear maps `l` and `r`
    change l.toAddMonoidHom = r.toAddMonoidHom
    refine congrArg LinearMap.toAddMonoidHom (TensorProduct.ext' fun s a ↦ ?_)
    -- check on `s ⊗ ((e ⊗ u) ⊗ z)`
    have h : l ∘ₗ TensorProduct.mk S L (Φ.obj (T.obj U)) s =
        r ∘ₗ TensorProduct.mk S L (Φ.obj (T.obj U)) s :=
      AlgebraTensorModule.ext (R := B) fun w z ↦ by
        let j := (AlgebraTensorModule.mk B S (T.obj U).obj M).flip z
        have h' : (l ∘ₗ TensorProduct.mk S L (Φ.obj (T.obj U)) s) ∘ₗ j =
            (r ∘ₗ TensorProduct.mk S L (Φ.obj (T.obj U)) s) ∘ₗ j := by
          refine TensorProduct.ext' fun e u ↦ ?_
          -- evaluate the functor maps on pure tensors: `T.map f` is `e ⊗ u ↦ e ⊗ f u`
          change tensorLeftCoeffLinear hp M E U' (s ⊗ₜ[S] ((e ⊗ₜ[S] f.hom.hom u) ⊗ₜ[B] z)) =
            (Φ.map f).hom.lTensor E.obj
              (tensorLeftCoeffLinear hp M E U (s ⊗ₜ[S] ((e ⊗ₜ[S] u) ⊗ₜ[B] z)))
          rw [tensorLeftCoeffLinear_tmul, tensorLeftCoeffLinear_tmul]
          exact ((LinearMap.lTensor_tmul _ _ _ _).trans
            (congrArg _ (CommAlgCat.tensorModule_map_tmul B M f.hom u z))).symm
        exact LinearMap.congr_fun h' w
    exact LinearMap.congr_fun h a

/-- Pushing tensor coefficients along `L → E` factors through the unit of `tensorLeft hp E`,
followed by `tensorLeftCoeffMap`. -/
private theorem tensorCoeffMap_eq_whiskerRight_comp (hp : (p : S) = 0) (M : ModuleCat.{u} B)
    (E : PerfectFpAlgCat.{u} p S) [Algebra L E.obj] [IsScalarTower S L E.obj] :
    tensorCoeffMap (perfectTensorCoeff M) (IsScalarTower.toAlgHom S L E.obj).toLinearMap =
      Functor.whiskerRight (tensorLeftUnit hp E) (tensorCoeff (perfectTensorCoeff M) L) ≫
        tensorLeftCoeffMap hp M E := by
  let Φ : PerfectFpAlgCat.{u} p S ⥤ ModuleCat.{u} S := perfectTensorCoeff M
  let q := IsScalarTower.toAlgHom S L E.obj
  refine NatTrans.ext (funext fun U ↦ AddCommGrpCat.hom_ext ?_)
  have hl : ((tensorCoeffMap Φ q.toLinearMap).app U).hom =
      (q.toLinearMap.rTensor (Φ.obj U)).toAddMonoidHom :=
    AddMonoidHom.ext (congrFun (coe_tensorCoeffMap_app Φ q.toLinearMap U))
  rw [hl]
  let r := tensorLeftCoeffLinear (L := L) hp M E U ∘ₗ
    (Φ.map ((tensorLeftUnit hp E).app U)).hom.lTensor L
  -- the right side is the additive map underlying the `S`-linear map `r`
  change (q.toLinearMap.rTensor (Φ.obj U)).toAddMonoidHom = r.toAddMonoidHom
  refine congrArg LinearMap.toAddMonoidHom (TensorProduct.ext' fun s a ↦ ?_)
  -- check on `s ⊗ (u ⊗ z)`: the unit sends `u` to `1 ⊗ u`, and `q s * 1 = q s`
  have h : q.toLinearMap.rTensor (Φ.obj U) ∘ₗ TensorProduct.mk S L (Φ.obj U) s =
      r ∘ₗ TensorProduct.mk S L (Φ.obj U) s :=
    AlgebraTensorModule.ext (R := B) fun u z ↦ by
      -- unfold the composites, `TensorProduct.mk`, `rTensor` and `lTensor` on pure tensors:
      -- `u ⊗ z` is typed through the inclusion of perfect algebras, so `LinearMap.comp_apply`
      -- does not match
      change q s ⊗ₜ[S] (u ⊗ₜ[B] z) = tensorLeftCoeffLinear hp M E U
        (s ⊗ₜ[S] (Φ.map ((tensorLeftUnit hp E).app U)).hom (u ⊗ₜ[B] z))
      -- evaluate the unit on `u`: it is `1 ⊗ u`
      simp only [Φ, Functor.comp_map, ObjectProperty.ι_map]
      rw [CommAlgCat.tensorModule_map_tmul B M ((tensorLeftUnit hp E).app U).hom u z,
        tensorLeftUnit_app_apply, tensorLeftCoeffLinear_tmul, mul_one]
      -- `q` is `IsScalarTower.toAlgHom`, so `q s` is `algebraMap L E s` by definition
      rfl
  exact LinearMap.congr_fun h a

/-- Let `A` be initial, `y : A ⟶ D` a map whose relative free functor `relativeFreeOfHom y` has flat
base change, and `E` a perfect algebra receiving a map from `D` and faithfully flat over `L`. Then
the relative `Ext` groups of `y` with coefficients `U ↦ L ⊗_S (U ⊗_B M)` vanish in every degree. -/
theorem subsingleton_ext_relativeFreeOfHom_perfectTensorCoeff_of_faithfullyFlat
    [HasExt.{t} (PerfectFpAlgCat.{u} p S ⥤ AddCommGrpCat.{u})] (hp : (p : S) = 0)
    (M : ModuleCat.{u} B) {A D E : PerfectFpAlgCat.{u} p S} (hA : IsInitial A) (y : A ⟶ D)
    (k : D ⟶ E) [Algebra L E.obj] [IsScalarTower S L E.obj] [Module.FaithfullyFlat L E.obj]
    (hK : HasFlatBaseChange.{t} (relativeFreeOfHom y)) (n : ℕ) :
    Subsingleton (Ext.{t} (relativeFreeOfHom y) (tensorCoeff (perfectTensorCoeff M) L) n) := by
  have hzero : Functor.whiskerRight (tensorLeftUnit hp E) (relativeFreeOfHom y) = 0 :=
    whiskerRight_relativeFreeOfHom_eq_zero y (tensorLeftUnit hp E) hA fun U ↦
      ⟨k ≫ ⟨CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (B := U.obj))⟩⟩
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  apply hK.tensorPush_algebraMap_injective (perfectTensorCoeff M) L E.obj n
  rw [tensorPush_apply, tensorCoeffMap_eq_whiskerRight_comp hp M E, map_zero]
  exact Functor.postcomp_mk₀_eq_zero_of_whiskerRight_eq_zero _ _ hzero z

end TauCeti.CommAlgCat.PerfectFpAlgCat
