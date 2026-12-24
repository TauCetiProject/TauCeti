/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.AlmostDescent.Valuation
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.RelativeVanishing

/-!
# Faithfully flat vanishing of relative almost cohomology

Let `S` be a ring with `p = 0` and `E` a perfect `S`-algebra. Tensoring with `E` is an endofunctor
of perfect `S`-algebras with a unit (`TauCeti.PerfectAlgCat.tensorLeft`,
`TauCeti.PerfectAlgCat.tensorLeftUnit`). If `A` is initial and `y : A ⟶ D` is a map such that `E`
receives a map from `D`, the unit kills the relative free functor of `y`. When `E` is faithfully
flat over a ring `L` and the coefficients are almost coefficients tensored over `L`, the injectivity
of `M → E ⊗ M` turns this into vanishing of the relative `Ext` groups.

* `TauCeti.PerfectAlgCat.subsingleton_ext_relative_almost_of_faithfullyFlat`: relative almost
  cohomology vanishes after a faithfully flat point.

## Provenance

Adapted from `New.Variety.faithfullyFlat_descent` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u t

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor CategoryTheory.Limits
open TensorProduct IsLocalRing

namespace TauCeti.PerfectAlgCat

variable {p : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] [PerfectRing S p]

/-- Tensoring with a fixed perfect algebra is an endofunctor on perfect algebras. -/
@[expose] noncomputable def tensorLeft (hp : (p : S) = 0) (E : PerfectAlgCat p S) :
    PerfectAlgCat p S ⥤ PerfectAlgCat p S where
  obj D := ⟨CommAlgCat.of S (E.obj ⊗[S] D.obj), (isPerfectFpAlgebra_iff.1
    (isPerfectFpAlgebra.tensorProduct (isPerfectFpAlgebra_iff.2 ⟨‹_›, hp⟩)
      (isPerfectFpAlgebra_iff.2 ⟨E.property, by rw [← map_natCast (algebraMap S E.obj), hp,
        map_zero]⟩)
      (isPerfectFpAlgebra_iff.2 ⟨D.property, by rw [← map_natCast (algebraMap S D.obj), hp,
        map_zero]⟩))).1⟩
  map f := ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S E.obj) f.hom.hom)⟩
  map_id _ := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl

/-- The unit maps a perfect algebra into its tensor product with `E`. -/
@[expose] noncomputable def tensorLeftUnit (hp : (p : S) = 0) (E : PerfectAlgCat p S) :
    𝟭 (PerfectAlgCat p S) ⟶ tensorLeft hp E where
  app D := ⟨CommAlgCat.ofHom Algebra.TensorProduct.includeRight⟩
  naturality _ _ f := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ by
    change (1 : E.obj) ⊗ₜ[S] f.hom.hom x = _
    rfl

variable {B L : Type u} [CommRing B] [Algebra B S] [IsLocalRing B] [CommRing L] [Algebra S L]
  [HasExt.{t} (PerfectAlgCat p S ⥤ AddCommGrpCat.{u})]

/-- The multiplication `L ⊗ E → E` on coefficients at one perfect algebra `U`, from the almost
coefficients of `E ⊗ U` tensored with `L` to those of `U` tensored with `E`. -/
private noncomputable def tensorLeftCoeffLinear (hp : (p : S) = 0) (N : ModuleCat.{u} B)
    (E : PerfectAlgCat p S) [Algebra L E.obj] [IsScalarTower S L E.obj] (U : PerfectAlgCat p S) :
    L ⊗[S] (perfectAlmostCoeff N).obj ((tensorLeft hp E).obj U) →ₗ[S]
      E.obj ⊗[S] (perfectAlmostCoeff N).obj U :=
  let hMul : L ⊗[S] E.obj →ₐ[S] E.obj :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S L E.obj) (AlgHom.id S E.obj)
      fun _ _ ↦ Commute.all _ _
  let _ : Algebra B E.obj := Algebra.compHom E.obj (algebraMap B S)
  let _ : IsScalarTower B S E.obj := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra B U.obj := Algebra.compHom U.obj (algebraMap B S)
  let _ : IsScalarTower B S U.obj := IsScalarTower.of_algebraMap_eq' rfl
  (hMul.toLinearMap.rTensor ((perfectAlmostCoeff N).obj U)) ∘ₗ
    (TensorProduct.assoc S L E.obj ((perfectAlmostCoeff N).obj U)).symm.toLinearMap
    ∘ₗ (AlgebraTensorModule.assoc B S S E.obj U.obj
      (N ⊗[B] IsLocalRing.maximalIdeal B)).toLinearMap.lTensor L

/-- The maps `tensorLeftCoeffLinear` are natural in the perfect algebra. -/
private noncomputable def tensorLeftCoeffMap (hp : (p : S) = 0) (N : ModuleCat.{u} B)
    (E : PerfectAlgCat p S) [Algebra L E.obj] [IsScalarTower S L E.obj] :
    tensorLeft hp E ⋙ tensorCoeff (perfectAlmostCoeff N) L ⟶
      tensorCoeff (perfectAlmostCoeff N) E.obj where
  app U := AddCommGrpCat.ofHom (tensorLeftCoeffLinear (L := L) hp N E U).toAddMonoidHom
  naturality U U' f := by
    let Φ : PerfectAlgCat p S ⥤ ModuleCat.{u} S := perfectAlmostCoeff N
    let T := tensorLeft hp E
    let _ : Algebra B E.obj := Algebra.compHom E.obj (algebraMap B S)
    let _ : IsScalarTower B S E.obj := IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra B U.obj := Algebra.compHom U.obj (algebraMap B S)
    let _ : Algebra B (T.obj U).obj := Algebra.compHom (T.obj U).obj (algebraMap B S)
    let _ : IsScalarTower B S (T.obj U).obj := IsScalarTower.of_algebraMap_eq' rfl
    apply AddCommGrpCat.hom_ext
    let l := tensorLeftCoeffLinear (L := L) hp N E U' ∘ₗ (Φ.map (T.map f)).hom.lTensor L
    let r := (Φ.map f).hom.lTensor E.obj ∘ₗ tensorLeftCoeffLinear (L := L) hp N E U
    change l.toAddMonoidHom = r.toAddMonoidHom
    apply congrArg LinearMap.toAddMonoidHom
    apply TensorProduct.ext'
    intro s a
    let i := TensorProduct.mk S L (Φ.obj (T.obj U)) s
    have h : l ∘ₗ i = r ∘ₗ i := by
      apply AlgebraTensorModule.ext (R := B)
      intro w z
      let j := (AlgebraTensorModule.mk B S (T.obj U).obj (N ⊗[B] maximalIdeal B)).flip z
      have h' : (l ∘ₗ i) ∘ₗ j = (r ∘ₗ i) ∘ₗ j := by
        apply TensorProduct.ext'
        intro e u
        rfl
      exact LinearMap.congr_fun h' w
    exact LinearMap.congr_fun h a

omit [HasExt.{t} (PerfectAlgCat p S ⥤ AddCommGrpCat.{u})] in
/-- Pushing almost coefficients along `L → E` factors through the unit of `tensorLeft hp E`,
followed by `tensorLeftCoeffMap`. -/
private theorem tensorCoeffMap_eq_whiskerRight_comp (hp : (p : S) = 0) (N : ModuleCat.{u} B)
    (E : PerfectAlgCat p S) [Algebra L E.obj] [IsScalarTower S L E.obj] :
    tensorCoeffMap (perfectAlmostCoeff N) (IsScalarTower.toAlgHom S L E.obj).toLinearMap =
      Functor.whiskerRight (tensorLeftUnit hp E) (tensorCoeff (perfectAlmostCoeff N) L) ≫
        tensorLeftCoeffMap hp N E := by
  let Φ : PerfectAlgCat p S ⥤ ModuleCat.{u} S := perfectAlmostCoeff N
  let q := IsScalarTower.toAlgHom S L E.obj
  apply NatTrans.ext
  funext U
  let _ : Algebra B E.obj := Algebra.compHom E.obj (algebraMap B S)
  let _ : IsScalarTower B S E.obj := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra B U.obj := Algebra.compHom U.obj (algebraMap B S)
  let _ : IsScalarTower B S U.obj := IsScalarTower.of_algebraMap_eq' rfl
  apply AddCommGrpCat.hom_ext
  have hl : ((tensorCoeffMap Φ q.toLinearMap).app U).hom =
      (q.toLinearMap.rTensor (Φ.obj U)).toAddMonoidHom := by
    apply AddMonoidHom.ext
    exact congrFun (coe_tensorCoeffMap_app Φ q.toLinearMap U)
  rw [hl]
  let l := q.toLinearMap.rTensor (Φ.obj U)
  let r := tensorLeftCoeffLinear (L := L) hp N E U ∘ₗ
    (Φ.map ((tensorLeftUnit hp E).app U)).hom.lTensor L
  change l.toAddMonoidHom = r.toAddMonoidHom
  apply congrArg LinearMap.toAddMonoidHom
  apply TensorProduct.ext'
  intro s a
  let i := TensorProduct.mk S L (Φ.obj U) s
  have h : l ∘ₗ i = r ∘ₗ i := by
    apply AlgebraTensorModule.ext (R := B)
    intro u z
    -- the unit sends `u` to `1 ⊗ u`, and the multiplication sends `q s ⊗ 1` to `q s * 1`
    change q s ⊗ₜ[S] (u ⊗ₜ[B] z) = (q s * 1) ⊗ₜ[S] (u ⊗ₜ[B] z)
    rw [mul_one]
  exact LinearMap.congr_fun h a

/-- If `A` is initial, its map to `D` becomes split on points in any tensor product with `E`
receiving a map from `D`. For `E` faithfully flat over `L`, this kills relative cohomology with
almost coefficients already over `L`. -/
theorem subsingleton_ext_relative_almost_of_faithfullyFlat (hp : (p : S) = 0)
    (N : ModuleCat.{u} B) {A D E : PerfectAlgCat p S} (hA : IsInitial A) (y : A ⟶ D)
    (k : D ⟶ E) [Algebra L E.obj] [IsScalarTower S L E.obj] [Module.FaithfullyFlat L E.obj]
    (hK : HasFlatBaseChange.{t} (relativeFreeOfHom y)) (n : ℕ) :
    Subsingleton (Ext.{t} (relativeFreeOfHom y) (tensorCoeff (perfectAlmostCoeff N) L) n) := by
  have hzero : Functor.whiskerRight (tensorLeftUnit hp E) (relativeFreeOfHom y) = 0 :=
    whiskerRight_relativeFreeOfHom_eq_zero y (tensorLeftUnit hp E) hA fun U ↦
      ⟨k ≫ ⟨CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (B := U.obj))⟩⟩
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  apply hK.tensorPush_algebraMap_injective (perfectAlmostCoeff N) L E.obj n
  rw [tensorPush_apply, tensorCoeffMap_eq_whiskerRight_comp hp N E, map_zero]
  exact postcomp_mk₀_eq_zero_of_whiskerRight_eq_zero _ _ hzero z

end TauCeti.PerfectAlgCat
