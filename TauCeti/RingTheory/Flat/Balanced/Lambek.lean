/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CharacterModule
public import TauCeti.Algebra.Module.CharacterModule.MulOpposite
public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
public import TauCeti.RingTheory.Flat.Balanced.Basic

import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Lambek
import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj
import TauCeti.RingTheory.Flat.Balanced.SingleObj

/-!
# Lambek's criterion for flat modules over a ring

A left module `M` over a ring `A` is flat (`TauCeti.Module.BalancedFlat A M`) if and only if its
character module `M⁺ = Hom_ℤ(M, ℚ ⧸ ℤ)`, a right `A`-module by `(χ · a) m = χ (a m)`
(`CharacterModule.instModuleMulOpposite`), is injective
(`TauCeti.Module.balancedFlat_iff_injective_characterModule`).

This is deduced from Lambek's criterion for modules over a preadditive category,
`TauCeti.ModCat.flat_iff_injective_dual`, applied to the one-object category `SingleObj Aᵐᵒᵖ`.
Under the equivalences `moduleCatEquivModCat` and `moduleCatMulOppositeEquivModCatOp`, the dual of
the module corresponding to `M` with respect to the rational circle `ℚ ⧸ ℤ`, an injective
cogenerator of abelian groups, is the right module corresponding to `M⁺`
(`ModuleCat.dualSingleObjIso`).

The same comparison, applied to a single map, gives Lambek's test behind the criterion: for a map
`i` of right `A`-modules, `i ⊗_A N` is injective exactly when every right `A`-linear map into `N⁺`
extends along `i`
(`TauCeti.BalancedTensorProduct.rTensor_injective_iff_comp_surjective`). It is deduced from
`TauCeti.ModCat.mono_tensor_map_iff_surjective_comp_dual` over `SingleObj Aᵐᵒᵖ`, after lifting the
modules to a universe in which `A` is small.

## References

* J. Lambek, *A module is flat if and only if its character module is injective*, Canad. Math. Bull.
  7 (1964), 237–243, Theorem, p. 239, and Proposition 1, p. 241 (stated there for inclusions of
  submodules).
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  (4.9), p. 125.
-/

public section

open CategoryTheory Opposite CharacterModule TauCeti

universe v v₁ v₂ v₃ u

namespace TauCeti

variable {A : Type u} [Ring A]

/-- The `ℤ`-linear lift of the module corresponding to a left `A`-module `M` makes a morphism `f`
of `(SingleObj Aᵐᵒᵖ)ᵒᵖ`, that is a scalar `a : Aᵐᵒᵖ`, act on `M` as `a.unop • -`. -/
theorem moduleCatEquivModCat_liftToModuleCat_map_apply (M : ModuleCat.{v} A)
    {X Y : (SingleObj Aᵐᵒᵖ)ᵒᵖ} (f : X ⟶ Y) (m : M) :
    (((moduleCatEquivModCat A).functor.obj M).liftToModuleCat ℤ).map f m =
      MulOpposite.unop f.unop • m :=
  ConcreteCategory.congr_hom (moduleCatEquivModCat_functor_obj_obj_map A M f) m

end TauCeti

namespace ModuleCat

variable {A : Type u} [Ring A]

/-- At each object of `(SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ`, the value of the dual of the module corresponding to
a left `A`-module `M` with respect to the rational circle `ℚ ⧸ ℤ` is the character module `M⁺`. -/
noncomputable def dualSingleObjAddEquiv (M : ModuleCat.{v} A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) :
    ((ModCat.dual ℤ (ModuleCat.of ℤ (ULift.{v} (AddCircle (1 : ℚ))))).obj
        (op ((moduleCatEquivModCat A).functor.obj M))).obj.obj X ≃+ CharacterModule M :=
  (ModCat.dualValueIso ℤ _ _ X).addCommGroupIsoToAddEquiv.trans (homULiftAddCircleAddEquiv _)

/-- The character attached to an element `g` of the dual sends `m` to the value at `m` of the
linear map corresponding to `g`. -/
@[simp]
theorem dualSingleObjAddEquiv_apply (M : ModuleCat.{v} A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (g : ((ModCat.dual ℤ (ModuleCat.of ℤ (ULift.{v} (AddCircle (1 : ℚ))))).obj
      (op ((moduleCatEquivModCat A).functor.obj M))).obj.obj X) (m : M) :
    dualSingleObjAddEquiv M X g m = ((ModCat.dualValueIso ℤ _ _ X).hom g m).down :=
  homULiftAddCircleAddEquiv_apply _ ((ModCat.dualValueIso ℤ _ _ X).hom g) m

/-- The element of the dual attached to a character `χ` corresponds to the linear map whose value
at `m` is `χ m`. -/
@[simp]
theorem dualSingleObjAddEquiv_symm_apply (M : ModuleCat.{v} A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (χ : CharacterModule M) (m : M) :
    ((ModCat.dualValueIso ℤ _ _ X).hom ((dualSingleObjAddEquiv M X).symm χ) m).down = χ m :=
  (dualSingleObjAddEquiv_apply M X _ m).symm.trans
    (DFunLike.congr_fun ((dualSingleObjAddEquiv M X).apply_symm_apply χ) m)

/-- A morphism `f` of `(SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ`, that is a scalar `a : Aᵐᵒᵖ`, acts on the dual by
precomposing the corresponding characters with `a.unop • -`. -/
theorem dualSingleObjAddEquiv_map (M : ModuleCat.{v} A) {X Y : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (g : ((ModCat.dual ℤ (ModuleCat.of ℤ (ULift.{v} (AddCircle (1 : ℚ))))).obj
      (op ((moduleCatEquivModCat A).functor.obj M))).obj.obj X) (m : M) :
    dualSingleObjAddEquiv M Y (((ModCat.dual ℤ _).obj (op _)).obj.map f g) m =
      dualSingleObjAddEquiv M X g (MulOpposite.unop f.unop.unop • m) := by
  rw [dualSingleObjAddEquiv_apply, dualSingleObjAddEquiv_apply]
  -- `ModCat.dual_obj_map_apply` composes `liftToModuleCat` maps with morphisms out of
  -- `AdditiveFunctor.moduleObj`, and `m` is read in `M`; these carriers agree only up to unfolding
  -- `liftToModuleCat`, so `rw`/`simp` cannot match `ConcreteCategory.comp_apply` here and the three
  -- steps are chained by unification instead.
  exact congrArg ULift.down <|
    (ConcreteCategory.congr_hom (ModCat.dual_obj_map_apply ℤ _ _ f g) m).trans <|
      (ConcreteCategory.comp_apply _ _ _).trans <|
        congrArg _ (moduleCatEquivModCat_liftToModuleCat_map_apply M f.unop m)

/-- Over the one-object category `SingleObj Aᵐᵒᵖ`, the dual of the module corresponding to a left
`A`-module `M` with respect to the rational circle `ℚ ⧸ ℤ` is the right module corresponding to the
character module `M⁺`. -/
noncomputable def dualSingleObjIso (M : ModuleCat.{v} A) :
    (ModCat.dual ℤ (ModuleCat.of ℤ (ULift.{v} (AddCircle (1 : ℚ))))).obj
        (op ((moduleCatEquivModCat A).functor.obj M)) ≅
      (moduleCatMulOppositeEquivModCatOp A).functor.obj (ModuleCat.of Aᵐᵒᵖ (CharacterModule M)) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun X ↦ (dualSingleObjAddEquiv M X).toAddCommGrpIso)
    fun f ↦ by
      ext g
      refine CharacterModule.ext (A := M) fun m ↦ ?_
      rw [moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map]
      refine (dualSingleObjAddEquiv_map M f g m).trans ?_
      -- The right side is `(f.unop.unop • χ) m` for `χ = dualSingleObjAddEquiv M _ g`, read in the
      -- module corresponding to `M⁺`, whose values are `M⁺` only up to unfolding the equivalence;
      -- so the action lemma is applied by unification rather than rewriting.
      exact (mulOpposite_smul_apply _ _ m).symm)

/-- The component of `dualSingleObjIso M` at `X` is `dualSingleObjAddEquiv M X`. -/
@[simp]
theorem dualSingleObjIso_hom_hom_app_apply (M : ModuleCat.{v} A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (g : ((ModCat.dual ℤ (ModuleCat.of ℤ (ULift.{v} (AddCircle (1 : ℚ))))).obj
      (op ((moduleCatEquivModCat A).functor.obj M))).obj.obj X) :
    (dualSingleObjIso M).hom.hom.app X g = dualSingleObjAddEquiv M X g :=
  (rfl)

/-- The component of the inverse of `dualSingleObjIso M` at `X` is the inverse of
`dualSingleObjAddEquiv M X`. -/
@[simp]
theorem dualSingleObjIso_inv_hom_app_apply (M : ModuleCat.{v} A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (χ : CharacterModule M) :
    (dualSingleObjIso M).inv.hom.app X χ = (dualSingleObjAddEquiv M X).symm χ :=
  (rfl)

end ModuleCat

namespace TauCeti.Module

variable {A : Type u} [Ring A] (M : Type u) [AddCommGroup M] [Module A M]

/-- **Lambek's criterion.** A left module over a ring is flat if and only if its character module
`Hom_ℤ(M, ℚ ⧸ ℤ)` is an injective right module. -/
theorem balancedFlat_iff_injective_characterModule :
    BalancedFlat A M ↔ Module.Injective Aᵐᵒᵖ (CharacterModule M) := by
  rw [balancedFlat_iff_flat_singleObj, ModCat.flat_iff_injective_dual ℤ _
    ModuleCat.isCoseparator_uliftAddCircle, Module.injective_iff_injective_object,
    ← (moduleCatMulOppositeEquivModCatOp A).map_injective_iff]
  exact ⟨fun _ ↦ Injective.of_iso (ModuleCat.dualSingleObjIso (.of A M)) inferInstance,
    fun _ ↦ Injective.of_iso (ModuleCat.dualSingleObjIso (.of A M)).symm inferInstance⟩

end TauCeti.Module

namespace TauCeti.BalancedTensorProduct

variable {A : Type u} [Ring A]

/-- Lambek's test when `A` is small in the universe of the modules, where the modules over `A`
correspond to modules over `SingleObj Aᵐᵒᵖ`. -/
private theorem rTensor_injective_iff_comp_surjective_of_small [Small.{v} A]
    {M M' : Type v} [AddCommGroup M] [Module Aᵐᵒᵖ M] [AddCommGroup M'] [Module Aᵐᵒᵖ M']
    (N : Type v) [AddCommGroup N] [Module A N] (i : M →ₗ[Aᵐᵒᵖ] M') :
    Function.Injective (rTensor ℤ N i) ↔
      Function.Surjective fun g : M' →ₗ[Aᵐᵒᵖ] CharacterModule N ↦ g ∘ₗ i := by
  let Φ := (moduleCatMulOppositeEquivModCatOp A).functor
  let e := ModuleCat.dualSingleObjIso (.of A N)
  -- `i ⊗ N` corresponds to tensoring a morphism of modules over `(SingleObj Aᵐᵒᵖ)ᵒᵖ` with the
  -- module given by `N`, and there Lambek's test is
  -- `TauCeti.ModCat.mono_tensor_map_iff_surjective_comp_dual`.
  refine (ModuleCat.mono_tensor_map_app_iff_injective_rTensor (ModuleCat.ofHom i)
    (.of A N)).symm.trans ?_
  rw [ModCat.mono_tensor_map_iff_surjective_comp_dual ℤ _ ModuleCat.isCoseparator_uliftAddCircle]
  -- Transport surjectivity along the fully faithful `Φ` and the identification `e` of the dual
  -- of `N` with the right module `N⁺`.
  constructor
  · intro h g
    obtain ⟨k, hk⟩ := h (Φ.map (ModuleCat.ofHom g) ≫ e.inv)
    dsimp only at hk
    refine ⟨(Φ.preimage (k ≫ e.hom)).hom, ?_⟩
    dsimp only
    rw [← ModuleCat.hom_ofHom i, ← ModuleCat.hom_comp, ← ModuleCat.hom_ofHom g]
    refine congrArg ModuleCat.Hom.hom (Φ.map_injective ?_)
    rw [Φ.map_comp, Φ.map_preimage, ← Category.assoc, hk, Category.assoc, e.inv_hom_id,
      Category.comp_id]
  · intro h k
    obtain ⟨g, hg⟩ := h (Φ.preimage (k ≫ e.hom)).hom
    dsimp only at hg
    refine ⟨Φ.map (ModuleCat.ofHom g) ≫ e.inv, ?_⟩
    dsimp only
    rw [← Category.assoc, ← Φ.map_comp, ← ModuleCat.ofHom_comp, hg, ModuleCat.ofHom_hom,
      Φ.map_preimage, Category.assoc, e.hom_inv_id, Category.comp_id]

variable {M : Type v₁} {M' : Type v₂} [AddCommGroup M] [Module Aᵐᵒᵖ M] [AddCommGroup M']
  [Module Aᵐᵒᵖ M'] (N : Type v₃) [AddCommGroup N] [Module A N]

/-- **Lambek's test for injectivity after tensoring.** For a map `i : M → M'` of right modules over
a ring `A` and a left `A`-module `N`, the map `i ⊗ N : M ⊗_A N → M' ⊗_A N` is injective if and only
if every right `A`-linear map `M → N⁺` into the character module `N⁺ = Hom_ℤ(N, ℚ ⧸ ℤ)` extends
along `i`. The map `i` need not be injective. -/
theorem rTensor_injective_iff_comp_surjective (i : M →ₗ[Aᵐᵒᵖ] M') :
    Function.Injective (rTensor ℤ N i) ↔
      Function.Surjective fun g : M' →ₗ[Aᵐᵒᵖ] CharacterModule N ↦ g ∘ₗ i := by
  -- Lift the modules to the universe `max u v₁ v₂ v₃`, in which `A` is small, and transport both
  -- sides of the small case back along `ULift.moduleEquiv` and `BalancedTensorProduct.ulift`.
  have := small_max.{max v₁ v₂ v₃} A
  let eM : ULift.{max u v₁ v₂ v₃} M ≃ₗ[Aᵐᵒᵖ] M := ULift.moduleEquiv
  let eM' : ULift.{max u v₁ v₂ v₃} M' ≃ₗ[Aᵐᵒᵖ] M' := ULift.moduleEquiv
  let eN : ULift.{max u v₁ v₂ v₃} N ≃ₗ[A] N := ULift.moduleEquiv
  let iL := eM'.symm.toLinearMap ∘ₗ i ∘ₗ eM.toLinearMap
  let cM := (ulift.{max u v₁ v₂ v₃} (k := ℤ) (A := A) (M := M) (N := N)).trans ULift.moduleEquiv
  let cM' := (ulift.{max u v₁ v₂ v₃} (k := ℤ) (A := A) (M := M') (N := N)).trans ULift.moduleEquiv
  have hc : cM'.toLinearMap ∘ₗ rTensor ℤ (ULift.{max u v₁ v₂ v₃} N) iL =
      rTensor ℤ N i ∘ₗ cM.toLinearMap :=
    hom_ext fun m n ↦ by simp [cM, cM', iL, eM, eM']
  let d := opDual eN.toLinearMap
  let d' := opDual eN.symm.toLinearMap
  refine ((EquivLike.injective_comp cM _).symm.trans ?_).trans
    ((rTensor_injective_iff_comp_surjective_of_small (ULift.{max u v₁ v₂ v₃} N) iL).trans ?_)
  · rw [← EquivLike.comp_injective _ cM']
    exact (congrArg (fun f : _ →ₗ[ℤ] _ ↦ Function.Injective f) hc).symm.to_iff
  -- Characters of `ULift N` are characters of `N`, via `d` and its inverse `d'`.
  constructor
  · intro h g
    obtain ⟨k, hk⟩ := h (d ∘ₗ g ∘ₗ eM.toLinearMap)
    refine ⟨d' ∘ₗ k ∘ₗ eM'.symm.toLinearMap, LinearMap.ext fun m ↦ DFunLike.ext _ _ fun n ↦ ?_⟩
    simpa [d, d', iL, eM, eM', eN] using
      DFunLike.congr_fun (LinearMap.congr_fun hk (ULift.up m)) (ULift.up n)
  · intro h g
    obtain ⟨k, hk⟩ := h (d' ∘ₗ g ∘ₗ eM.symm.toLinearMap)
    refine ⟨d ∘ₗ k ∘ₗ eM'.toLinearMap, LinearMap.ext fun m ↦ DFunLike.ext _ _ fun n ↦ ?_⟩
    simpa [d, d', iL, eM, eM', eN] using
      DFunLike.congr_fun (LinearMap.congr_fun hk m.down) (ULift.down n)

end TauCeti.BalancedTensorProduct
