/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor
public import TauCeti.RingTheory.Flat.Balanced.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Adjunction
import TauCeti.LinearAlgebra.TensorProduct.Balanced.ChangeBase
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.OuterFactors
import TauCeti.RingTheory.Flat.Balanced.Tor

/-!
# Exactness of the balanced tensor product functor

Let `A` be an algebra over a commutative ring `R`. The balanced tensor product
`TauCeti.BalancedTensorProduct.functor R A` is exact in one variable when the module in the other
variable is flat.

## Main results

* `TauCeti.BalancedTensorProduct.preservesHomology_functor_flip_obj`: `- ⊗_A F` is exact for a flat
  left module `F`.
* `TauCeti.BalancedTensorProduct.preservesHomology_functor_obj`: `P ⊗_A -` is exact for a flat
  right module `P`.
* `TauCeti.BalancedTensorProduct.lTensor_injective_of_flat`,
  `TauCeti.BalancedTensorProduct.lTensor_exact_of_flat`: `F ⊗_A -` preserves injections and exact
  sequences for a flat right module `F`.
* `TauCeti.BalancedTensorProduct.lTensor_exact_of_flat_of_rTensor_exact`: for a flat right module
  `P` and a module `V` over the ground ring `R`, `(P ⊗[R] V) ⊗_A -` preserves the exactness of every
  sequence that is exact after applying `- ⊗[R] V`.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §4A.
-/

public section

noncomputable section

open CategoryTheory MulOpposite
open scoped TensorProduct

universe v u t

namespace TauCeti

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A]

namespace BalancedTensorProduct

/-- **Tensoring with a flat left module is exact**: for a flat left `A`-module `F`, the functor
`- ⊗_A F` preserves homology. -/
instance preservesHomology_functor_flip_obj (F : ModuleCat.{v} A) [Module.BalancedFlat A F] :
    ((functor R A).flip.obj F).PreservesHomology := by
  have : ((functor R A).flip.obj F).PreservesMonomorphisms := ⟨fun {M M'} f hf ↦ by
    have hinj : Function.Injective (rTensor ℤ F f.hom) :=
      Module.BalancedFlat.injective_rTensor ((ModuleCat.mono_iff_injective f).mp hf)
    -- The underlying additive map of `f ⊗_A F` is the one formed over `ℤ`.
    have h := tensorObjForgetIntIso_hom_naturality R f (𝟙 F)
    refine (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mono_of_mono_map ?_
    have hmap : map (f.hom.restrictScalars ℤ) ((𝟙 F : F ⟶ F).hom.restrictScalars ℤ)
        (fun a m ↦ f.hom.map_smul (MulOpposite.op a) m)
        (fun a n ↦ (𝟙 F : F ⟶ F).hom.map_smul a n) = rTensor ℤ F f.hom :=
      hom_ext fun m n ↦ (map_tmul _ _ _ _ m n).trans (rTensor_tmul _ m n).symm
    have : Mono (AddCommGrpCat.ofHom (rTensor ℤ F f.hom).toAddMonoidHom) :=
      (AddCommGrpCat.mono_iff_injective _).mpr hinj
    have : Mono ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (tensorHom R f (𝟙 F)) ≫
        (tensorObjForgetIntIso R M' F).hom) := by
      rw [h, hmap]
      exact mono_comp _ _
    exact mono_of_mono ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (tensorHom R f (𝟙 F)))
      (tensorObjForgetIntIso R M' F).hom⟩
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

section Flat

variable {R} {M N N' N'' : Type*}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommGroup N'] [Module R N'] [Module A N'] [IsScalarTower R A N']
  [AddCommGroup N''] [Module R N''] [Module A N''] [IsScalarTower R A N'']

/-- Tensoring with a flat right module preserves injectivity of maps of left modules. The version
for a flat left module is `TauCeti.Module.BalancedFlat.injective_rTensor`. -/
theorem lTensor_injective_of_flat [Module.BalancedFlat Aᵐᵒᵖ M] {i : N →ₗ[A] N'}
    (hi : Function.Injective i) : Function.Injective (lTensor R M i) := by
  -- Reversing the factors turns `M ⊗_A i` into `i ⊗_{Aᵐᵒᵖ} M`, for `N` and `N'` regarded as right
  -- modules over `Aᵐᵒᵖ`. By definition `op (op a)` acts on them as `a`.
  let := opOpModule A N
  let := opOpModule A N'
  let i' : N →ₗ[Aᵐᵒᵖᵐᵒᵖ] N' := { i with map_smul' := fun a x ↦ i.map_smul a.unop.unop x }
  have hN (a : A) (n : N) : op (op a) • n = a • n := rfl
  have hN' (a : A) (n : N') : op (op a) • n = a • n := rfl
  have h (z) : reverseEquiv ℤ A hN' (lTensor ℤ M i z) =
      rTensor ℤ M i' (reverseEquiv ℤ A hN z) := by
    rw [lTensor_eq_map, rTensor_eq_map]
    exact reverseEquiv_map ℤ A hN hN' .id (i.restrictScalars ℤ) (fun _ _ ↦ rfl) i.map_smul z
  have hℤ : Function.Injective (lTensor ℤ M i) := by
    refine .of_comp (f := reverseEquiv ℤ A hN') ?_
    simpa only [Function.comp_def, h] using
      (Module.BalancedFlat.injective_rTensor (i := i') hi).comp (reverseEquiv ℤ A hN).injective
  -- The balanced tensor product over `ℤ` is the one over `R`, regarded over `ℤ`.
  have hR : ⇑(lTensor R M i) ∘ ⇑(changeBaseLinearEquiv ℤ R (A := A) (M := M) (N := N)) =
      ⇑(changeBaseLinearEquiv ℤ R (A := A) (M := M) (N := N')) ∘ ⇑(lTensor ℤ M i) := by
    rw [lTensor_eq_map, lTensor_eq_map]
    exact congrArg DFunLike.coe (changeBaseLinearEquiv_map ℤ R (A := A) (.id : M →ₗ[R] M)
      (i.restrictScalars R) (fun _ _ ↦ rfl) i.map_smul).symm
  refine .of_comp_right ?_ (changeBaseLinearEquiv ℤ R (A := A) (M := M) (N := N)).surjective
  rw [hR]
  exact (LinearEquiv.injective _).comp hℤ

/-- **Tensoring with a flat right module is exact**: if `M` is a flat right `A`-module and
`N → N' → N''` is exact at `N'`, then `M ⊗_A N → M ⊗_A N' → M ⊗_A N''` is exact at `M ⊗_A N'`. -/
theorem lTensor_exact_of_flat [Module.BalancedFlat Aᵐᵒᵖ M] {g : N →ₗ[A] N'} {g' : N' →ₗ[A] N''}
    (h : Function.Exact g g') : Function.Exact (lTensor R M g) (lTensor R M g') := by
  have hr : Function.Exact g g'.rangeRestrict := fun x ↦ Subtype.ext_iff.trans (h x)
  have := (lTensor_exact (k := R) (M := M) hr g'.surjective_rangeRestrict).comp_injective _
    (lTensor_injective_of_flat (R := R) (M := M) (LinearMap.range g').injective_subtype)
    (map_zero _)
  rwa [← LinearMap.coe_comp, ← lTensor_comp, LinearMap.subtype_comp_codRestrict] at this

variable {P V : Type*} [AddCommGroup P] [Module R P] [Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P]
  [AddCommGroup V] [Module R V]

/-- Let `P` be a flat right `A`-module and `V` a module over the ground ring `R`, and let `M` be the
right `A`-module `P ⊗[R] V`, given with an equivalence `e`. Then `M ⊗_A -` turns a sequence of left
`A`-modules that is exact after applying `- ⊗[R] V` into an exact sequence, although `M` need not be
flat. -/
theorem lTensor_exact_of_flat_of_rTensor_exact [Module.BalancedFlat Aᵐᵒᵖ P]
    (e : P ⊗[R] V ≃ₗ[Aᵐᵒᵖ] M) {f : N →ₗ[A] N'} {g : N' →ₗ[A] N''}
    (h : Function.Exact ((f.restrictScalars R).rTensor V) ((g.restrictScalars R).rTensor V)) :
    Function.Exact (lTensor R M f) (lTensor R M g) := by
  -- The two forms of `f ⊗ V` are the same function
  -- (`TensorProduct.AlgebraTensorModule.coe_rTensor`).
  have h' : Function.Exact (TensorProduct.AlgebraTensorModule.rTensor R V f)
    (TensorProduct.AlgebraTensorModule.rTensor R V g) := h
  have h₁ := (Function.Exact.iff_of_ladder_linearEquiv (lTensor_comp_tensorRightComm (M := P) f)
    (lTensor_comp_tensorRightComm g)).2 (lTensor_exact_of_flat h')
  -- It remains to replace `P ⊗[R] V` by `M`.
  have he (a : A) (x : P ⊗[R] V) :
      e.restrictScalars R (op a • x) = op a • e.restrictScalars R x := e.map_smul (op a) x
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := congr (e.restrictScalars R) (.refl R N) he fun _ _ ↦ by
      rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply])
    (e₂ := congr (e.restrictScalars R) (.refl R N') he fun _ _ ↦ by
      rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply])
    (e₃ := congr (e.restrictScalars R) (.refl R N'') he fun _ _ ↦ by
      rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply])
    (hom_ext fun _ _ ↦ by simp) (hom_ext fun _ _ ↦ by simp)).2 h₁

end Flat

/-- **Tensoring with a flat right module is exact**: for a flat right `A`-module `P`, in particular
for a projective one, the functor `P ⊗_A -` preserves homology. -/
instance preservesHomology_functor_obj (P : ModuleCat.{v} Aᵐᵒᵖ) [Module.BalancedFlat Aᵐᵒᵖ P] :
    ((functor R A).obj P).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS ↦ by
    let := moduleRight R P
    let (N : ModuleCat.{v} A) := moduleLeft R N
    have := isScalarTower_moduleRight R P
    have (N : ModuleCat.{v} A) := isScalarTower_moduleLeft R N
    have hmap {N N' : ModuleCat.{v} A} (g : N ⟶ N') :
        ((functor R A).obj P).map g = ModuleCat.ofHom (lTensor R P g.hom) :=
      tensorObj_hom_ext R fun m n ↦
        (tensorHom_tmul R (𝟙 P) g m n).trans (lTensor_tmul g.hom m n).symm
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    rw [ShortComplex.map_f, ShortComplex.map_g, hmap, hmap]
    exact lTensor_exact_of_flat hS

end BalancedTensorProduct

end TauCeti
