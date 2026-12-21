/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Reflection
import TauCeti.LinearAlgebra.TensorProduct.Balanced.LinearIndependent

/-!
# Indecomposables from independent tuples

For a left-finite `(E,D)`-bimodule `M`, let `v` be a nonempty right-linearly
independent tuple of length `n`. The map from `E` to `M ⊗[D] Dⁿ` sending one
to the tensor of `v` defines an indecomposable object of the reflected category.
Indeed, its endomorphisms are determined by their component on `E`.
Cokernel reflection gives an indecomposable representation with source `Dⁿ`
and sink the quotient by the line spanned by the tensor.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1, p. 233 (necessity).
-/

public section

open CategoryTheory Limits Comma
open TauCeti.BalancedTensorProduct

universe u

namespace TauCeti.Species.Arrow

/-- Every nonempty right-linearly independent tuple yields an indecomposable
representation with one relation and source dimension equal to the tuple length. -/
theorem exists_indecomposable_of_linearIndependent {M : Arrow.{u}} (h : M.FiniteLeft)
    {n : ℕ} (hn : 0 < n) {v : Fin n → M.carrier} (hv : LinearIndependent M.rightᵐᵒᵖ v) :
    ∃ X : Comma (M.tensorFunctor h) (𝟭 _), Indecomposable X ∧
      X.dimensionVector = ((n : ℤ), (Module.finrank M.left M.carrier : ℤ) * n - 1) := by
  let F := M.tensorFunctor h
  let V := FGModuleCat.of M.right (Fin n → M.right)
  let t : F.obj V := (piRight ℤ M.right M.carrier (Fin n)).symm v
  let i : FGModuleCat.of M.left M.left ⟶ F.obj V :=
    ConcreteCategory.ofHom (LinearMap.toSpanSingleton M.left (F.obj V) t)
  let Y : Comma (𝟭 _) F := ⟨FGModuleCat.of M.left M.left, V, i⟩
  have hY : Indecomposable Y := by
    refine indecomposable_of_comp_map_injective (F := F) (X := V) i ?_
    intro f g he
    have hi : i.hom.hom (1 : M.left) = t :=
      LinearMap.toSpanSingleton_apply_one M.left (F.obj V) t
    have he' : (F.map f).hom.hom t = (F.map g).hom.hom t := by
      simpa only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, hi] using
        congrArg (fun a ↦ a.hom.hom (1 : M.left)) he
    simp only [F, M.tensorFunctor_map_hom_apply] at he'
    exact FGModuleCat.hom_ext (injective_lTensor_piRight_symm_of_linearIndependent
      (Q := Fin n) ℤ hv (a₁ := f.hom.hom) (a₂ := g.hom.hom) he')
  have hd : Y.dimensionVector = (1, (n : ℤ)) := by
    simp [Prod.ext_iff, Y, V]
  have he : ¬ Nonempty (Y ≅ atSource F (FGModuleCat.of M.left M.left)) := by
    rintro ⟨e⟩
    have eq := hd.symm.trans ((dimensionVector_eq_of_iso e).trans dimensionVector_atSource)
    exact hn.ne' (by simpa using congrArg Prod.snd eq)
  have : Mono Y.hom := (FGModuleCat.mono_iff_not_iso_atSource F hY).mpr he
  refine ⟨(cokernelFunctor F).obj Y,
    (FGModuleCat.indecomposable_cokernelFunctor_obj_iff F hY).mpr he, ?_⟩
  rw [M.dimensionVector_cokernelFunctor_obj h Y, hd]

end TauCeti.Species.Arrow
