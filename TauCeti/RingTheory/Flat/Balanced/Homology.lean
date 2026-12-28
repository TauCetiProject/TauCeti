/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor
public import TauCeti.RingTheory.Flat.Balanced.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Adjunction
import TauCeti.RingTheory.Flat.Balanced.Projective
import TauCeti.RingTheory.Flat.Balanced.Tor

/-!
# Exactness of the balanced tensor product functor

Let `A` be an algebra over a commutative ring `R`. The balanced tensor product
`TauCeti.BalancedTensorProduct.functor R A` is exact in one variable when the module in the other
variable is flat or projective.

## Main results

* `TauCeti.BalancedTensorProduct.preservesHomology_functor_flip_obj`: `- ⊗_A F` is exact for a flat
  left module `F`.
* `TauCeti.BalancedTensorProduct.preservesHomology_functor_obj`: `F ⊗_A -` is exact for a flat
  right module `F`.
* `TauCeti.BalancedTensorProduct.preservesHomology_functor_obj_of_projective`: `P ⊗_A -` is exact
  for a projective right module `P`.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §4A.
-/

public section

noncomputable section

open CategoryTheory

universe v u t

namespace TauCeti

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A]

namespace BalancedTensorProduct

/-- **Tensoring with a flat left module is exact**: for a flat left `A`-module `F`, the functor
`- ⊗_A F` preserves homology. -/
instance preservesHomology_functor_flip_obj (F : ModuleCat.{v} A) [Module.BalancedFlat A F] :
    ((functor R A).flip.obj F).PreservesHomology := by
  have : ((functor R A).flip.obj F).PreservesMonomorphisms := ⟨fun f hf ↦
    (mono_tensorHom_iff R f (𝟙 F)).2 <| rTensor_eq_map (k := ℤ) (N := F) f.hom ▸
      Module.BalancedFlat.injective_rTensor ((ModuleCat.mono_iff_injective f).1 hf)⟩
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- **Tensoring with a flat right module is exact**: for a flat right `A`-module `F`, the functor
`F ⊗_A -` preserves homology. -/
instance preservesHomology_functor_obj [Small.{v} A] (F : ModuleCat.{v} Aᵐᵒᵖ)
    [Module.BalancedFlat Aᵐᵒᵖ F] : ((functor R A).obj F).PreservesHomology := by
  have : ((functor R A).obj F).PreservesMonomorphisms := ⟨fun g hg ↦
    (mono_tensorHom_iff R (𝟙 F) g).2 <| lTensor_eq_map (k := ℤ) (M := F) g.hom ▸
      Module.BalancedFlat.injective_lTensor ((ModuleCat.mono_iff_injective g).1 hg)⟩
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- **Tensoring with a projective right module is exact**: for a projective right `A`-module `P`,
the functor `P ⊗_A -` preserves homology. -/
instance preservesHomology_functor_obj_of_projective [Small.{v} A] (P : ModuleCat.{v} Aᵐᵒᵖ)
    [Projective P] : ((functor R A).obj P).PreservesHomology :=
  have : Module.Projective Aᵐᵒᵖ P := (IsProjective.iff_projective P).mpr ‹_›
  inferInstance

end BalancedTensorProduct

end TauCeti
