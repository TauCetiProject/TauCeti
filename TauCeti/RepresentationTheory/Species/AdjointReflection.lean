/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Vertex
public import TauCeti.CategoryTheory.Comma.Reflection.Adjunction
public import TauCeti.RepresentationTheory.Species.BranchReflection

/-!
# Dimension vectors under adjoint reflection

Suppose `G ⊣ F` and `F` multiplies dimension by `a`. On an epic structure map,
`commaSinkReflection` acts on the dimension vector by `sinkReflection a`, taking
`(x,y)` to `(a*x-y,x)`. On a map with monic transpose, `commaSourceReflection`
acts by the inverse matrix, taking `(z,x)` to `(x,a*x-z)`.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

open CategoryTheory Limits Comma TauCeti.DimensionSequence

universe u v

namespace CategoryTheory

variable {D : Type u} [DivisionRing D] {E : Type v} [DivisionRing E]
    {F : FGModuleCat.{u} D ⥤ FGModuleCat.{v} E} {G : FGModuleCat.{v} E ⥤ FGModuleCat.{u} D}
    (adj : G ⊣ F)

variable {a : ℕ}

/-- The kernel reflection of an epic structure map acts by the sink reflection
when the functor multiplies the source dimension by `a`. -/
theorem Comma.dimensionVector_kernelFunctor_obj_eq_sinkReflection
    (X : Comma F (𝟭 _)) [Epi X.hom]
    (ha : Module.finrank E (F.obj X.left) = a * Module.finrank D X.left) :
    ((kernelFunctor F).obj X).dimensionVector = sinkReflection a X.dimensionVector := by
  rw [X.dimensionVector_kernelFunctor_obj F]
  ext <;> simp [ha]

/-- If `F` multiplies the source dimension by `a` and the structure map is epic,
sink reflection acts on the dimension vector by `sinkReflection a`. -/
theorem Adjunction.dimensionVector_commaSinkReflection_obj (X : Comma F (𝟭 _)) [Epi X.hom]
    (ha : Module.finrank E (F.obj X.left) = a * Module.finrank D X.left) :
    (adj.commaSinkReflection.obj X).dimensionVector = sinkReflection a X.dimensionVector := by
  rw [Adjunction.commaSinkReflection_obj, adj.dimensionVector_commaEquivalence_functor_obj,
    X.dimensionVector_kernelFunctor_obj_eq_sinkReflection ha]

/-- If `F` multiplies the sink dimension by `a` and the transpose is monic,
source reflection sends the dimension vector `(z,x)` to `(x,a*x-z)`. -/
theorem Adjunction.dimensionVector_commaSourceReflection_obj (Y : Comma G (𝟭 _))
    [Mono (adj.commaEquivalence.inverse.obj Y).hom]
    (ha : Module.finrank E (F.obj Y.right) = a * Module.finrank D Y.right) :
    (adj.commaSourceReflection.obj Y).dimensionVector =
      (Y.dimensionVector.2, a * Y.dimensionVector.2 - Y.dimensionVector.1) := by
  rw [Adjunction.commaSourceReflection_obj, Comma.dimensionVector_cokernelFunctor_obj F,
    adj.dimensionVector_commaEquivalence_inverse_obj, Adjunction.commaEquivalence_inverse_obj]
  simp [ha]

end CategoryTheory
