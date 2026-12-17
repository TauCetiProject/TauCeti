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
# Reflection along an adjunction

For an additive functor `F` between categories of finite-dimensional vector spaces
over division rings, a representation is a map `F.obj X ⟶ Y`. At the sink take
its kernel and transpose the inclusion along `G ⊣ F`. This yields a representation
of `G`, so the construction can be iterated with a different functor at each step.

Off the sink simple the operation is reversible. In the reverse direction
the excluded object is the new source simple. We use the dimension vectors
of these exceptions to test whether a reflection can be undone.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

open CategoryTheory Limits Comma TauCeti.DimensionSequence

universe u v

namespace FGModuleCat

variable {D : Type u} [DivisionRing D] {E : Type v} [DivisionRing E]
    {F : FGModuleCat.{u} D ⥤ FGModuleCat.{v} E} {G : FGModuleCat.{v} E ⥤ FGModuleCat.{u} D}
    (adj : G ⊣ F)

variable {a : ℕ}

/-- The kernel reflection of an epic structure map acts by the sink reflection
when the functor multiplies the source dimension by `a`. -/
theorem dimensionVector_kernelFunctor_obj_eq_sinkReflection (X : Comma F (𝟭 _)) [Epi X.hom]
    (ha : Module.finrank E (F.obj X.left) = a * Module.finrank D X.left) :
    ((kernelFunctor F).obj X).dimensionVector = sinkReflection a X.dimensionVector := by
  rw [dimensionVector_kernelFunctor_obj]
  ext <;> simp [ha]

/-- The new source is the kernel, with the old source as new sink. -/
theorem dimensionVector_sinkFunctor_obj (X : Comma F (𝟭 _)) [Epi X.hom]
    (ha : Module.finrank E (F.obj X.left) = a * Module.finrank D X.left) :
    (adj.sinkFunctor.obj X).dimensionVector = sinkReflection a X.dimensionVector := by
  rw [Adjunction.sinkFunctor_obj, dimensionVector_commaEquivalence_functor_obj,
    dimensionVector_kernelFunctor_obj_eq_sinkReflection X ha]

/-- At the new source, the inverse reflection acts by the inverse integer matrix. -/
theorem dimensionVector_sourceFunctor_obj (Y : Comma G (𝟭 _))
    [Mono (adj.commaEquivalence.inverse.obj Y).hom]
    (ha : Module.finrank E (F.obj Y.right) = a * Module.finrank D Y.right) :
    (adj.sourceFunctor.obj Y).dimensionVector =
      (Y.dimensionVector.2, a * Y.dimensionVector.2 - Y.dimensionVector.1) := by
  rw [Adjunction.sourceFunctor_obj, dimensionVector_cokernelFunctor_obj,
    dimensionVector_commaEquivalence_inverse_obj, Adjunction.commaEquivalence_inverse_obj]
  simp [ha]

end FGModuleCat
