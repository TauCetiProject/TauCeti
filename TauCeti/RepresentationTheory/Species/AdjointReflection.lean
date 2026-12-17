/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Vertex
public import TauCeti.CategoryTheory.Comma.Reflection.Adjunction
public import TauCeti.RepresentationTheory.Species.BranchReflection
import TauCeti.CategoryTheory.Preadditive.Indecomposable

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

section

variable [F.Additive] [G.Additive]

/-- An indecomposable whose dimension vector differs from the sink simple has epic
structure map. -/
theorem epi_of_dimensionVector_ne {X : Comma F (𝟭 _)} (hX : Indecomposable X)
    (hne : X.dimensionVector ≠ (0, 1)) : Epi X.hom := by
  apply (epi_iff_not_iso_atSink F hX).mpr
  rintro ⟨e⟩
  exact hne ((dimensionVector_eq_of_iso e).trans (dimensionVector_atSink F))

/-- The transpose is monic off the source simple among indecomposables. -/
theorem mono_transpose_of_dimensionVector_ne {Y : Comma G (𝟭 _)} (hY : Indecomposable Y)
    (hne : Y.dimensionVector ≠ (1, 0)) : Mono (adj.commaEquivalence.inverse.obj Y).hom := by
  apply (mono_iff_not_iso_atSource F (adj.commaEquivalence.symm.indecomposable_functor_obj hY)).mpr
  rintro ⟨e⟩
  apply hne
  -- Transposition leaves both vertex spaces unchanged, but changes the ambient comma category.
  exact (show Y.dimensionVector = (adj.commaEquivalence.inverse.obj Y).dimensionVector from
    Prod.ext (by simp) (by simp)).trans ((dimensionVector_eq_of_iso e).trans
      (dimensionVector_atSource F))

end

variable {a : ℕ}

/-- The new source is the kernel, with the old source as new sink. -/
theorem dimensionVector_sinkFunctor_obj (X : Comma F (𝟭 _)) [Epi X.hom]
    (ha : Module.finrank E (F.obj X.left) = a * Module.finrank D X.left) :
    (adj.sinkFunctor.obj X).dimensionVector = sinkReflection a X.dimensionVector := by
  refine Eq.trans (b := ((kernelFunctor F).obj X).dimensionVector) ?_ ?_
  · ext <;> simp [Adjunction.sinkFunctor]
  rw [dimensionVector_kernelFunctor_obj F X, ha, Nat.cast_mul, sinkReflection, dimensionVector_fst]

/-- At the new source, the inverse reflection acts by the inverse integer matrix. -/
theorem dimensionVector_sourceFunctor_obj (Y : Comma G (𝟭 _))
    [Mono (adj.commaEquivalence.inverse.obj Y).hom]
    (ha : Module.finrank E (F.obj Y.right) = a * Module.finrank D Y.right) :
    (adj.sourceFunctor.obj Y).dimensionVector =
      (Y.dimensionVector.2, a * Y.dimensionVector.2 - Y.dimensionVector.1) := by
  -- Use the cokernel presentation so rank-nullity applies to the transposed map.
  change ((cokernelFunctor F).obj (adj.commaEquivalence.inverse.obj Y)).dimensionVector = _
  rw [dimensionVector_cokernelFunctor_obj]
  simp [ha]

end FGModuleCat
