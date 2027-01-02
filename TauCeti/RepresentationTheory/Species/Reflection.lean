/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Vertex
public import TauCeti.RepresentationTheory.Species.Tensor.Basic

/-!
# Reflection for a single species arrow

Let `M` be a left-finite `(E,D)`-bimodule and `F` its tensor functor.
A representation is an object of `Comma F (𝟭 _)`, with structure map
`M ⊗[D] X ⟶ Y`. We use `Comma (𝟭 _) F` for the reflected data
`Z ⟶ M ⊗[D] X`, before transposing this map across a duality adjunction.

The equivalence `CategoryTheory.Comma.kernelCokernelEquivalence F` identifies
the subcategories without a sink or source summand, respectively, by
`FGModuleCat.epi_iff_not_retract_atSink` and `FGModuleCat.mono_iff_not_retract_atSource`.
Both functors preserve indecomposability there.

On these subcategories, the integral dimension vectors in source–sink order change by
`(x,y) ↦ (a*x-y,x)` and `(z,x) ↦ (x,a*x-z)`, where `a` is the left dimension of `M`.
For an indecomposable, the formally transformed coordinate is negative precisely at
the exceptional vertex simple. There the actual reflection is zero. This test also
holds for the zero bimodule.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234. We use left modules.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.Species.Arrow

open CategoryTheory.Comma

variable (M : Arrow.{u}) (h : M.FiniteLeft)

/-- At an epic incoming map, kernel reflection sends `(x,y)` to `(a*x-y,x)`,
where `a` is the left dimension of the arrow bimodule. -/
theorem dimensionVector_kernelFunctor_obj (X : Comma (M.tensorFunctor h) (𝟭 _)) [Epi X.hom] :
    dimensionVector ((kernelFunctor (M.tensorFunctor h)).obj X) =
      (Module.finrank M.left M.carrier * X.dimensionVector.1 - X.dimensionVector.2,
        X.dimensionVector.1) := by
  rw [X.dimensionVector_kernelFunctor_obj (M.tensorFunctor h),
    finrank_tensorFunctor_obj, Nat.cast_mul, dimensionVector_fst]

/-- Cokernel reflection recovers the original dimension vector from a monic outgoing map. -/
theorem dimensionVector_cokernelFunctor_obj (Y : Comma (𝟭 _) (M.tensorFunctor h)) [Mono Y.hom] :
    dimensionVector ((cokernelFunctor (M.tensorFunctor h)).obj Y) =
      (Y.dimensionVector.2,
        Module.finrank M.left M.carrier * Y.dimensionVector.2 - Y.dimensionVector.1) := by
  rw [Y.dimensionVector_cokernelFunctor_obj (M.tensorFunctor h),
    finrank_tensorFunctor_obj, Nat.cast_mul, dimensionVector_snd]

/-- On indecomposables, the formally transformed coordinate is nonnegative exactly
when the representation survives kernel reflection as an indecomposable. -/
theorem indecomposable_kernelFunctor_obj_iff_le {X : Comma (M.tensorFunctor h) (𝟭 _)}
    (hX : Indecomposable X) :
    Indecomposable ((kernelFunctor (M.tensorFunctor h)).obj X) ↔
      X.dimensionVector.2 ≤ Module.finrank M.left M.carrier * X.dimensionVector.1 := by
  rw [FGModuleCat.indecomposable_kernelFunctor_obj_iff _ hX]
  constructor
  · intro hn
    have := (FGModuleCat.epi_iff_not_iso_atSink _ hX).mpr hn
    have he := congrArg Prod.fst (M.dimensionVector_kernelFunctor_obj h X)
    exact sub_nonneg.mp (le_trans (by simp) he.le)
  · rintro hle ⟨e⟩
    simp [dimensionVector_eq_of_iso e] at hle

/-- Dually, the integral inverse reflection detects the exceptional source simple. -/
theorem indecomposable_cokernelFunctor_obj_iff_le {Y : Comma (𝟭 _) (M.tensorFunctor h)}
    (hY : Indecomposable Y) :
    Indecomposable ((cokernelFunctor (M.tensorFunctor h)).obj Y) ↔
      Y.dimensionVector.1 ≤ Module.finrank M.left M.carrier * Y.dimensionVector.2 := by
  rw [FGModuleCat.indecomposable_cokernelFunctor_obj_iff _ hY]
  constructor
  · intro hn
    have := (FGModuleCat.mono_iff_not_iso_atSource _ hY).mpr hn
    have he := congrArg Prod.snd (M.dimensionVector_cokernelFunctor_obj h Y)
    exact sub_nonneg.mp (le_trans (by simp) he.le)
  · rintro hle ⟨e⟩
    simp [dimensionVector_eq_of_iso e] at hle

end TauCeti.Species.Arrow
