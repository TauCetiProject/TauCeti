/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Faithfully flat scalar extension reflects equality of linear maps

Two linear maps over a commutative ring `R` are equal if their scalar extensions to a faithfully
flat `R`-algebra are equal. Mathlib's `LinearMap.baseChange_inj` has the same conclusion for a flat
target module and a faithful algebra; here the target module is arbitrary.

## Main results

* `LinearMap.baseChange_eq_iff_of_faithfullyFlat`: `f.baseChange S = g.baseChange S ↔ f = g` for a
  faithfully flat algebra `S`.
-/

public section

open scoped TensorProduct

/-- Scalar extension to a faithfully flat algebra reflects equality of linear maps. -/
theorem LinearMap.baseChange_eq_iff_of_faithfullyFlat {R M N : Type*} (S : Type*) [CommRing R]
    [Ring S] [Algebra R S] [Module.FaithfullyFlat R S] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] {f g : M →ₗ[R] N} :
    f.baseChange S = g.baseChange S ↔ f = g := by
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ ?_, fun h ↦ by rw [h]⟩
  have hm := LinearMap.congr_fun h ((1 : S) ⊗ₜ[R] m)
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← sub_eq_zero,
    ← TensorProduct.tmul_sub, Module.FaithfullyFlat.one_tmul_eq_zero_iff, sub_eq_zero] at hm
  exact hm
