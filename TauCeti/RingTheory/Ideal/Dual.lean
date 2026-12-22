/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Module-valued linear maps on an ideal

A linear map from an ideal of a commutative semiring to a module `N` is determined by its
value at any `N`-regular element of the ideal, even if that element does not generate the ideal.
A linear map on an ideal `I` sends `I * J` into `J • N`, for every ideal `J`
(`Ideal.apply_mem_smul_top_of_mem_mul`).
-/

public section

namespace Ideal

variable {R : Type*} [CommSemiring R] (I : Ideal R) {x : R}

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- For a linear map on an ideal, scaling its value at `j` by `x` gives the same result
as scaling its value at `x` by `j`. -/
theorem smul_linearMap_apply (h : I →ₗ[R] N) (hx : x ∈ I) (j : I) :
    x • h j = (j : R) • h ⟨x, hx⟩ := by
  rw [← map_smul, ← map_smul]
  apply congrArg h
  apply Subtype.ext
  simpa only [Submodule.coe_smul, smul_eq_mul] using mul_comm x (j : R)

/-- Two linear maps from an ideal to `N` agree if they agree at one `N`-regular element. -/
theorem linearMap_ext_of_isSMulRegular (hx : x ∈ I) (hr : IsSMulRegular N x)
    {h k : I →ₗ[R] N} (e : h ⟨x, hx⟩ = k ⟨x, hx⟩) : h = k := by
  refine LinearMap.ext fun j ↦ hr ?_
  simp only [I.smul_linearMap_apply _ hx, e]

/-- A linear map `f` on an ideal `I` sends `I * J` into `J • N`, for every ideal `J`: an element of
`I * J` lies in `J • I`. -/
theorem apply_mem_smul_top_of_mem_mul (f : I →ₗ[R] N) {J : Ideal R} {y : I}
    (hy : (y : R) ∈ I * J) : f y ∈ J • (⊤ : Submodule R N) :=
  Submodule.smul_top_le_comap_smul_top J f <|
    (Submodule.mem_smul_top_iff J I y).mpr (by rwa [smul_eq_mul, mul_comm])

/-- A linear functional `f` on an ideal `I` sends `I * J` into `J`. -/
theorem apply_mem_of_mem_mul (f : I →ₗ[R] R) {J : Ideal R} {y : I} (hy : (y : R) ∈ I * J) :
    f y ∈ J := by
  simpa using I.apply_mem_smul_top_of_mem_mul f hy

end Ideal
