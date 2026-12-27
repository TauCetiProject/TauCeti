/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Module-valued linear maps on an ideal

A linear map from an ideal of a commutative semiring to a module `N` is determined by its
value at any `N`-regular element of the ideal, even if that element does not generate the ideal.
A linear map on an ideal `I` sends `I * J` into `J • N`, for every ideal `J`
(`Ideal.apply_mem_smul_top_of_mem_mul`). If `I` is projective, the linear functionals on `I` detect
membership in `I * J` (`Ideal.forall_dual_apply_mem_iff_mem_mul`), and a bound on the torsion of
`R ⧸ I` gives one for every `R ⧸ I ^ n` (`Ideal.pow_mul_mem_pow_of_forall_mul_mem`).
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

/-- For a projective ideal `I`, an element `y` of `I` lies in `I * J` exactly when every linear
functional on `I` takes a value in `J` at `y`. -/
theorem forall_dual_apply_mem_iff_mem_mul [Module.Projective R I] {J : Ideal R} {y : I} :
    (∀ φ : Module.Dual R I, φ y ∈ J) ↔ (y : R) ∈ I * J := by
  rw [Module.forall_dual_apply_mem_iff, Submodule.mem_smul_top_iff, smul_eq_mul, mul_comm]

/-- Let `I` be a projective ideal such that `a * x ∈ I` implies `c * x ∈ I`. Then `a * x ∈ I ^ n`
implies `c ^ n * x ∈ I ^ n`. For `a` a large power of an element `r` and `c` a fixed one, this
bounds the `r`-power torsion of `R ⧸ I ^ n` in terms of that of `R ⧸ I`. -/
theorem pow_mul_mem_pow_of_forall_mul_mem [Module.Projective R I] {a c : R}
    (h : ∀ x, a * x ∈ I → c * x ∈ I) (n : ℕ) (hx : a * x ∈ I ^ n) : c ^ n * x ∈ I ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hcx : c * x ∈ I := h x (Ideal.pow_le_self n.succ_ne_zero hx)
    -- Every functional `φ` on `I` has `a * φ (c * x) = c * φ (a * x) ∈ I ^ n`.
    have key : ((c ^ n • ⟨c * x, hcx⟩ : I) : R) ∈ I * I ^ n := by
      refine I.forall_dual_apply_mem_iff_mem_mul.1 fun φ ↦ ?_
      rw [map_smul, smul_eq_mul]
      refine ih ?_
      rw [← smul_eq_mul, ← map_smul]
      refine I.apply_mem_of_mem_mul φ ?_
      rw [← pow_succ', Submodule.coe_smul, smul_eq_mul, mul_left_comm]
      exact mul_mem_left _ c hx
    rwa [Submodule.coe_smul, smul_eq_mul, ← mul_assoc, ← pow_succ, ← pow_succ'] at key

end Ideal
