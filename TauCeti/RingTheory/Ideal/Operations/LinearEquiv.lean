/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Ideal multiples of a module under linear equivalences

A linear equivalence `e : M ≃ₗ[R] N` identifies `I • M` with `I • N`, for every ideal `I` of `R`.
Hence conditions stated through membership in `I • M`, such as bounds on the torsion of `M ⧸ I M`,
pass from `M` to `N`.

## Main results

* `LinearEquiv.apply_mem_smul_top_iff`: `e x ∈ I • N` if and only if `x ∈ I • M`.
* `LinearEquiv.forall_smul_mem_smul_top_imp_iff`: "`a • x ∈ I • M` implies `c • x ∈ I • M`" holds
  for `M` if and only if it holds for `N`.
-/

public section

namespace LinearEquiv

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- A linear equivalence `e : M ≃ₗ[R] N` identifies `I • M` with `I • N`. -/
@[simp]
theorem apply_mem_smul_top_iff (e : M ≃ₗ[R] N) {I : Ideal R} {x : M} :
    e x ∈ I • (⊤ : Submodule R N) ↔ x ∈ I • (⊤ : Submodule R M) :=
  ⟨fun h ↦ by simpa using Submodule.smul_top_le_comap_smul_top I e.symm.toLinearMap h,
    fun h ↦ Submodule.smul_top_le_comap_smul_top I e.toLinearMap h⟩

/-- For linearly equivalent modules `M` and `N`, every element of `M ⧸ I M` killed by `a` is killed
by `c` if and only if every element of `N ⧸ I N` killed by `a` is killed by `c`. -/
theorem forall_smul_mem_smul_top_imp_iff (e : M ≃ₗ[R] N) {I : Ideal R} {a c : R} :
    (∀ x : M, a • x ∈ I • (⊤ : Submodule R M) → c • x ∈ I • (⊤ : Submodule R M)) ↔
      ∀ x : N, a • x ∈ I • (⊤ : Submodule R N) → c • x ∈ I • (⊤ : Submodule R N) := by
  simp only [← e.surjective.forall, ← map_smul, apply_mem_smul_top_iff, e.surjective.forall]

end LinearEquiv
