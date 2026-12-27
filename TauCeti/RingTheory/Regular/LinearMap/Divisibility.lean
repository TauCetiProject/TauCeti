/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Divisibility of linear maps by a regular element

Let `M` and `N` be modules over a semiring `A`, and let `r` be an element of a commutative semiring
`R` that acts on `N` by `A`-linear maps. If `r` is regular on `N`, an `A`-linear map `f : M → N` is
a multiple of `r` in `Hom_A(M, N)` exactly when each of its values is a multiple of `r` in `N`
(`IsSMulRegular.linearMap_mem_smul_top_iff`): the quotients `f m / r` are unique, so they depend
linearly on `m`. No finiteness hypothesis on `M` or `N` is needed.
-/

public section

open scoped Pointwise

/-- **Divisibility of linear maps is pointwise.** If `r` is regular on `N`, an `A`-linear map
`M → N` is a multiple of `r` exactly when all its values are. -/
theorem IsSMulRegular.linearMap_mem_smul_top_iff {R A M N : Type*} [CommSemiring R] [Semiring A]
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module R N] [Module A N] [SMulCommClass A R N]
    {r : R} (hr : IsSMulRegular N r) {f : M →ₗ[A] N} :
    f ∈ (r • ⊤ : Submodule R (M →ₗ[A] N)) ↔ ∀ m, f m ∈ (r • ⊤ : Submodule R N) := by
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩ m
    exact ⟨g m, (LinearMap.smul_apply r g m).symm⟩
  · -- The quotients `f m / r` depend linearly on `m`, because multiplication by `r` is injective.
    choose w hw using h
    refine ⟨{ toFun := w, map_add' := fun m m' ↦ hr ?_, map_smul' := fun a m ↦ hr ?_ },
      LinearMap.ext hw⟩
    · simp only [smul_add, hw, map_add]
    · simp only [RingHom.id_apply, hw, map_smul, ← smul_comm a r]
