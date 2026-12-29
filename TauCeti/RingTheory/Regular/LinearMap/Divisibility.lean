/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop

/-!
# Divisibility of linear maps by a regular element

Let `M` and `N` be modules over a semiring `A`, and let `r` be an element of a commutative semiring
`R` that acts on `N` by `A`-linear maps. If `r` is regular on `N`, an `A`-linear map `f : M → N` is
a multiple of `r` in `Hom_A(M, N)` exactly when each of its values is a multiple of `r` in `N`
(`IsSMulRegular.linearMap_mem_smul_top_iff`): the quotients `f m / r` are unique, so they depend
linearly on `m`. No finiteness hypothesis on `M` or `N` is needed. The same holds for the powers of
the principal ideal `(r)` (`IsSMulRegular.linearMap_mem_span_singleton_pow_smul_top_iff`).
-/

public section

open scoped Pointwise

namespace IsSMulRegular

variable {R A M N : Type*} [CommSemiring R] [Semiring A] [AddCommMonoid M] [Module A M]
  [AddCommMonoid N] [Module R N] [Module A N] [SMulCommClass A R N] {r : R}

/-- **Divisibility of linear maps is pointwise.** If `r` is regular on `N`, an `A`-linear map
`M → N` is a multiple of `r` exactly when all its values are. -/
theorem linearMap_mem_smul_top_iff (hr : IsSMulRegular N r) {f : M →ₗ[A] N} :
    f ∈ (r • ⊤ : Submodule R (M →ₗ[A] N)) ↔ ∀ m, f m ∈ (r • ⊤ : Submodule R N) := by
  simp only [Submodule.mem_smul_top_iff_exists]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩ m
    exact ⟨g m, (LinearMap.smul_apply r g m).symm⟩
  · -- The quotient map `m ↦ f m / r` is `f` followed by the inverse of `N ≃ r • N`.
    have := SMulCommClass.symm A R N
    let e := Submodule.smulTopEquiv (R := A) hr
    let f' := f.codRestrict (r • ⊤ : Submodule A N) fun m ↦
      Submodule.mem_smul_top_iff_exists.2 (h m)
    exact ⟨e.symm ∘ₗ f', LinearMap.ext fun m ↦ (Submodule.coe_smulTopEquiv_apply hr _).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply (f' m)))⟩

/-- If `r` is regular on `N`, an `A`-linear map `M → N` lies in `(r)ⁿ • Hom(M, N)` exactly when all
its values lie in `(r)ⁿ • N`. -/
theorem linearMap_mem_span_singleton_pow_smul_top_iff (hr : IsSMulRegular N r) {n : ℕ}
    {f : M →ₗ[A] N} : f ∈ (Ideal.span {r} ^ n • ⊤ : Submodule R (M →ₗ[A] N)) ↔
      ∀ m, f m ∈ (Ideal.span {r} ^ n • ⊤ : Submodule R N) := by
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    (hr.pow n).linearMap_mem_smul_top_iff]

end IsSMulRegular
