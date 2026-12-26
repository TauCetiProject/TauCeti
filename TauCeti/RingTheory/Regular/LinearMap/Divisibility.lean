/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Module.Projective.LinearMap

/-!
# Divisibility of linear maps by a regular element

Let `r` be an element of a commutative ring `R` that is regular on an `R`-module `N`. A linear map
`f : M → N` is a multiple of `r` in `Hom(M, N)` exactly when each of its values is a multiple of `r`
in `N` (`IsSMulRegular.linearMap_mem_smul_top_iff`): the quotients `f m / r` are unique, so they
depend linearly on `m`. No finiteness hypothesis on `M` or `N` is needed.
-/

public section

open scoped Pointwise

/-- **Divisibility of linear maps is pointwise.** If `r` is regular on `N`, a linear map `M → N` is
a multiple of `r` exactly when all its values are. -/
theorem IsSMulRegular.linearMap_mem_smul_top_iff {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {r : R} (hr : IsSMulRegular N r) {f : M →ₗ[R] N} :
    f ∈ (r • ⊤ : Submodule R (M →ₗ[R] N)) ↔ ∀ m, f m ∈ (r • ⊤ : Submodule R N) := by
  rw [← TauCeti.ker_compRight_mkQ_eq_smul_top M hr, LinearMap.mem_ker, LinearMap.ext_iff]
  simp [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul]
