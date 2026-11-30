/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.LinearAlgebra.Span.Basic

/-!
# Linear maps out of a principal ideal

For a right-regular element `π` of a semiring `R` (one with `c * π = d * π → c = d`), the
principal left ideal `R π` is free of rank one on `π`, so evaluation at `π` identifies
`Hom_R(R π, M)` with `M` for every `R`-module `M`. The identification is `S`-linear for any
semiring `S` acting on `M` compatibly with `R`; for commutative `R` one may take `S = R`, and in
a commutative ring the right-regular elements are exactly the nonzerodivisors.

## Main definitions

* `Ideal.spanSingletonHomEquiv`: the linear equivalence `Hom_R(R π, M) ≃ M`, `f ↦ f π`.
-/

public section

namespace Ideal

variable {R : Type*} [Semiring R] (S : Type*) [Semiring S] {M : Type*} [AddCommMonoid M]
  [Module R M] [Module S M] [SMulCommClass R S M] {π : R}

/-- For a right-regular `π`, evaluation at `π` identifies `Hom_R(R π, M)` with `M`, linearly over
any `S` whose action on `M` commutes with that of `R`. -/
noncomputable def spanSingletonHomEquiv (hπ : IsRightRegular π) :
    (span {π} →ₗ[R] M) ≃ₗ[S] M :=
  (LinearEquiv.congrLeft M S (LinearEquiv.toSpanSingletonOfInjective π hπ)).symm.trans
    (LinearMap.ringLmapEquivSelf R S M)

@[simp]
theorem spanSingletonHomEquiv_apply (hπ : IsRightRegular π) (f : span {π} →ₗ[R] M) :
    spanSingletonHomEquiv S hπ f = f ⟨π, mem_span_singleton_self π⟩ :=
  congrArg f (Subtype.ext
    ((LinearEquiv.coe_toSpanSingletonOfInjective_apply π hπ 1).trans (one_smul R π)))

/-- The inverse of `Ideal.spanSingletonHomEquiv` sends `x` to the map `c • π ↦ c • x`. -/
theorem spanSingletonHomEquiv_symm_apply_smul (hπ : IsRightRegular π) (x : M) (c : R) :
    (spanSingletonHomEquiv S hπ).symm x (c • ⟨π, mem_span_singleton_self π⟩) = c • x := by
  rw [map_smul, ← spanSingletonHomEquiv_apply S hπ, LinearEquiv.apply_symm_apply]

end Ideal
