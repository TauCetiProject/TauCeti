/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Pairings on a simple module

Let `B` be a pairing of a simple module `M` over a ring `A` with a second module `N`. If the action
of every `a ∈ A` on `M` has an adjoint on `N`, then a vector `v ≠ 0` that pairs to zero with all of
`N` generates `M`, and all of `M` pairs to zero with `N`. So `B` is zero or separates the vectors of
`M`. This is the usual proof that a nonzero invariant or contravariant form on a simple module is
nondegenerate.

## Main results

* `LinearMap.separatingLeft_of_isSimpleModule`: a nonzero pairing with adjoints separates the
  vectors of a simple module.
-/

public section

namespace LinearMap

variable {A R S R' S' M N P : Type*} [Ring A] [Semiring R] [Semiring S] [Semiring R'] [Semiring S']
  [AddCommGroup M] [Module R M] [Module A M] [AddCommMonoid N] [Module S N] [AddCommMonoid P]
  [Module R' P] [Module S' P] [SMulCommClass S' R' P] {ρ : R →+* R'} {σ : S →+* S'}

/-- Let `B` be a nonzero pairing of a simple `A`-module `M` with a module `N`, semilinear in both
variables. If for every `a ∈ A` there is a map `g : N → N` with `B (a • v) w = B v (g w)`, then only
the zero vector of `M` pairs to zero with all of `N`. -/
theorem separatingLeft_of_isSimpleModule [IsSimpleModule A M] {B : M →ₛₗ[ρ] N →ₛₗ[σ] P}
    (hB : B ≠ 0) (h : ∀ a : A, ∃ g : N → N, ∀ v w, B (a • v) w = B v (g w)) :
    B.SeparatingLeft := by
  intro v hv
  by_contra hv0
  refine hB (ext₂ fun x w => ?_)
  obtain ⟨a, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective A hv0 x
  obtain ⟨g, hg⟩ := h a
  rw [toSpanSingleton_apply, hg, hv, LinearMap.zero_apply, LinearMap.zero_apply]

end LinearMap
