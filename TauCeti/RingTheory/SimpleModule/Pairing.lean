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
of every `a ∈ A` on `M` has an adjoint on `N`, then the vectors of `M` that pair to zero with all of
`N` form an `A`-submodule of `M`. So `B` is zero or separates the vectors of `M`. This is the usual
proof that a nonzero invariant or contravariant form on a simple module is nondegenerate.

## Main results

* `LinearMap.separatingLeft_of_isSimpleModule`: a nonzero pairing with adjoints separates the
  vectors of a simple module.
-/

public section

namespace LinearMap

variable {A R S P M N : Type*} [Ring A] [CommSemiring R] [CommSemiring S] [AddCommMonoid P]
  [Module R P] [AddCommGroup M] [Module R M] [Module A M] [AddCommMonoid N] [Module S N]
  {σ : S →+* R}

/-- Let `B` be a nonzero pairing of a simple `A`-module `M` with a module `N`, linear in `M` and
semilinear in `N`. If for every `a ∈ A` there is a map `g : N → N` with `B (a • v) w = B v (g w)`,
then only the zero vector of `M` pairs to zero with all of `N`. -/
theorem separatingLeft_of_isSimpleModule [IsSimpleModule A M] {B : M →ₗ[R] N →ₛₗ[σ] P}
    (hB : B ≠ 0) (h : ∀ a : A, ∃ g : N → N, ∀ v w, B (a • v) w = B v (g w)) :
    B.SeparatingLeft := by
  -- The left radical of `B` as an `A`-submodule.
  let S : Submodule A M :=
    { carrier := {v | ∀ w, B v w = 0}
      add_mem' := fun hv hv' w => by rw [map_add, LinearMap.add_apply, hv, hv', add_zero]
      zero_mem' := fun w => by rw [map_zero, LinearMap.zero_apply]
      smul_mem' := fun a v hv w => by
        obtain ⟨g, hg⟩ := h a
        rw [hg, hv] }
  rcases eq_bot_or_eq_top S with hS | hS
  · exact fun v hv => (Submodule.mem_bot A).mp (hS ▸ (show v ∈ S from hv))
  · exact absurd (ext₂ fun v w => (show v ∈ S from hS ▸ Submodule.mem_top) w) hB

end LinearMap
