/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# The resolvent raises the order of an iterated domain

For a partial linear operator `A` and any scalar `lambda`, the resolvent `R(lambda, A)` maps `X`
into `D(A)` and commutes with `A` on `D(A)` (`A R(lambda) x = R(lambda) (A x)`), unconditionally
under the convention that `R(lambda, A) = 0` off the resolvent set. Inducting on `n` turns this
into the statement that `R(lambda)` maps `D(Aⁿ)` into `D(Aⁿ⁺¹)`; in particular `R(lambda)ⁿ` lands
in `D(Aⁿ)`.

These identities hold for modules over any ring, with an arbitrary topology on the module.
For generators of strongly continuous semigroups on real Banach spaces, these are the
regularising maps behind the density of the iterated domains `D(Aⁿ)`, since
`lambdaⁿ R(lambda)ⁿ` converges strongly to the identity.

## Main results

* `TauCeti.resolvent_mem_domainPow_succ`: `R(lambda)` maps `D(Aⁿ)` into `D(Aⁿ⁺¹)`.
* `TauCeti.resolvent_pow_mem_domainPow`: `R(lambda)ⁿ` maps `X` into `D(Aⁿ)`.
-/

public section

noncomputable section

namespace TauCeti

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]

/-- The resolvent raises the order of an iterated domain by one: it maps `D(Aⁿ)` into
`D(Aⁿ⁺¹)`. -/
theorem resolvent_mem_domainPow_succ (A : X →ₗ.[𝕜] X) (lambda : 𝕜) {n : ℕ}
    {x : X} (hx : x ∈ A.domainPow n) :
    LinearPMap.resolvent A lambda x ∈ A.domainPow (n + 1) := by
  induction n generalizing x with
  | zero =>
      rw [zero_add, LinearPMap.domainPow_one]
      exact A.resolvent_mem_domain lambda x
  | succ n ih =>
      refine LinearPMap.mem_domainPow_succ.mpr ⟨A.resolvent_mem_domain lambda x, ?_⟩
      rw [← A.resolvent_apply_comm lambda ⟨x, LinearPMap.domainPow_succ_le_domain A n hx⟩]
      exact ih (LinearPMap.apply_mem_domainPow hx)

/-- The `n`-th power of the resolvent regularises every vector to order `n`: it maps `X` into
`D(Aⁿ)`. -/
@[simp]
theorem resolvent_pow_mem_domainPow (A : X →ₗ.[𝕜] X) (lambda : 𝕜) (n : ℕ) (x : X) :
    (LinearPMap.resolvent A lambda ^ n) x ∈ A.domainPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simpa only [pow_succ', mul_apply_eq_comp] using resolvent_mem_domainPow_succ A lambda ih

end TauCeti

end

end
