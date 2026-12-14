/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Simple modules from one-dimensional endomorphism rings

Criteria for simplicity of a semisimple module via its endomorphism ring: a
semisimple module whose endomorphism ring is one-dimensional over a field
acting compatibly is simple. These criteria are used for absolute simplicity
of Schurian simple modules under scalar extension.

The proof separates into two steps. First, a one-dimensional endomorphism
ring has no idempotents other than `0` and `1`
(`TauCeti.eq_zero_or_eq_one_of_finrank_end_eq_one_of_isIdempotentElem`):
every endomorphism is a scalar multiple of the identity, since
`finrank_eq_one_iff_of_ne_zero'` applied to the identity says the identity
spans the endomorphism ring; the identity is nonzero because a module of
finrank one is nontrivial (`Module.nontrivial_of_finrank_eq_succ`), so
scalar cancellation applies by `smul_left_injective`, and a scalar
idempotent in a field is `0` or `1` (`IsIdempotentElem.iff_eq_zero_or_one`).
Second, a nonzero semisimple module with no nontrivial idempotent
endomorphisms is simple
(`TauCeti.isSimpleModule_of_isSemisimpleModule_of_forall_isIdempotentElem`):
such a module is indecomposable, and an indecomposable semisimple module
is simple. The zero module is a counterexample to the second step without
the nonzero hypothesis: it is semisimple and has no nontrivial idempotent
endomorphisms, but it is not simple.

## Main results

* `TauCeti.eq_zero_or_eq_one_of_finrank_end_eq_one_of_isIdempotentElem`: a
  one-dimensional endomorphism ring has no idempotents other than `0`
  and `1`.
* `TauCeti.isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one`:
  a semisimple module with a one-dimensional endomorphism ring is
  simple.
-/

public section

namespace TauCeti

section EndIdempotents

variable {K A W : Type*} [Field K] [Ring A] [AddCommGroup W] [Module A W]
  [Module K W] [SMulCommClass A K W]

/-- **A one-dimensional endomorphism ring has no nontrivial idempotents.**
Let `W` be a module over a ring `A`, also a module over a field `K` whose
action commutes with the `A`-action, and suppose the endomorphism ring of
`W` over `A` has dimension one over `K`. Then every idempotent
endomorphism of `W` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_finrank_end_eq_one_of_isIdempotentElem
    (h : Module.finrank K (Module.End A W) = 1) (e : Module.End A W)
    (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have : Nontrivial (Module.End A W) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) h
  have h1 : (1 : Module.End A W) ≠ 0 := one_ne_zero
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1).mp h e
  have hcc : IsIdempotentElem c := by
    refine smul_left_injective K h1 ?_
    calc (c * c) • (1 : Module.End A W) = c • (c • (1 : Module.End A W)) :=
          (smul_smul c c _).symm
      _ = c • e := by rw [hc]
      _ = (c • (1 : Module.End A W)) * e := (smul_one_mul c e).symm
      _ = e * e := by rw [hc]
      _ = e := he
      _ = c • (1 : Module.End A W) := hc.symm
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · exact Or.inl (by rw [← hc, zero_smul])
  · exact Or.inr (by rw [← hc, one_smul])

end EndIdempotents

section SemisimpleSimple

variable {K A W : Type*} [Field K] [Ring A] [AddCommGroup W] [Module A W]
  [Module K W] [SMulCommClass A K W]

/-- **A semisimple module with a one-dimensional endomorphism ring is
simple.** Let `W` be a semisimple module over a ring `A`, also a module
over a field `K` whose action commutes with the `A`-action, and suppose
the endomorphism ring of `W` over `A` has dimension one over `K`. Then
`W` is a simple `A`-module. -/
theorem isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one
    [IsSemisimpleModule A W]
    (h : Module.finrank K (Module.End A W) = 1) : IsSimpleModule A W := by
  have : Nontrivial (Module.End A W) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) h
  have : Nontrivial W := by
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    have hsub : Subsingleton (Module.End A W) :=
      ⟨fun f g ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact (not_subsingleton (Module.End A W)) hsub
  exact isSimpleModule_of_isSemisimpleModule_of_forall_isIdempotentElem fun e he ↦
    eq_zero_or_eq_one_of_finrank_end_eq_one_of_isIdempotentElem h e he

end SemisimpleSimple

end TauCeti
