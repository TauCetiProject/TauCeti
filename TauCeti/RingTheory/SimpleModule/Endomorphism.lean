/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.LinearAlgebra.End.Idempotent
import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Simple modules from one-dimensional endomorphism rings

A semisimple module whose endomorphism ring is one-dimensional over a
division ring acting compatibly is simple. This criterion is used for the
representation-level finrank-one irreducibility criterion
(`Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one`).

The proof separates into two steps. First, a one-dimensional ring has no
idempotents other than `0` and `1`
(`TauCeti.eq_zero_or_eq_one_of_finrank_eq_one_of_isIdempotentElem`, in
`TauCeti.LinearAlgebra.End.Idempotent`): every element is a scalar multiple
of the identity, since `finrank_eq_one_iff_of_ne_zero'` applied to the
identity says the identity spans the ring; the identity is nonzero because
a ring of finrank one is nontrivial (`Module.nontrivial_of_finrank_eq_succ`),
so scalar cancellation applies by `smul_left_injective`, and a scalar
idempotent in a division ring is `0` or `1`
(`IsIdempotentElem.iff_eq_zero_or_one`). Second, a nonzero semisimple module
with no nontrivial idempotent endomorphisms is simple: such a module is
indecomposable (`TauCeti.isIndecomposableModule_of_forall_isIdempotentElem`),
and an indecomposable semisimple module is simple
(`TauCeti.IsIndecomposableModule.isSimpleModule`). The zero module is a
counterexample to the second step without the nonzero hypothesis: it is
semisimple and has no nontrivial idempotent endomorphisms, but it is not
simple. Nontriviality of the module follows from nontriviality of its
endomorphism ring (`TauCeti.nontrivial_of_nontrivial_end`).

## Main results

* `TauCeti.isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one`:
  a semisimple module with a one-dimensional endomorphism ring is simple.
-/

public section

namespace TauCeti

section SemisimpleSimple

variable {K A W : Type*} [DivisionRing K] [Ring A] [AddCommGroup W] [Module A W]
  [Module K W] [SMulCommClass A K W]

/-- **A semisimple module with a one-dimensional endomorphism ring is
simple.** Let `W` be a semisimple module over a ring `A`, also a module
over a division ring `K` whose action commutes with the `A`-action, and
suppose the endomorphism ring of `W` over `A` has dimension one over `K`.
Then `W` is a simple `A`-module. -/
theorem isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one
    [IsSemisimpleModule A W]
    (h : Module.finrank K (Module.End A W) = 1) : IsSimpleModule A W := by
  have : Nontrivial (Module.End A W) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) h
  have : Nontrivial W := nontrivial_of_nontrivial_end (R := A) (M := W)
  exact (isIndecomposableModule_of_forall_isIdempotentElem fun e he ↦
    eq_zero_or_eq_one_of_finrank_eq_one_of_isIdempotentElem h e he).isSimpleModule

end SemisimpleSimple

end TauCeti
