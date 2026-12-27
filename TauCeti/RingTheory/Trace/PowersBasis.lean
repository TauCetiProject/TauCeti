/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
import TauCeti.LinearAlgebra.Basis.Powers

/-!
# The trace for a basis of powers with a scalar `n`-th power

Let `S` be a commutative algebra over `R` with a basis `1, u, …, u ^ (n - 1)` such that `u ^ n` is
in `R`. For `0 < j < n`, multiplication by `u ^ j` shifts the index of the basis by `j` modulo `n`,
so the diagonal of its matrix is zero. Hence the trace of `s` is `n` times the coordinate of `s`
at `1`.

For example, let `S` be a commutative ring `B`, regarded as an algebra over `R = B` through an
endomorphism `φ`, with `n = p`. The coordinate at `1` is then an additive map `ψ : B → B` with
`ψ (φ x * y) = x * ψ y` and `ψ 1 = 1`, and the theorem says `Tr = p • ψ`, with values in the base
ring. Applying the structure map `φ` gives the usual identity `φ ∘ Tr = p • (φ ∘ ψ)` for the trace
of `B` over `φ(B)`. Here `p` need not be invertible. In `(φ, Γ)`-module theory, `u` is `1 + π` and
`u ^ p = φ u`.

## Main results

* `Module.Basis.trace_eq_mul_repr_zero_of_pow_eq`: the trace is `n` times the coordinate at `1`.

## References

* F. Cherbonnier and P. Colmez, *Représentations p-adiques surconvergentes*, Invent. Math. 133
  (1998), §III.2.
-/

public section

namespace Module.Basis

/-- **The trace is `n` times the zeroth coordinate** for a basis of powers `u ^ i`, `i < n`, such
that `u ^ n` is a scalar. -/
theorem trace_eq_mul_repr_zero_of_pow_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} [NeZero n] (b : Basis (Fin n) R S) {u : S} (hb : ∀ i, b i = u ^ (i : ℕ)) {a : R}
    (hu : u ^ n = algebraMap R S a) (s : S) : Algebra.trace R S s = n * b.repr s 0 := by
  simp [Algebra.trace_eq_matrix_trace b, Matrix.trace, b.leftMulMatrix_apply_of_pow_eq hb hu]

end Module.Basis
