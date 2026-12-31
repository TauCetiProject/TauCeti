/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Bezout
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Finiteness

/-!
# Nets of conics without base points

For three ternary quadratic forms `q₀, q₁, q₂` (a *net of conics*) without a common nonzero zero
over an algebraically closed extension, the quotient is finite-dimensional by the Nullstellensatz,
and `∑ᵢ (2 - 1) = 3 < 4`: every ternary quartic form is `q₀p₀ + q₁p₁ + q₂p₂` with quadratic forms
`pᵢ` (`TauCeti.exists_isHomogeneous_and_eq_sum_mul_of_no_common_nonzero_zero`). This is the linear
step in Hilbert's proof that a nonnegative ternary quartic is a sum of three squares of
quadratic forms.

We apply `TauCeti.MvPolynomial.exists_isHomogeneous_and_eq_sum_mul_of_moduleFinite_quotient`.

## References

* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer (2004),
  proof of Lemma 7.1.10, pp. 256–258.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
  `POLY/Positivity/QuadricNet.lean`, `exists_eq_sum_mul_of_forall_eval_eq_zero`.
  Braams finds a singular conic in a pencil and restricts to the two lines. Here the Hilbert
  function gives ideal membership.
-/

public section

open MvPolynomial

namespace TauCeti

variable {k : Type*} [Field k]

/-- **Nets of conics without base points** (Prasolov, proof of Lemma 7.1.10): if three ternary
quadratic forms over `k` have no common nonzero zero over an algebraically closed extension `K`,
every ternary quartic form over `k` is `∑ᵢ qᵢ pᵢ` with quadratic forms `pᵢ` over `k`. -/
theorem exists_isHomogeneous_and_eq_sum_mul_of_no_common_nonzero_zero
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K]
    {q : Fin 3 → MvPolynomial (Fin 3) k} (hq : ∀ i, (q i).IsHomogeneous 2)
    (h0 : ∀ z : Fin 3 → K, (∀ i, aeval z (q i) = 0) → z = 0) {f : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 4) :
    ∃ p : Fin 3 → MvPolynomial (Fin 3) k, (∀ i, (p i).IsHomogeneous 2) ∧ f = ∑ i, q i * p i := by
  -- The only common zero over `K` is the origin, so the quotient is finite-dimensional.
  have : Module.Finite k (MvPolynomial (Fin 3) k ⧸ Ideal.span (Set.range q)) :=
    Ideal.moduleFinite_quotient_of_finite_zeroLocus (K := K) _ <|
      (Set.finite_singleton 0).subset fun z hz ↦
        Set.mem_singleton_iff.mpr <| h0 z fun i ↦
          mem_zeroLocus_iff.mp hz _ (Ideal.subset_span (Set.mem_range_self i))
  exact MvPolynomial.exists_isHomogeneous_and_eq_sum_mul_of_moduleFinite_quotient
    rfl hq (by decide) hf

end TauCeti
