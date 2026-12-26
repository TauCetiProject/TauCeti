/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Growth
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.ZeroLocus
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# The dimension of a projective zero set

Let `I` be a homogeneous ideal of `k[X_i : i ∈ σ]`, in finitely many variables over a field `k`,
whose projective zero set `TauCeti.projectiveZeroLocus I` is nonempty, and let `P` be a
polynomial agreeing with the Hilbert function of `I` in all large degrees. For every
algebraically closed extension `K` of `k`, the coordinate ring `k[X] ⧸ I(V(I))` of the affine
cone `V(I) ⊆ K^σ` has Krull dimension `deg P + 1`; that is, the projective set has dimension
`deg P`.

## Main statements

* `Ideal.IsHomogeneous.ringKrullDim_quotient_vanishingIdeal_eq_natDegree_hilbertPolynomial_add_one`:
  the dimension theorem.

## Implementation notes

By the Nullstellensatz (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`), `I(V(I))` is the
radical of `I`, and `k[X] ⧸ √I` has the Krull dimension of `k[X] ⧸ I`
(`TauCeti.ringKrullDim_quotient_radical`). A projective zero
excludes every power of the ideal of the variables from `I`
(`TauCeti.projectiveZeroLocus_eq_empty_of_pow_idealOfVars_le`), so `P ≠ 0`
(`Ideal.hilbertPolynomial_eq_zero_iff`), and the dimension theorem for the Hilbert polynomial
(`Ideal.IsHomogeneous.ringKrullDim_quotient_eq_natDegree_hilbertPolynomial_add_one`) applies.
The projective zero is only needed over `k` itself, and only to exclude `P = 0`.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer, 2015,
  §9.3, Theorem 11, p. 493.
* B. Braams, `lean-POLY`, `POLY/Groebner/HilbertPolynomial.lean`
  (<https://github.com/bjbraams/lean-POLY>), `IsHilbertPolynomial.ringKrullDim_eq`, the same
  statement for `Fin (n + 1)` and `K = k`, with a direct proof through standard monomials.
-/

public section

open MvPolynomial Filter

namespace Ideal.IsHomogeneous

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K] [Finite σ]
  {I : Ideal (MvPolynomial σ k)} {P : Polynomial ℚ}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The dimension theorem for projective zero sets.** Let `I` be a homogeneous ideal of
`k[X_i : i ∈ σ]` in finitely many variables with a projective zero over `k`, and let `P` agree
with the Hilbert function of `I` in all large degrees. For every algebraically closed extension
`K` of `k`, the ideal `I(V(I))` of polynomials vanishing on the zero set `V(I) ⊆ K^σ` has
`ringKrullDim (k[X] ⧸ I(V(I))) = deg P + 1`. -/
theorem ringKrullDim_quotient_vanishingIdeal_eq_natDegree_hilbertPolynomial_add_one
    [IsAlgClosed K] (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hP : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ))
    (hV : (TauCeti.projectiveZeroLocus I).Nonempty) :
    ringKrullDim (MvPolynomial σ k ⧸ vanishingIdeal k (zeroLocus K I)) =
      (P.natDegree + 1 : ℕ) := by
  -- A projective zero excludes `P = 0`.
  have hP0 : P ≠ 0 := fun h ↦ by
    obtain ⟨r, hr⟩ := (hilbertPolynomial_eq_zero_iff hP).mp h
    exact hV.ne_empty (TauCeti.projectiveZeroLocus_eq_empty_of_pow_idealOfVars_le hr)
  rw [vanishingIdeal_zeroLocus_eq_radical, TauCeti.ringKrullDim_quotient_radical,
    hI.ringKrullDim_quotient_eq_natDegree_hilbertPolynomial_add_one hP hP0]

end Ideal.IsHomogeneous
