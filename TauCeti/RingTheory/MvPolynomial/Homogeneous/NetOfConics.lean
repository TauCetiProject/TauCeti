/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Bezout
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Finiteness

/-!
# Forms of large degree in a complete intersection, and nets of conics

Let `g₁, …, gₙ` be forms of degrees `d₁, …, dₙ` in `n` variables over a field `k`, whose quotient
`k[x₁, …, xₙ] ⧸ (g₁, …, gₙ)` is finite-dimensional. Its Hilbert function is the coefficient
sequence of `∏ᵢ (1 + X + ⋯ + X ^ (dᵢ - 1))`
(`TauCeti.MvPolynomial.hilbertFunction_span_range_eq_coeff`), a polynomial of degree at most
`∑ᵢ (dᵢ - 1)`; so every form `f` of degree `s > ∑ᵢ (dᵢ - 1)` lies in the ideal, and is
`∑ᵢ gᵢ pᵢ` with forms `pᵢ` of degree `s - dᵢ`
(`TauCeti.exists_sum_mul_eq_of_moduleFinite_quotient`).

For three ternary quadratic forms `q₀, q₁, q₂` (a *net of conics*) without a common nonzero zero
over an algebraically closed extension, the quotient is finite-dimensional by the Nullstellensatz,
and `∑ᵢ (2 - 1) = 3 < 4`: every ternary quartic form is `q₀p₀ + q₁p₁ + q₂p₂` with quadratic forms
`pᵢ` (`TauCeti.exists_sum_mul_eq_of_isHomogeneous`). This is the linear step in Hilbert's proof
that a nonnegative ternary quartic is a sum of three squares of quadratic forms.

## Main results

* `TauCeti.exists_sum_mul_eq_of_moduleFinite_quotient`: forms of degree `s > ∑ᵢ (dᵢ - 1)` in the
  ideal of `n` forms in `n` variables with a finite-dimensional quotient, with homogeneous
  cofactors.
* `TauCeti.exists_sum_mul_eq_of_isHomogeneous`: a net of conics without base points generates
  every ternary quartic form, with quadratic cofactors.

## References

* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer (2004),
  proof of Lemma 7.1.10, pp. 256–258 (the net of conics, by an elementary argument).
* D. Cox, J. Little, D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Springer GTM 185 (2005),
  Chapter 3, Theorem (5.5), p. 115 (the Hilbert function of a complete intersection).

The statement for nets of conics is also proved, by Prasolov's route through the affine
Nullstellensatz, in `POLY/Positivity/QuadricNet.lean` of B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>); the proof here does not follow it.
-/

public section

open MvPolynomial

namespace TauCeti

variable {k σ : Type*} [Field k] [Fintype σ]

/-- **Forms of large degree in a complete intersection.** Let `g i`, for `i` running over the
variables `σ`, be forms of degrees `d i` over a field whose quotient is finite-dimensional. Every
form `f` of degree `s > ∑ᵢ (dᵢ - 1)` is `∑ᵢ gᵢ pᵢ` with forms `pᵢ` of degree `s - dᵢ`. -/
theorem exists_sum_mul_eq_of_moduleFinite_quotient {g : σ → MvPolynomial σ k} {d : σ → ℕ}
    (hg : ∀ i, (g i).IsHomogeneous (d i))
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] {f : MvPolynomial σ k}
    {s : ℕ} (hs : ∑ i, (d i - 1) < s) (hf : f.IsHomogeneous s) :
    ∃ p : σ → MvPolynomial σ k, (∀ i, (p i).IsHomogeneous (s - d i)) ∧ f = ∑ i, g i * p i := by
  -- The Hilbert function vanishes in degree `s`, so `f` lies in the ideal.
  have hdeg : (∏ i, ∑ j ∈ Finset.range (d i), Polynomial.X ^ j : Polynomial ℤ).natDegree < s :=
    (Polynomial.natDegree_prod_le _ _).trans_lt <| (Finset.sum_le_sum fun i _ ↦
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        (Polynomial.natDegree_X_pow_le j).trans (Nat.le_sub_one_of_lt (Finset.mem_range.1 hj)))
      |>.trans_lt hs
  have hH := TauCeti.MvPolynomial.hilbertFunction_span_range_eq_coeff rfl hg s
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, Nat.cast_eq_zero,
    Ideal.hilbertFunction_eq_zero_iff] at hH
  obtain ⟨a, ha⟩ :=
    Ideal.mem_span_range_iff_exists_fun.1 (hH f ((mem_homogeneousSubmodule _ _).2 hf))
  -- The degree-`s` component of `∑ᵢ aᵢ gᵢ` is `∑ᵢ gᵢ (aᵢ)_{s - dᵢ}`, since every `dᵢ ≤ s`.
  have hds (i : σ) : d i ≤ s := by
    have := (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j - 1)) (Finset.mem_univ i)).trans_lt hs
    omega
  refine ⟨fun i ↦ homogeneousComponent (s - d i) (a i),
    fun i ↦ homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← homogeneousComponent_eq_self hf, ← ha, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hg i).homogeneousComponent_mul_right, ite_eq_left (hds i), mul_comm]

/-- **Nets of conics without base points** (Prasolov, proof of Lemma 7.1.10): if three ternary
quadratic forms over `k` have no common nonzero zero over an algebraically closed extension `K`,
every ternary quartic form over `k` is `∑ᵢ qᵢ pᵢ` with quadratic forms `pᵢ` over `k`. -/
theorem exists_sum_mul_eq_of_isHomogeneous {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K]
    {q : Fin 3 → MvPolynomial (Fin 3) k} (hq : ∀ i, (q i).IsHomogeneous 2)
    (h0 : ∀ z : Fin 3 → K, (∀ i, aeval z (q i) = 0) → z = 0) {f : MvPolynomial (Fin 3) k}
    (hf : f.IsHomogeneous 4) :
    ∃ p : Fin 3 → MvPolynomial (Fin 3) k, (∀ i, (p i).IsHomogeneous 2) ∧ f = ∑ i, q i * p i := by
  -- The only common zero over `K` is the origin, so the quotient is finite-dimensional.
  have : Module.Finite k (MvPolynomial (Fin 3) k ⧸ Ideal.span (Set.range q)) :=
    Ideal.moduleFinite_quotient_of_finite_zeroLocus (K := K) _ <|
      (Set.finite_singleton 0).subset fun z hz ↦ h0 z fun i ↦ hz _ (Ideal.subset_span ⟨i, rfl⟩)
  exact exists_sum_mul_eq_of_moduleFinite_quotient hq (by decide) hf

end TauCeti
