/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.Polynomial.Div

/-!
# Specializing algebraic elements

Let `y` be algebraic over the polynomial ring `R[X]`, and let `f` be a ring homomorphism that
specializes `X` to `a`. A polynomial relation for `y` specializes to one for `f y` over `R`, but the
specialized relation is trivial when `X - a` divides all coefficients. If `X - a` is not a zero
divisor in the ring containing `y`, one can first cancel the powers of `X - a` common to all
coefficients, so `f y` is algebraic over `R`.

## Main results

* `IsAlgebraic.exists_aeval_eq_zero_and_not_C_dvd`: a relation whose coefficients are not all
  divisible by a given non-zero-divisor.
* `IsAlgebraic.map_of_algebraMap_eval`: algebraicity over `R[X]` specializes to algebraicity
  over `R`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), proof of
  Proposition 6.1.12, p. 168.
* The cancellation argument is adapted from
  `EnumerativeCombinatorics.exists_eval₂_pushSummable_eq_zero` in
  [`AxiomMath/EnumerativeCombinatorics`](https://github.com/AxiomMath/EnumerativeCombinatorics),
  `EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0).
-/

public section

open Polynomial

/-- Let `y` be algebraic over `R`, and let `p : R` be a non-zero-divisor in `A` that divides each
nonzero element of `R` to a finite power only. Then `y` satisfies a polynomial relation over `R`
whose coefficients are not all divisible by `p`. -/
theorem IsAlgebraic.exists_aeval_eq_zero_and_not_C_dvd {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {y : A} (hy : IsAlgebraic R y) {p : R}
    (hp : algebraMap R A p ∈ nonZeroDivisors A) (hfin : ∀ q : R, q ≠ 0 → FiniteMultiplicity p q) :
    ∃ Q : R[X], aeval y Q = 0 ∧ ¬ C p ∣ Q := by
  obtain ⟨P, hP, hPy⟩ := hy
  have hPfin : FiniteMultiplicity (C p) P := by
    obtain ⟨n, hn⟩ := hfin _ (leadingCoeff_ne_zero.mpr hP)
    refine ⟨n, fun h ↦ hn ?_⟩
    rw [← C_pow, C_dvd_iff_dvd_coeff] at h
    exact h _
  obtain ⟨Q, hPQ, hQ⟩ := hPfin.exists_eq_pow_mul_and_not_dvd
  rw [hPQ, map_mul, map_pow, aeval_C] at hPy
  exact ⟨Q, (mem_nonZeroDivisors_iff.mp (pow_mem hp _)).1 _ hPy, hQ⟩

/-- Let `y ∈ A` be algebraic over `R[X]` and let `f : A →+* B` be a ring homomorphism that
specializes `X` to `a`, that is, `f p = p(a)` for `p : R[X]`. If `X - a` is not a zero divisor in
`A`, then `f y` is algebraic over `R`. -/
theorem IsAlgebraic.map_of_algebraMap_eval {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R[X] A] [Algebra R B] {y : A} (hy : IsAlgebraic R[X] y) {a : R}
    (ha : algebraMap R[X] A (X - C a) ∈ nonZeroDivisors A) (f : A →+* B)
    (hf : ∀ p : R[X], f (algebraMap R[X] A p) = algebraMap R B (p.eval a)) :
    IsAlgebraic R (f y) := by
  obtain ⟨Q, hQy, hQ⟩ :=
    hy.exists_aeval_eq_zero_and_not_C_dvd ha fun q hq ↦ finiteMultiplicity_X_sub_C a hq
  refine ⟨Q.map (evalRingHom a), fun h ↦ hQ ?_, ?_⟩
  · rw [C_dvd_iff_dvd_coeff]
    intro j
    simpa [dvd_iff_isRoot] using congr(($h).coeff j)
  · have hcomp : (algebraMap R B).comp (evalRingHom a) = f.comp (algebraMap R[X] A) :=
      RingHom.ext fun p ↦ (hf p).symm
    rw [← map_aeval_eq_aeval_map hcomp, hQy, map_zero]
