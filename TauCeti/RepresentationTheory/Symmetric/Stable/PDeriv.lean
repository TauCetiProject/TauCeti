/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
import TauCeti.RingTheory.MvPolynomial.Symmetric.PDeriv

/-!
# Partial derivatives of a symmetric function in finitely many variables

Let `R` be a commutative ring and `x` a symmetric function over `R`. The partial derivatives of
`x(X₀, …, X_(d-1))` are given by the skewing operators `p_r^⊥` of the power sums:

`∂ᵢ x(X) = ∑_{r ≥ 1} Xᵢ^(r - 1) (p_r^⊥ x)(X)`.

Over a `ℚ`-algebra this is the chain rule for `x` as a polynomial in the power sums, since `p_r^⊥`
is `r ∂/∂p_r` and `∂ᵢ p_r = r Xᵢ^(r - 1)`. On the elementary symmetric functions it reads
`∂ᵢ e_n = ∑_{r ≥ 1} (-1)^(r - 1) Xᵢ^(r - 1) e_(n - r)`.
The formula expresses a differential operator in the variables `Xᵢ` through the power sums, and so
relates its values for different numbers of variables.

The sum over `r` is finite, because `p_r^⊥ x = 0` for `r` greater than the degrees of `x`
(`TauCeti.SymmetricFunction.exists_forall_skew_psumOrZero_eq_zero`). It is written over
`Finset.range N` for any such bound `N`, with `TauCeti.SymmetricFunction.psumOrZero` in place of
`p_r` so that the term `r = 0` vanishes.

## Main results

* `TauCeti.SymmetricFunction.pderiv_specialization`: `∂ᵢ x(X) = ∑_{r ≥ 1} Xᵢ^(r - 1) (p_r^⊥ x)(X)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 3: the operators `p_r^⊥ = r ∂/∂p_r`.
-/

public section

namespace TauCeti.SymmetricFunction

open DirectSum (of)
open MvPolynomial Finset

variable {R : Type*} [CommRing R]

/-- The formula for the partial derivatives on the elementary symmetric functions:
`∂ᵢ e_(n + 1) = ∑_{r ≥ 1} Xᵢ^(r - 1) (p_r^⊥ e_(n + 1))(X)`. -/
private theorem pderiv_specialization_of_stableEsymm {d N n : ℕ} (hN : n + 1 < N) (i : Fin d) :
    pderiv i (specialization R d (of _ (n + 1) (stableEsymm R (n + 1)))) =
      ∑ r ∈ range N, X i ^ (r - 1) *
        specialization R d (skew R (psumOrZero R r) (of _ (n + 1) (stableEsymm R (n + 1)))) := by
  have hu : ∀ r ≥ n + 2, X i ^ (r - 1) * specialization R d
      (skew R (psumOrZero R r) (of _ (n + 1) (stableEsymm R (n + 1)))) = 0 := fun r hr => by
    rw [skew_psumOrZero_of_eq_zero_of_lt _ hr, map_zero, mul_zero]
  rw [eventually_constant_sum hu hN, sum_range_succ', specialization_of,
    coe_stableSymmetricProj_stableEsymm, pderiv_esymm_succ_eq_sum]
  simp only [psumOrZero_zero, map_zero, LinearMap.zero_apply, mul_zero, add_zero]
  refine sum_congr rfl fun r hr => ?_
  rw [psumOrZero_of_ne_zero R r.add_one_ne_zero, skew_of_stablePsum_apply_of_stableEsymm,
    esymmInt_natCast_sub, ite_eq_left (by simpa using hr), Nat.add_sub_cancel,
    Nat.add_sub_add_right, map_smul, specialization_of, coe_stableSymmetricProj_stableEsymm,
    smul_eq_C_mul]
  simp only [map_pow, map_neg, map_one]
  ring

/-- **The partial derivatives of a symmetric function in `d` variables**:
`∂ᵢ x(X) = ∑_{r ≥ 1} Xᵢ^(r - 1) (p_r^⊥ x)(X)`, over every commutative ring. The sum runs up to any
bound `N` beyond which `p_r^⊥ x` vanishes; the term `r = 0` is zero. -/
theorem pderiv_specialization {d N : ℕ} {x : SymmetricFunction R}
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0) (i : Fin d) :
    pderiv i (specialization R d x) =
      ∑ r ∈ range N, X i ^ (r - 1) * specialization R d (skew R (psumOrZero R r) x) := by
  -- both sides are derivations in `x`, so for large bounds it suffices to compare them on `e_n`
  have h : ∀ᶠ M in Filter.atTop, pderiv i (specialization R d x) =
      ∑ r ∈ range M, X i ^ (r - 1) * specialization R d (skew R (psumOrZero R r) x) := by
    clear hx
    obtain ⟨q, rfl⟩ := esymmAlgHom_surjective R x
    induction q using MvPolynomial.induction_on with
    | C a =>
      have h1 (r : ℕ) : skew R (psumOrZero R r) 1 = 0 := by
        simpa using skew_psumOrZero_apply_mul r (1 : SymmetricFunction R) 1
      exact .of_forall fun M => by simp [Algebra.algebraMap_eq_smul_one, h1]
    | add p q hp hq =>
      filter_upwards [hp, hq] with M hp hq
      simp only [map_add, hp, hq, mul_add, sum_add_distrib]
    | mul_X p n hp =>
      filter_upwards [hp, Filter.eventually_gt_atTop (n + 1)] with M hp hM
      rw [map_mul, map_mul, pderiv_mul, hp, esymmAlgHom_X, pderiv_specialization_of_stableEsymm hM,
        sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [skew_psumOrZero_apply_mul, map_add, map_mul, map_mul]
      ring
  obtain ⟨M, hM, hNM⟩ := (h.and (Filter.eventually_ge_atTop N)).exists
  rw [hM]
  exact eventually_constant_sum (fun r hr => by rw [hx r hr, map_zero, mul_zero]) hNM

end TauCeti.SymmetricFunction
