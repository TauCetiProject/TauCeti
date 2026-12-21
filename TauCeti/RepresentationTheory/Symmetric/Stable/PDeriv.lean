/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PowerSum
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# Partial derivatives of a symmetric function in finitely many variables

Let `R` be a `ℚ`-algebra and `x` a symmetric function over `R`. The partial derivatives of
`x(X₀, …, X_(d-1))` are given by the skewing operators `p_r^⊥` of the power sums:

`∂ᵢ x(X) = ∑_{r ≥ 1} Xᵢ^(r - 1) (p_r^⊥ x)(X)`.

This is the chain rule for `x` as a polynomial in the power sums, since `p_r^⊥` is `r ∂/∂p_r` and
`∂ᵢ p_r = r Xᵢ^(r - 1)`. It expresses a differential operator in the variables `Xᵢ` through the
power sums, and so relates its values for different numbers of variables.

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

open MvPolynomial Finset

variable {R : Type*} [CommRing R]

/-- **The partial derivatives of a symmetric function in `d` variables**:
`∂ᵢ x(X) = ∑_{r ≥ 1} Xᵢ^(r - 1) (p_r^⊥ x)(X)`. The sum runs up to any bound `N` beyond which
`p_r^⊥ x` vanishes; the term `r = 0` is zero. -/
theorem pderiv_specialization [Algebra ℚ R] {d N : ℕ} {x : SymmetricFunction R}
    (hx : ∀ r, N ≤ r → skew R (psumOrZero R r) x = 0) (i : Fin d) :
    pderiv i (specialization R d x) =
      ∑ r ∈ range N, X i ^ (r - 1) * specialization R d (skew R (psumOrZero R r) x) := by
  obtain ⟨q, rfl⟩ := psumAlgHom_surjective R x
  -- a bound `M ≥ N` for which the variables of `q` lie among `X₀, …, X_(M-1)`
  obtain ⟨M, hM⟩ := q.vars.exists_nat_subset_range
  have hv : q.vars ⊆ range (max M N) := hM.trans (range_mono (le_max_left _ _))
  have hu : ∀ r ≥ N, X i ^ (r - 1) *
      specialization R d (skew R (psumOrZero R r) (psumAlgHom R q)) = 0 := fun r hr => by
    rw [hx r hr, map_zero, mul_zero]
  rw [← eventually_constant_sum hu (n := max M N + 1) (by omega), sum_range_succ',
    specialization_psumAlgHom, pderiv_aeval_of_vars_subset _ _ hv]
  simp only [psumOrZero_zero, map_zero, LinearMap.zero_apply, mul_zero, add_zero]
  refine sum_congr rfl fun r _ => ?_
  rw [psumOrZero_of_ne_zero R r.succ_ne_zero, skew_of_stablePsum_apply_psumAlgHom, map_nsmul,
    specialization_psumAlgHom, pderiv_psum]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

end TauCeti.SymmetricFunction
