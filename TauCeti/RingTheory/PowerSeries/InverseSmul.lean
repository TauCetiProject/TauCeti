/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dividing a vector-valued polynomial identity by a polynomial

Let `K` be an infinite field, `V` a `K`-vector space and `Q` a polynomial over a ring `R` with
`Algebra R K` and `Q(0) = 1`. If `∑_{i ∈ t} U ^ i • b i = Q(U) • ∑_{i ∈ s} U ^ i • a i` for every
`U ∈ K`, then each `a r` with `r ∈ s` is a combination of the `b i`, with coefficients the
coefficients of degree `r` of the power series `Q⁻¹ X ^ i`. These coefficients lie in `R` and
depend only on `Q`, `r` and `i`.

Reading off coefficients this way uses that a polynomial in `U` with vector coefficients is
determined by its values on an infinite field. The same fact for power sums over an infinite
integral domain and a torsion-free module is in the section "Recovering the coefficients" of
`TauCeti.LinearAlgebra.PolynomialFamily`.

## Main results

* `PowerSeries.sum_coeff_invOfUnit_smul_eq`: `∑_{i ∈ t} [X ^ r](Q⁻¹ X ^ i) • b i = a r`.

## References

Ported from `sum_coeff_invOfUnit_smul_eq` in `grh/src/Lib/Weil/Unramified/SplitHecke.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for `K = ℂ`.
-/

public section

open Finset Polynomial

namespace PowerSeries

/-- **Dividing a vector-valued polynomial identity by `Q`.** Let `K` be an infinite field and `V`
a `K`-vector space. If `Q : R[X]` has `Q(0) = 1` and
`∑_{i ∈ t} U ^ i • b i = Q(U) • ∑_{i ∈ s} U ^ i • a i` for every `U ∈ K`, then for `r ∈ s`, `a r`
is `∑_{i ∈ t} c_i • b i`, where `c_i ∈ R` is the coefficient of `X ^ r` in `Q⁻¹ X ^ i`. -/
theorem sum_coeff_invOfUnit_smul_eq {R K V : Type*} [CommRing R] [Field K] [Infinite K]
    [Algebra R K] [AddCommGroup V] [Module K V] {a b : ℕ → V} {s t : Finset ℕ} {r : ℕ}
    {Q : R[X]} (hQ : Q.coeff 0 = 1) (hr : r ∈ s)
    (h_rel : ∀ U : K, ∑ i ∈ t, U ^ i • b i = Q.aeval U • ∑ i ∈ s, U ^ i • a i) :
    ∑ i ∈ t, algebraMap R K (coeff r (invOfUnit (Q : R⟦X⟧) 1 * X ^ i)) • b i = a r := by
  -- Test with a linear form `f`: the relation becomes an identity of polynomials over `K`.
  refine Module.eval_apply_injective K (LinearMap.ext fun f ↦ ?_)
  have h_poly : (∑ i ∈ t, f (b i) • Polynomial.X ^ i : K[X]) =
      Q.map (algebraMap R K) * ∑ i ∈ s, f (a i) • Polynomial.X ^ i := Polynomial.funext fun U ↦ by
    simpa [Polynomial.eval_finsetSum, mul_comm, Polynomial.eval_map_algebraMap] using
      congrArg f (h_rel U)
  -- Multiply by the inverse of `Q` as a power series and read the coefficient of `X ^ r`.
  have h_inv : map (algebraMap R K) (invOfUnit (Q : R⟦X⟧) 1) *
      map (algebraMap R K) (Q : R⟦X⟧) = 1 := by
    rw [← map_mul, invOfUnit_mul (Q : R⟦X⟧) 1 (by simpa using hQ), map_one]
  have h_eq : ∑ i ∈ t, algebraMap R K (coeff r (invOfUnit (Q : R⟦X⟧) 1 * X ^ i)) * f (b i) =
      f (a r) :=
    calc _ = coeff r (map (algebraMap R K) (invOfUnit (Q : R⟦X⟧) 1) *
          coeToPowerSeries.ringHom (∑ i ∈ t, f (b i) • Polynomial.X ^ i : K[X])) := by
          simp [mul_sum, mul_comm (f _), ← coeff_map]
      _ = coeff r (map (algebraMap R K) (invOfUnit (Q : R⟦X⟧) 1) *
          coeToPowerSeries.ringHom (Q.map (algebraMap R K) *
            ∑ i ∈ s, f (a i) • Polynomial.X ^ i)) := by
          rw [h_poly]
      _ = f (a r) := by simp [← mul_assoc, h_inv, hr]
  simpa [Algebra.smul_def] using h_eq

end PowerSeries
