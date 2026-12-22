/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import TauCeti.RingTheory.MvPowerSeries.LineRestriction
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution

/-!
# Jets along powers of linear forms

The jet of a multivariate power series `F` along the `k`-th power of the linear form
`Σᵢ vᵢ Xᵢ` is `k!` times the coefficient of `T^k` in the restriction `F(v₁T, …, vₙT)` of `F` to
the line spanned by `v`. This is the linear substitution identity
`MvPolynomial.jetPairing_subst_toMvPolynomial` for the column matrix `v`, applied to `X^k`.

## Main results

* `MvPolynomial.jetPairing_linearForm_pow`:
  `jet_{(Σᵢ vᵢXᵢ)^k}(F) = k! · [T^k] MvPowerSeries.substLine v F`.
* `MvPolynomial.IsHomogeneous.jetPairing_linearForm_pow`: for a homogeneous polynomial `q` of
  degree `k`, `jet_{(Σᵢ vᵢXᵢ)^k}(q) = k! · q(v)`.

## Attribution

The identity is the line step of `New.Space.taylor_line_eq_subst_jetSeries` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` of [lsernau/grh-lean][grh] at
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).

[grh]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace MvPolynomial

/-- The jet of a series along the `k`-th power of the linear form `Σᵢ vᵢ Xᵢ` is `k!` times the
coefficient of degree `k` of its restriction to the line spanned by `v`. -/
theorem jetPairing_linearForm_pow {σ R : Type*} [CommRing R] [Fintype σ] (v : σ → R)
    (F : MvPowerSeries σ R) (k : ℕ) :
    jetPairing ((∑ i, C (v i) * X i) ^ k) F =
      k.factorial * PowerSeries.coeff k (MvPowerSeries.substLine v F) := by
  let A : Matrix σ Unit R := fun i _ ↦ v i
  have hA : (fun i ↦ (A.toMvPolynomial i : MvPowerSeries Unit R)) =
      fun i ↦ v i • (PowerSeries.X : PowerSeries R) := by
    funext i
    rw [Matrix.toMvPolynomial_eq_sum_smul_X]
    simp [A, PowerSeries.X_apply]
  have haeval : aeval A.transpose.toMvPolynomial (X () ^ k : MvPolynomial Unit R) =
      (∑ i, C (v i) * X i) ^ k := by
    simp only [map_pow, aeval_X, Matrix.toMvPolynomial_eq_sum_smul_X, smul_eq_C_mul,
      Matrix.transpose_apply]
    simp only [A]
  have h := jetPairing_subst_toMvPolynomial (X () ^ k : MvPolynomial Unit R) A F
  rw [haeval, hA, ← MvPowerSeries.substLine_eq_subst, X_pow_eq_monomial, jetPairing_monomial] at h
  rw [← h]
  simp

/-- The jet of a homogeneous polynomial of degree `k` along the `k`-th power of the linear form
`Σᵢ vᵢ Xᵢ` is `k!` times its value at `v`. -/
theorem IsHomogeneous.jetPairing_linearForm_pow {σ R : Type*} [CommSemiring R] [Fintype σ]
    {q : MvPolynomial σ R} {k : ℕ} (hq : q.IsHomogeneous k) (v : σ → R) :
    jetPairing ((∑ i, C (v i) * X i) ^ k) (q : MvPowerSeries σ R) = k.factorial * eval v q := by
  simp only [← smul_eq_C_mul]
  rw [jetPairing_comm, jetPairing_eq_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d.sum (fun _ m ↦ m) = k := by
    simpa [Finsupp.weight_apply] using hq (mem_support_iff.mp hd)
  -- `d! * multinomial d = k!` for an exponent `d` of total degree `k`
  have hfac : (d.prod fun _ n ↦ (n.factorial : R)) * d.multinomial = k.factorial := by
    rw [← hdeg, Finsupp.multinomial_eq, Finsupp.prod, Finsupp.sum, ← Nat.cast_prod,
      ← Nat.cast_mul, Nat.multinomial_spec]
  rw [coeff_coe, coeff_linearCombination_X_pow_of_fintype]
  simp only [hdeg, ↓reduceIte]
  rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, ← hfac]
  ring

end MvPolynomial
