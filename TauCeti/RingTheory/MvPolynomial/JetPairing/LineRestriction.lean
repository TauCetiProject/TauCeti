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

end MvPolynomial
