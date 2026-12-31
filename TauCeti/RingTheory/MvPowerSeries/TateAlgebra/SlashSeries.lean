/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AutomorphyFactor
public import TauCeti.RingTheory.MvPowerSeries.GeometricProduct

/-!
# Generating series for the columns of a slash operator

For a restricted automorphy factor with multiplier `j` and substitution `w`, the images
of the monomials under the slash operator are the coefficients of
`j ∏ i, (1 - w i * X i)⁻¹`. Here the `X i` are formal variables indexing the input
columns. The coefficients lie in the Tate algebra in the output variables, so each
column can be read off without evaluating the functions at points.
-/

public section

open MvPowerSeries MulOpposite

namespace TauCeti.MvPowerSeries.RestrictedAutomorphyFactor

variable {M R : Type*} [Monoid M] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormOneClass R] {k : ℕ} (A : RestrictedAutomorphyFactor M R k)

/-- Slashing a monomial multiplies the corresponding powers of the substituted
coordinates by the automorphy factor. -/
theorem slash_monomial (γ : M) (t : Fin k →₀ ℕ) :
    A.slash (op γ) ⟨monomial t 1, isRestricted_monomial _ t 1⟩ =
      A.factor γ * ∏ i, A.subst γ i ^ t i := by
  rw [slash_apply, restrictedAnalyticSubst_apply, restrictedEval₂_monomial, map_one, one_mul]

/-- The formal series whose coefficient at `t` is the image of the monomial of exponent
`t` under the slash by `γ`. Its coefficients are entire columns of the slash matrix. -/
noncomputable def slashSeries (γ : M) :
    MvPowerSeries (Fin k) (IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :=
  fun t => A.slash (op γ) ⟨monomial t 1, isRestricted_monomial _ t 1⟩

/-- Extract a column of the slash matrix as an element of the Tate algebra. -/
@[simp]
theorem coeff_slashSeries (γ : M) (t : Fin k →₀ ℕ) :
    coeff t (A.slashSeries γ) =
      A.slash (op γ) ⟨monomial t 1, isRestricted_monomial _ t 1⟩ := by
  rw [coeff_apply, slashSeries]

/-- The generating series of slashed monomials is a product of geometric series
times the multiplier. Each denominator has constant term one, even when the
coefficient ring has zero divisors. -/
theorem slashSeries_eq_C_mul_prod_invOfUnit (γ : M) :
    A.slashSeries γ = C (A.factor γ) * ∏ i, invOfUnit (1 - C (A.subst γ i) * X i) 1 := by
  apply MvPowerSeries.ext
  intro t
  rw [coeff_slashSeries, slash_monomial, coeff_C_mul, coeff_prod_invOfUnit_one_sub_C_mul_X]

/-- Entry `(e,t)` of the weighted substitution on coefficient sequences is obtained
by extracting column `t` from the slash series and then row `e` from that column. -/
theorem matrixCoeff_weightedSubstCLM_eq_coeff_slashSeries
    [DecidableEq (WithDiscreteTopology (Fin k →₀ ℕ))] (γ : M) (e t : Fin k →₀ ℕ) :
    (weightedSubstCLM (A.factor γ) (A.subst γ) (A.norm_subst_le γ)).matrixCoeff
        (.toTopology ⊥ e) (.toTopology ⊥ t) =
      coeff e (coeff t (A.slashSeries γ)).val := by
  rw [matrixCoeff_weightedSubstCLM, coeff_slashSeries, slash_monomial]
  simp only [Subring.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]

end TauCeti.MvPowerSeries.RestrictedAutomorphyFactor
