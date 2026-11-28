/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Norm
import TauCeti.NumberTheory.Padics.Factorial

/-!
# The factorial gain in homogeneous p-adic jets

If a homogeneous polynomial of degree `n` acts as a differential operator on a formal power
series, the jet gains `n / (p - 1)` in valuation up to a loss of `⌊log_p n⌋ + 1` for each variable.
The norm bound only needs coefficient estimates in the degree being tested. No convergence
of the formal series is needed.

The estimate is the factorial step of `New.norm_jet_le_of_isHomogeneous` in
[`New/Derivatives/Divisibility/Count.lean`][short-proof] of the shorter GRH formalization.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Divisibility/Count.lean
-/

public section

open scoped NNReal Padic

namespace MvPolynomial

/-- A homogeneous jet has the product of the coefficient bounds, discounted by the uniform
bound for the norms of the multi-index factorials in its degree. In particular, integral
coefficients on both sides give the factorial gain with `A = C = 1`. -/
theorem IsHomogeneous.norm_jetPairing_le {σ R : Type*} [Finite σ] {p : ℕ} [Fact p.Prime]
    [SeminormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (F : MvPowerSeries σ R) {A C : ℝ≥0}
    (hP : ∀ d ∈ P.support, ‖P.coeff d‖ ≤ A)
    (hF : ∀ d ∈ P.support, ‖MvPowerSeries.coeff d F‖ ≤ C) :
    ‖jetPairing P F‖ ≤ (A : ℝ) * ((p : ℝ) ^
      (Nat.card σ * (Nat.log p n + 1 : ℝ) - (n : ℝ) / ((p : ℝ) - 1)) * C) := by
  classical
  let r := (p : ℝ) ^ (Nat.card σ * (Nat.log p n + 1 : ℝ) - (n : ℝ) / ((p : ℝ) - 1))
  let B : ℝ≥0 := ⟨r * C, by dsimp [r]; positivity⟩
  refine P.norm_jetPairing_le F (B := B) hP fun d hd ↦ ?_
  have hdeg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp hd)
  have hcard : d.support.card ≤ Nat.card σ := by
    let := Fintype.ofFinite σ
    rw [Nat.card_eq_fintype_card]
    exact d.support.card_le_univ
  have hfact : ‖((d.prod fun _ k ↦ k.factorial : ℕ) : ℚ_[p])‖ ≤ r := by
    refine (Padic.norm_natCast_prod_factorial_le d).trans ?_
    dsimp [r]
    rw [hdeg]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_le)
    gcongr
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]
  exact (norm_smul_le _ _).trans (mul_le_mul hfact (hF d hd) (norm_nonneg _) (by positivity))

end MvPolynomial
