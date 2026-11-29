/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Norm
import TauCeti.NumberTheory.Padics.Factorial

/-!
# The factorial gain in homogeneous p-adic jets

If a homogeneous polynomial of degree `n` acts as a differential operator on a formal power
series, the jet gains `n / (p - 1)` in valuation up to a loss of `⌊log_p n⌋ + 1` for each variable
occurring in the polynomial.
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
bound for the multi-index factorials in its degree. The loss depends only on the variables
occurring in the polynomial. If the tested coefficients on both sides have norm at most one,
take `A = C = 1`. -/
theorem IsHomogeneous.norm_jetPairing_le_vars {σ R : Type*} {p : ℕ} [Fact p.Prime]
    [SeminormedCommRing R] [Module ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [IsUltrametricDist R]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (F : MvPowerSeries σ R) {A C : ℝ≥0}
    (hP : ∀ d ∈ P.support, ‖P.coeff d‖ ≤ A)
    (hF : ∀ d ∈ P.support, ‖MvPowerSeries.coeff d F‖ ≤ C) :
    ‖jetPairing P F‖ ≤ (A : ℝ) * ((p : ℝ) ^
      (P.vars.card * (Nat.log p n + 1 : ℝ) - (n : ℝ) / ((p : ℝ) - 1)) * C) := by
  let r := (p : ℝ) ^ (P.vars.card * (Nat.log p n + 1 : ℝ) - (n : ℝ) / ((p : ℝ) - 1))
  let B : ℝ≥0 := ⟨r * C, by dsimp [r]; positivity⟩
  have hB : (B : ℝ) = r * C := NNReal.coe_mk _ _
  rw [← hB]
  refine P.norm_jetPairing_le F hP fun d hd ↦ ?_
  have hdeg : d.degree = n := by
    simpa only [Finsupp.degree_apply] using (h.degree_eq_sum_deg_support hd).symm
  have hcard := Finset.card_le_card (P.support_subset_vars_of_mem_support hd)
  have hfact : ‖((d.prod fun _ k ↦ k.factorial : ℕ) : ℤ_[p])‖ ≤ r := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast]
    refine (d.norm_natCast_prod_factorial_le (p := p)).trans ?_
    dsimp [r]
    rw [hdeg]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_le)
    gcongr
  rw [hB, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
  exact (norm_smul_le _ _).trans (mul_le_mul hfact (hF d hd) (norm_nonneg _) (by positivity))

/-- In a normed `ℚ_[p]`-algebra over a finite variable type, the homogeneous jet bound can be
stated using the ambient number of variables, without computing which ones occur. -/
theorem IsHomogeneous.norm_jetPairing_le {σ R : Type*} [Finite σ] {p : ℕ} [Fact p.Prime]
    [SeminormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (F : MvPowerSeries σ R) {A C : ℝ≥0}
    (hP : ∀ d ∈ P.support, ‖P.coeff d‖ ≤ A)
    (hF : ∀ d ∈ P.support, ‖MvPowerSeries.coeff d F‖ ≤ C) :
    ‖jetPairing P F‖ ≤ (A : ℝ) * ((p : ℝ) ^
      (Nat.card σ * (Nat.log p n + 1 : ℝ) - (n : ℝ) / ((p : ℝ) - 1)) * C) := by
  let : Module ℤ_[p] R := Module.compHom R (algebraMap ℤ_[p] ℚ_[p])
  let : NormSMulClass ℤ_[p] R := ⟨fun a x ↦ by
    change ‖(algebraMap ℤ_[p] ℚ_[p] a) • x‖ = ‖a‖ * ‖x‖
    rw [norm_smul, PadicInt.algebraMap_apply, PadicInt.norm_coe]⟩
  refine (h.norm_jetPairing_le_vars (p := p) F hP hF).trans ?_
  have hcard := P.vars.card_le_natCard
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  gcongr

end MvPolynomial
