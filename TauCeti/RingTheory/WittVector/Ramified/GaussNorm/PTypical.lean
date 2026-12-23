/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.RingTheory.WittVector.GaussValuation
public import TauCeti.RingTheory.WittVector.Ramified.GaussNorm.Basic
public import TauCeti.RingTheory.WittVector.Ramified.PTypical

/-!
# Gauss norms on ramified and on `p`-typical Witt vectors

Suppose that `π = q = p`, so that the ramified Witt vectors are the `p`-typical ones
(`TauCeti.RamifiedWittVector.ringEquivWittVector`), and that `A` is the ring of integers of a
valuation `v` on a field, perfect of characteristic `p`. There are two normalizations of the Gauss
norm of `x = ∑ₙ [aₙ] pⁿ`:

* for `r < 1`, the Gauss valuation `λ_r(x) = supₙ v(aₙ) rⁿ` (`TauCeti.WittVector.gaussValuation`),
  which fixes the values of Teichmüller representatives and varies the value `r` of `p`;
* for `ρ > 0`, the Gauss norm `|x|_ρ = supₙ v(aₙ) ^ ρ cⁿ` (`TauCeti.RamifiedWittVector.gaussNorm`),
  which fixes the value `c` of `p` and varies the values of Teichmüller representatives.

They are related by `|x|_ρ = λ_r(x) ^ ρ` for `c = r ^ ρ`. So for a fixed value `c` of `p`, the
exponent `ρ` corresponds to the radius `r = c ^ (1 / ρ)`: with `v(ϖ) = c`, this is
`|ϖ| ^ (1 / ρ)`, and the exponents are the reciprocals of the radii of the interval rings.

## Main results

* `TauCeti.RamifiedWittVector.gaussNorm_eq_gaussValuation_rpow`: `|x|_ρ = λ_r(x) ^ ρ` for
  `c = r ^ ρ`.
* `TauCeti.RamifiedWittVector.gaussNorm_eq_gaussValuation_rpow_inv_rpow`: the same with `r`
  expressed by `c` and `ρ`.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing
open scoped NNReal

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {p : ℕ}
  [Fact p.Prime] [Fact (maximalIdeal O = Ideal.span {(p : O)})] [Fact ((p : O) ∈ nonZeroDivisors O)]
  {A : Type*} [CommRing A] [Algebra O A] [CharP A p] [PerfectRing A p]
  {K : Type*} [Field K] [Algebra A K] {v : Valuation K ℝ≥0} {ρ : ℝ}

/-- **Comparison with the Gauss valuation on `p`-typical Witt vectors**: if `p` has value
`c = r ^ ρ`, then `|x|_ρ = λ_r(x) ^ ρ`. -/
theorem gaussNorm_eq_gaussValuation_rpow (hq : Nat.card (ResidueField O) = p) (hv : v.Integers A)
    {r : ℝ≥0} (hr : r < 1) (hρ : 0 < ρ) (x : RamifiedWittVector (p : O) A) :
    gaussNorm (fun a ↦ (v (algebraMap A K a) : ℝ)) ((r : ℝ) ^ ρ) ρ x =
      (TauCeti.WittVector.gaussValuation p hv r hr (ringEquivWittVector hq x) : ℝ) ^ ρ := by
  set y := ringEquivWittVector hq x with hy
  have hterm (n : ℕ) : gaussTerm (fun a ↦ (v (algebraMap A K a) : ℝ)) ((r : ℝ) ^ ρ) ρ x n =
      ((v (algebraMap A K (y.teichmullerCoeff n)) * r ^ n : ℝ≥0) : ℝ) ^ ρ := by
    rw [gaussTerm_eq_of_pow_eq (a := y.teichmullerCoeff n) (fun _ ↦ NNReal.coe_nonneg _)
      (fun a n _ ↦ by simp) (by rw [hq, WittVector.teichmullerCoeff_pow, hy,
        coeff_ringEquivWittVector])]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_pow_comm (NNReal.coe_nonneg r)]
  have hle (n : ℕ) : gaussTerm (fun a ↦ (v (algebraMap A K a) : ℝ)) ((r : ℝ) ^ ρ) ρ x n ≤
      (TauCeti.WittVector.gaussValuation p hv r hr y : ℝ) ^ ρ := by
    rw [hterm]
    gcongr
    exact TauCeti.WittVector.le_gaussValuation hv hr y n
  refine (gaussNorm_le hle).antisymm ((Real.le_rpow_inv_iff_of_pos (NNReal.coe_nonneg _)
    (gaussNorm_nonneg (fun _ ↦ NNReal.coe_nonneg _) x) hρ).1 ?_)
  rw [TauCeti.WittVector.gaussValuation_apply, NNReal.coe_iSup]
  refine ciSup_le fun n ↦ (Real.le_rpow_inv_iff_of_pos (NNReal.coe_nonneg _)
    (gaussNorm_nonneg (fun _ ↦ NNReal.coe_nonneg _) x) hρ).2 ?_
  exact (hterm n).symm.trans_le ((HasGaussNorm.of_forall_le hle).gaussTerm_le n)

/-- **The dictionary between exponents and radii**: if `p` has value `c < 1`, then
`|x|_ρ = λ_r(x) ^ ρ` for the radius `r = c ^ (1 / ρ)`. -/
theorem gaussNorm_eq_gaussValuation_rpow_inv_rpow (hq : Nat.card (ResidueField O) = p)
    (hv : v.Integers A) {c : ℝ≥0} (hc : c < 1) (hρ : 0 < ρ) (x : RamifiedWittVector (p : O) A) :
    gaussNorm (fun a ↦ (v (algebraMap A K a) : ℝ)) c ρ x =
      (TauCeti.WittVector.gaussValuation p hv (c ^ ρ⁻¹) (NNReal.rpow_lt_one hc (inv_pos.2 hρ))
        (ringEquivWittVector hq x) : ℝ) ^ ρ := by
  rw [← gaussNorm_eq_gaussValuation_rpow hq hv _ hρ, ← NNReal.coe_rpow,
    NNReal.rpow_inv_rpow hρ.ne']

end TauCeti.RamifiedWittVector
