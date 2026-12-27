/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Basic
public import TauCeti.RingTheory.WittVector.Ramified.GaussNorm.PTypical
public import TauCeti.RingTheory.WittVector.IntervalRing.Basic

/-!
# Reciprocal radii on integral Witt vectors

For a uniformizer p and residue cardinality p, `norm_algebraMap_intervalRing_mapBounded_bounds`
compares the two interval norms on integral Witt vectors. The base is a valued field with
perfect ring of integers, and the power-multiplicative seminorm restricts to its valuation
on the integers. The exponents satisfy `0 < r ≤ s`, and the value of p is `0 < c < 1`.

## References

* Kedlaya and Liu, *Relative p-adic Hodge theory: Foundations*, §§5.1–5.3 and §6.1.
* `RamifiedWittVector.gaussNorm_eq_gaussValuation_rpow_inv_rpow` for the single-radius formula.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing
open scoped NNReal

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {p : ℕ}
  [Fact p.Prime] [Fact (maximalIdeal O = Ideal.span {(p : O)})]
  [Fact ((p : O) ∈ nonZeroDivisors O)] {K : Type*} [Field K] [Algebra O K]
  {B : Subalgebra O K} [CharP B p] [PerfectRing B p] {v : Valuation K ℝ≥0}
  {F : Type*} [FunLike F K ℝ] [RingSeminormClass F K ℝ] {f : F}
  {c : ℝ≥0} {r s : ℝ} {ϖ : B}

variable
    (hq : Nat.card (ResidueField O) = p) (hv : v.Integers B)
    (hpow : IsPowMul f) (hπ : algebraMap O K (p : O) = 0)
    (hB : ∀ a ∈ B, f a ≤ 1) (hf : ∀ a : B, f a = (v (algebraMap B K a) : ℝ))
    (hc : (c : ℝ) ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap B K ϖ) < 1)
    (h₁ : c ^ r⁻¹ ∈ Set.Ioo 0 1) (h₂ : c ^ s⁻¹ ∈ Set.Ioo 0 1)

local notation "R" => IntervalRing hpow hπ hc hr hs
local notation "P" => WittVector.IntervalRing p hv hϖ hϖ' h₁ h₂
local notation "Wᵇ" => boundedSubalgebra (π := (p : O)) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ
local notation "i" => mapBounded (π := (p : O)) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ hB

include hf hrs in
/-- For residue cardinality p, let `B` be the integers of `v` and let `f` be power-multiplicative
and agree with `v` on `B`, where `f ≤ 1`. Assume p vanishes in the field and has assigned value
`c ∈ (0,1)`. For `0 < r ≤ s` and a nonzero `ϖ` of value below one, the ramified interval norm
of the image of an integral Witt vector lies between the s-th and r-th powers of its p-typical
interval norm at the radii `c ^ r⁻¹` and `c ^ s⁻¹`. -/
theorem norm_algebraMap_intervalRing_mapBounded_bounds
    (x : RamifiedWittVector (p : O) B) :
    ‖algebraMap (_root_.WittVector p B) P (ringEquivWittVector hq x)‖ ^ s ≤
      ‖algebraMap Wᵇ R (i x)‖ ∧
    ‖algebraMap Wᵇ R (i x)‖ ≤
      ‖algebraMap (_root_.WittVector p B) P (ringEquivWittVector hq x)‖ ^ r := by
  have hc' : c < 1 := by exact_mod_cast hc.2
  have he : (f : K → ℝ) ∘ B.val = fun a ↦ (v (algebraMap B K a) : ℝ) := funext hf
  rw [norm_algebraMap_intervalRing, WittVector.norm_algebraMap_intervalRing,
    coe_mapBounded, gaussNorm_map, gaussNorm_map]
  rw [he, gaussNorm_eq_gaussValuation_rpow_inv_rpow hq hv hc' hr,
    gaussNorm_eq_gaussValuation_rpow_inv_rpow hq hv hc' hs]
  have hle (a : ℝ≥0) (ha : a < 1) :
      (WittVector.gaussValuation p hv a ha (ringEquivWittVector hq x) : ℝ) ^ s ≤
        (WittVector.gaussValuation p hv a ha (ringEquivWittVector hq x) : ℝ) ^ r :=
    Real.rpow_le_rpow_of_exponent_ge' (NNReal.coe_nonneg _)
      (by exact_mod_cast WittVector.gaussValuation_le_one hv ha (ringEquivWittVector hq x))
      hr.le hrs
  constructor
  · rcases le_total (WittVector.gaussValuation p hv (c ^ r⁻¹) h₁.2 (ringEquivWittVector hq x))
      (WittVector.gaussValuation p hv (c ^ s⁻¹) h₂.2 (ringEquivWittVector hq x)) with h | h
    · rw [max_eq_right (NNReal.coe_le_coe.mpr h)]
      exact le_max_right _ _
    · rw [max_eq_left (NNReal.coe_le_coe.mpr h)]
      exact (hle _ h₁.2).trans (le_max_left _ _)
  · exact max_le (Real.rpow_le_rpow (NNReal.coe_nonneg _) (le_max_left _ _) hr.le)
      ((hle _ h₂.2).trans (Real.rpow_le_rpow (NNReal.coe_nonneg _) (le_max_right _ _) hr.le))

end TauCeti.RamifiedWittVector
