/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Basic
public import TauCeti.RingTheory.WittVector.Ramified.GaussNorm.PTypical
public import TauCeti.RingTheory.WittVector.IntervalRing.Basic

/-!
# Reciprocal radii on integral Witt vectors

Write R for the ramified interval norm with positive exponents `r` and `s` and P for the p-typical
interval norm at radii `c ^ r⁻¹` and `c ^ s⁻¹`, where `0 < c < 1` is the assigned value of p.
For uniformizer p and residue cardinality p, assume that the power-multiplicative seminorm
agrees with the valuation on its perfect ring of integers.

For `r ≤ s` and integral Witt vectors, `P(x) ^ s ≤ R(x) ≤ P(x) ^ r`. In either endpoint
order the two norms detect the same families converging to zero along any filter. Applied to
differences, this identifies the induced topologies on integral vectors before localization.
The bounds use `P(x) ≤ 1`, which can fail after inverting p.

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
  rw [Real.rpow_max (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hs.le,
    Real.rpow_max (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hr.le]
  exact ⟨max_le_max (hle _ h₁.2) le_rfl, max_le_max le_rfl (hle _ h₂.2)⟩

open Filter Topology

include hf in
/-- For integral Witt vectors, the ramified and p-typical interval norms tend to zero
along the same filters at reciprocal radii. -/
theorem tendsto_norm_algebraMap_intervalRing_mapBounded_zero_iff
    {α : Type*} {l : Filter α} (x : α → RamifiedWittVector (p : O) B) :
    Tendsto (fun a ↦ ‖algebraMap Wᵇ R (i (x a))‖) l (𝓝 0) ↔
      Tendsto (fun a ↦ ‖algebraMap (_root_.WittVector p B) P (ringEquivWittVector hq (x a))‖)
        l (𝓝 0) := by
  have transfer {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (bounds : ∀ t, ‖algebraMap (_root_.WittVector p B) P (ringEquivWittVector hq (x t))‖ ^ b ≤
        ‖algebraMap Wᵇ R (i (x t))‖ ∧ ‖algebraMap Wᵇ R (i (x t))‖ ≤
          ‖algebraMap (_root_.WittVector p B) P (ringEquivWittVector hq (x t))‖ ^ a) :
      Tendsto (fun t ↦ ‖algebraMap Wᵇ R (i (x t))‖) l (𝓝 0) ↔
        Tendsto (fun t ↦ ‖algebraMap (_root_.WittVector p B) P (ringEquivWittVector hq (x t))‖)
          l (𝓝 0) := by
    constructor
    · intro h
      refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ (h.rpow_const_nhds_zero (inv_pos.mpr hb))
      exact fun t ↦ (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _) hb).2
        (bounds t).1
    · intro h
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ (bounds t).2)
        (h.rpow_const_nhds_zero ha)
  rcases le_total r s with hrs | hsr
  · exact transfer hr hs fun t ↦ norm_algebraMap_intervalRing_mapBounded_bounds
      hq hv hpow hπ hB hf hc hr hs hrs hϖ hϖ' h₁ h₂ (x t)
  · refine transfer hs hr fun t ↦ ?_
    simpa only [norm_algebraMap_intervalRing, WittVector.norm_algebraMap_intervalRing, max_comm]
      using norm_algebraMap_intervalRing_mapBounded_bounds
        hq hv hpow hπ hB hf hc hs hr hsr hϖ hϖ' h₂ h₁ (x t)

end TauCeti.RamifiedWittVector
