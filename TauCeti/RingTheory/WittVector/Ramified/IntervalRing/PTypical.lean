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

/-! ### The hypotheses of the two interval rings -/

section Hypotheses

/-- The radius `c ^ r⁻¹` lies in `(0, 1)` for `0 < c < 1` and `0 < r`. -/
theorem rpow_inv_radius_mem_Ioo {c : ℝ≥0} (hc : (c : ℝ) ∈ Set.Ioo 0 1) {r : ℝ} (hr : 0 < r) :
    c ^ r⁻¹ ∈ Set.Ioo 0 1 :=
  ⟨NNReal.rpow_pos (by exact_mod_cast hc.1),
    NNReal.rpow_lt_one (by exact_mod_cast hc.2) (inv_pos.2 hr)⟩

/-- The image of `p` in `K` is zero if `K` is an algebra over a ring `B` of characteristic `p`. -/
theorem algebraMap_natCast_eq_zero_of_charP (O K B : Type*) [CommRing O] [CommRing K] [CommRing B]
    [Algebra O K] [Algebra O B] [Algebra B K] [IsScalarTower O B K] (p : ℕ) [CharP B p] :
    algebraMap O K p = 0 :=
  algebraMap_eq_zero_of_isScalarTower O B K (by rw [map_natCast, CharP.cast_eq_zero])

/-- A function which agrees with the valuation `v` on its integers `B` is at most `1` on `B`. -/
theorem apply_algebraMap_le_one_of_integers {K B : Type*} [CommRing K] [CommRing B] [Algebra B K]
    {v : Valuation K ℝ≥0} (hv : v.Integers B) {f : K → ℝ}
    (hf : ∀ a : B, f (algebraMap B K a) = (v (algebraMap B K a) : ℝ)) (a : B) :
    f (algebraMap B K a) ≤ 1 := by
  rw [hf]
  exact_mod_cast hv.map_le_one a

end Hypotheses

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {p : ℕ}
  [Fact p.Prime] [Fact (maximalIdeal O = Ideal.span {(p : O)})]
  [Fact ((p : O) ∈ nonZeroDivisors O)] {K : Type*} [Field K] [Algebra O K]
  {B : Type*} [CommRing B] [Algebra O B] [Algebra B K] [IsScalarTower O B K] [CharP B p]
  [PerfectRing B p] {v : Valuation K ℝ≥0}
  {F : Type*} [FunLike F K ℝ] [RingSeminormClass F K ℝ] {f : F}
  {c : ℝ≥0} {r s : ℝ} {ϖ : B}

variable
    (hq : Nat.card (ResidueField O) = p) (hv : v.Integers B)
    (hpow : IsPowMul f) (hf : ∀ a : B, f (algebraMap B K a) = (v (algebraMap B K a) : ℝ))
    (hc : (c : ℝ) ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s)
    (hϖ : ϖ ≠ 0) (hϖ' : v (algebraMap B K ϖ) < 1)

/-- The image of `p` in `K` is zero. -/
local notation "hπ" => algebraMap_natCast_eq_zero_of_charP O K B p

/-- The radius `c ^ r⁻¹` lies in `(0, 1)` for `0 < r`. -/
local notation "hrad[" hr "]" => rpow_inv_radius_mem_Ioo hc hr

/-- The `p`-typical interval ring at the radii `c ^ r⁻¹` and `c ^ s⁻¹`. -/
local notation "P[" hr ", " hs "]" => WittVector.IntervalRing p hv hϖ hϖ' hrad[hr] hrad[hs]

/-- The map to the ramified interval ring. -/
local notation "ι[" hr ", " hs "]" =>
  toIntervalRing hpow hπ hc hr hs (apply_algebraMap_le_one_of_integers hv hf)

/-- For residue cardinality p, let `B` be the integers of `v` and let `f` be power-multiplicative
and agree with `v` on `B`. The assigned value of p is `c ∈ (0,1)`; in the field, p vanishes because
`B` has characteristic p. For `0 < r ≤ s` and a nonzero `ϖ` of value below one, the ramified
interval norm of the image of an integral Witt vector lies between the s-th and r-th powers of its
p-typical interval norm at the radii `c ^ r⁻¹` and `c ^ s⁻¹`. -/
theorem norm_toIntervalRing_bounds (hrs : r ≤ s) (x : RamifiedWittVector (p : O) B) :
    ‖algebraMap (_root_.WittVector p B) P[hr, hr.trans_le hrs]
          (ringEquivWittVector hq x)‖ ^ s ≤
        ‖ι[hr, hr.trans_le hrs] x‖ ∧
      ‖ι[hr, hr.trans_le hrs] x‖ ≤
        ‖algebraMap (_root_.WittVector p B) P[hr, hr.trans_le hrs]
          (ringEquivWittVector hq x)‖ ^ r := by
  have hs := hr.trans_le hrs
  have hc' : c < 1 := by exact_mod_cast hc.2
  have he : (f : K → ℝ) ∘ IsScalarTower.toAlgHom O B K = fun a ↦ (v (algebraMap B K a) : ℝ) :=
    funext hf
  rw [toIntervalRing_apply, norm_algebraMap_intervalRing, WittVector.norm_algebraMap_intervalRing,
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
  exact ⟨max_le_max (hle _ (NNReal.rpow_lt_one hc' (inv_pos.2 hr))) le_rfl,
    max_le_max le_rfl (hle _ (NNReal.rpow_lt_one hc' (inv_pos.2 hs)))⟩

open Filter Topology

/-- For integral Witt vectors, the ramified and p-typical interval norms tend to zero
along the same filters at reciprocal radii. -/
theorem tendsto_norm_toIntervalRing_zero_iff
    {α : Type*} {l : Filter α} (x : α → RamifiedWittVector (p : O) B) :
    Tendsto (fun a ↦ ‖ι[hr, hs] (x a)‖) l (𝓝 0) ↔
      Tendsto (fun a ↦
        ‖algebraMap (_root_.WittVector p B) P[hr, hs] (ringEquivWittVector hq (x a))‖) l (𝓝 0) := by
  have transfer {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (bounds : ∀ t,
        ‖algebraMap (_root_.WittVector p B) P[hr, hs] (ringEquivWittVector hq (x t))‖ ^ b ≤
          ‖ι[hr, hs] (x t)‖ ∧ ‖ι[hr, hs] (x t)‖ ≤
          ‖algebraMap (_root_.WittVector p B) P[hr, hs] (ringEquivWittVector hq (x t))‖ ^ a) :
      Tendsto (fun t ↦ ‖ι[hr, hs] (x t)‖) l (𝓝 0) ↔
        Tendsto (fun t ↦
          ‖algebraMap (_root_.WittVector p B) P[hr, hs] (ringEquivWittVector hq (x t))‖)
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
  · exact transfer hr hs fun t ↦
      norm_toIntervalRing_bounds hq hv hpow hf hc hr hϖ hϖ' hrs (x t)
  · refine transfer hs hr fun t ↦ ?_
    simpa only [toIntervalRing_apply, norm_algebraMap_intervalRing,
      WittVector.norm_algebraMap_intervalRing, max_comm] using
      norm_toIntervalRing_bounds hq hv hpow hf hc hs hϖ hϖ' hsr (x t)

end TauCeti.RamifiedWittVector
