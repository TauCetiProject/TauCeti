/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Rings of integral elements in normed fields

A ring of integral elements of a nontrivially normed field contains all elements of norm
less than one. If it is a valuation ring, it contains either each element or its inverse.
Every proper valuation overring assigns value less than one to elements of norm less than one.
These facts supply the valuation subrings underlying the points of the adic spectrum.
-/

public section

open Filter Topology

namespace TauCeti.Huber

/-- In a ring of integral elements `K⁺` of `K` that is a valuation ring, every element of `K` or
its inverse lies in `K⁺`. An element `x` of `K` is the quotient of `cⁿ x` by `cⁿ`, both in `K⁺` for
some `c` of norm less than one and `n` large, and one of these divides the other in `K⁺`. -/
theorem IsRingOfIntegralElements.mem_or_inv_mem {K : Type*} [NontriviallyNormedField K]
    [NonarchimedeanRing K] {Kplus : Subring K} (hK : IsRingOfIntegralElements Kplus)
    [ValuationRing Kplus] (x : K) : x ∈ Kplus ∨ x⁻¹ ∈ Kplus := by
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
  have hc (n : ℕ) : c ^ n ≠ 0 := pow_ne_zero n (norm_pos_iff.mp hc0)
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hc1).mul_const
    ‖x‖).eventually (gt_mem_nhds (by simp : 0 * ‖x‖ < 1))).exists
  have hcn : c ^ n ∈ Kplus :=
    pow_mem (hK.mem_of_isTopologicallyNilpotent (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc1)) n
  have hxn : c ^ n * x ∈ Kplus := hK.mem_of_isTopologicallyNilpotent
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rwa [norm_mul, norm_pow]))
  rcases ValuationRing.dvd_total (⟨c ^ n * x, hxn⟩ : Kplus) ⟨c ^ n, hcn⟩ with ⟨d, hd⟩ | ⟨d, hd⟩
  · -- `cⁿ = cⁿ x d`, so `x⁻¹ = d`
    right
    have hd' : c ^ n * 1 = c ^ n * (x * d) := by
      rw [mul_one, ← mul_assoc]
      exact congrArg Subtype.val hd
    rw [inv_eq_of_mul_eq_one_right (mul_left_cancel₀ (hc n) hd').symm]
    exact d.property
  · -- `cⁿ x = cⁿ d`, so `x = d`
    left
    rw [mul_left_cancel₀ (hc n) (congrArg Subtype.val hd)]
    exact d.property

/-- For a valuation subring `O ≠ K` containing a ring of integral elements, an element of norm
less than one has `O`-valuation less than one: were it a unit of `O`, the powers of its inverse
would carry every element of `K` into `O`. -/
theorem IsRingOfIntegralElements.valuation_lt_one_of_norm_lt_one {K : Type*} [NormedField K]
    [NonarchimedeanRing K] {Kplus : Subring K} (hK : IsRingOfIntegralElements Kplus)
    {O : ValuationSubring K} (hle : Kplus ≤ O.toSubring) (hO : O ≠ ⊤) {a : K} (ha : ‖a‖ < 1) :
    O.valuation a < 1 := by
  refine ((O.valuation_le_one_iff a).mpr (hle (hK.mem_of_isTopologicallyNilpotent
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha)))).lt_of_ne
    fun h1 ↦ hO (eq_top_iff.mpr fun y _ ↦ ?_)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at h1
  have hinv : a⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, h1, inv_one])
  -- some `y * aⁿ` has norm less than one, hence lies in `K⁺ ⊆ O`
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha).const_mul
    ‖y‖).eventually (gt_mem_nhds (by simp : ‖y‖ * 0 < 1))).exists
  have hyn : y * a ^ n ∈ O := hle (hK.mem_of_isTopologicallyNilpotent
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rwa [norm_mul, norm_pow])))
  have hy : y = y * a ^ n * a⁻¹ ^ n := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, mul_one]
  rw [hy]
  exact mul_mem hyn (pow_mem hinv n)

end TauCeti.Huber
