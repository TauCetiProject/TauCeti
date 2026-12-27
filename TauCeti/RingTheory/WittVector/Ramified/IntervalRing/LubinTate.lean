/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import TauCeti.Algebra.Group.Pow
import TauCeti.Analysis.SpecificLimits.DoublingGrowth

/-!
# The Teichmüller series attached to the Lubin–Tate universal cover

Let `O` be a local ring with finite residue field of cardinality `q` and maximal ideal generated
by a nonzerodivisor `π`. Let `A` be a commutative `O`-algebra with `π = 0` and a
power-multiplicative ring seminorm `f`. For a family `x : ℤ → A` with `x (i + 1) ^ q = x i`
and `f (x 0) < 1`, take the series `∑ᵢ πⁱ [x i]` with Teichmüller representatives.

In Proposition II.2.2, Fargues and Scholze use this series to identify the Lubin–Tate
universal cover with the global sections of `O(1)` on the relative Fargues–Fontaine curve.
This file proves two results on annuli needed for that comparison. The global
isomorphism remains outside its scope.

* `TauCeti.RamifiedWittVector.summable_zpow_mul_teichmuller_intervalRing`
  proves summability in the interval ring for positive exponents `r, s` and
  value `0 < c < 1` of `π`.
* `TauCeti.RamifiedWittVector.intervalRingFrobenius_tsum_zpow_mul_teichmuller`
  gives the eigenvalue `π` under the Frobenius from `[q r, q s]` to `[r, s]`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.2.2, p. 60.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Filter Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hs : 0 < s)

local notation "q" => Nat.card (ResidueField O)
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ
local notation "B" => IntervalRing hpow hπ hc hr hs
local notation "τ" => MonoidHom.comp (RingHom.toMonoidHom (algebraMap Wᵇ B))
  (boundedTeichmuller _ _ hπ)
local notation "u" =>
  IsUnit.unit (Huber.IsPseudoUniformizer.isUnit
    (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs))

variable (x : ℤ → A)

/-- The negative part `∑ₙ π⁻ⁿ [x (-n)]` is summable in the interval ring if
`x (-n) = x 0 ^ (q ^ n)` for all natural numbers `n` and `‖[x 0]‖ < 1`. -/
private theorem summable_zpow_neg_mul_teichmuller_intervalRing
    (hneg : ∀ n : ℕ, x (-(n : ℤ)) = x 0 ^ (q ^ n))
    (ht : ‖τ (x 0)‖ < 1) :
    Summable fun n : ℕ ↦ ((u ^ (-(n : ℤ)) : Bˣ) : B) * τ (x (-(n : ℤ))) := by
  -- The negative tail uses the exact norm of a single term and a geometric majorant.
  have hq : 1 < q := Finite.one_lt_card
  have hpos (n : ℕ) : 0 < q ^ n := pow_pos (zero_lt_one.trans hq) _
  have hn := isPowMul_norm_intervalRing hpow hπ hc hr hs
  have hg := summable_geometric_of_lt_one hc.1.le hc.2
  have he := TauCeti.tendsto_pow_mul_pow_pow_atTop_nhds_zero (c ^ 2)⁻¹
    ((abs_norm _).trans_lt ht) hq
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with n h
  have hbound : ((c ^ 2)⁻¹) ^ n * ‖τ (x 0)‖ ^ (q ^ n) ≤ 1 := h.le
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos (pow_pos hc.1 2) n), mul_one] at hbound
  apply le_of_mul_le_mul_left _ (pow_pos hc.1 n)
  have hu : ((u ^ (n : ℤ) : Bˣ) : B) = algebraMap O B π ^ n := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [← norm_algebraMap_self_pow_mul_intervalRing, ← hu, ← mul_assoc, ← Units.val_mul]
  rw [zpow_neg, mul_inv_cancel, Units.val_one, one_mul]
  have hnorm : ‖τ (x 0) ^ (q ^ n)‖ = ‖τ (x 0)‖ ^ (q ^ n) := hn _ (hpos n)
  rw [hneg, map_pow, hnorm]
  simpa only [sq, mul_pow] using hbound

/-- If `x (i + 1) ^ q = x i` for all `i` and `f (x 0) < 1`, the Teichmüller series
`∑ᵢ πⁱ [x i]` over `i : ℤ` is summable in the interval ring. -/
theorem summable_zpow_mul_teichmuller_intervalRing
    (hx : ∀ i, x (i + 1) ^ q = x i) (hx₀ : f (x 0) < 1) :
    Summable fun i : ℤ ↦ ((u ^ i : Bˣ) : B) * τ (x i) := by
  have hq : 1 < q := Finite.one_lt_card
  have hpos (n : ℕ) : 0 < q ^ n := pow_pos (zero_lt_one.trans hq) _
  have hx' : ∀ i, x i ^ q = x (i - 1) := fun i ↦ by simpa using hx (i - 1)
  have hrec := TauCeti.apply_sub_mul_eq_pow_of_pow_eq (d := 1) hx'
  have ht : ‖τ (x 0)‖ < 1 := by
    rw [MonoidHom.comp_apply, RingHom.coe_toMonoidHom, norm_teichmuller_intervalRing]
    exact max_lt (Real.rpow_lt_one (apply_nonneg f _) hx₀ hr)
      (Real.rpow_lt_one (apply_nonneg f _) hx₀ hs)
  have hn := isPowMul_norm_intervalRing hpow hπ hc hr hs
  have hg := summable_geometric_of_lt_one hc.1.le hc.2
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply hg.of_norm_bounded
    intro n
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
      norm_algebraMap_self_pow_mul_intervalRing]
    refine mul_le_of_le_one_right (pow_nonneg hc.1.le _) ?_
    have h := hn.apply_le_max_one_apply_pow (hpos n).ne' (τ (x n))
    have hroot : x n ^ (q ^ n) = x 0 := by simpa using (hrec n n).symm
    rw [← map_pow, hroot, max_eq_left ht.le] at h
    exact h
  · refine summable_zpow_neg_mul_teichmuller_intervalRing hpow hπ hc hr hs x ?_ ht
    intro n
    simpa using hrec 0 n

local notation "hr'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hr : 0 < (q : ℝ) * r)
local notation "hs'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hs : 0 < (q : ℝ) * s)
local notation "B'" => IntervalRing hpow hπ hc hr' hs'
local notation "u'" =>
  IsUnit.unit (Huber.IsPseudoUniformizer.isUnit
    (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr' hs'))
local notation "τ'" => MonoidHom.comp (RingHom.toMonoidHom (algebraMap Wᵇ B'))
  (boundedTeichmuller _ _ hπ)

/-- The Frobenius on the rescaled interval sends the Teichmüller series to `π` times the
series on the original interval. -/
theorem intervalRingFrobenius_tsum_zpow_mul_teichmuller
    (hx : ∀ i, x (i + 1) ^ q = x i) (hx₀ : f (x 0) < 1) :
    intervalRingFrobenius hpow hπ hc hr hs (∑' i : ℤ, ((u' ^ i : B'ˣ) : B') * τ' (x i)) =
      algebraMap O B π * ∑' i : ℤ, ((u ^ i : Bˣ) : B) * τ (x i) := by
  let g := intervalRingFrobenius hpow hπ hc hr hs
  have hu : Units.map (g : B' →* B) u' = u := by
    apply Units.ext
    rw [Units.coe_map, AlgHom.coe_toMonoidHom, IsUnit.unit_spec, IsUnit.unit_spec]
    exact g.commutes π
  have h := summable_zpow_mul_teichmuller_intervalRing hpow hπ hc hr hs x hx hx₀
  rw [(summable_zpow_mul_teichmuller_intervalRing hpow hπ hc hr' hs' x hx hx₀).map_tsum g
    continuous_intervalRingFrobenius, ← h.tsum_mul_left]
  refine (Equiv.addRight (1 : ℤ)).tsum_eq _ |>.symm.trans ?_
  refine tsum_congr fun i ↦ ?_
  have hui (j : ℤ) : g ((u' ^ j : B'ˣ) : B') = ((u ^ j : Bˣ) : B) := by
    rw [← AlgHom.coe_toMonoidHom g, ← Units.coe_map, map_zpow, hu]
  rw [Equiv.coe_addRight, map_mul, hui]
  simp only [MonoidHom.comp_apply, RingHom.coe_toMonoidHom]
  rw [intervalRingFrobenius_algebraMap, boundedFrobenius_boundedTeichmuller, hx]
  rw [zpow_add, zpow_one, Units.val_mul, IsUnit.unit_spec]
  rw [mul_comm _ (algebraMap O B π), mul_assoc]

end TauCeti.RamifiedWittVector
