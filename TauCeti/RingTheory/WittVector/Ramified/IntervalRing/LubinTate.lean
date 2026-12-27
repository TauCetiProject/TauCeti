/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import TauCeti.RingTheory.Perfection

/-!
# The Lubin–Tate series on relative period annuli

Let `O` be a local ring with finite residue field of cardinality `q` and maximal ideal generated
by a nonzerodivisor `π`. Let `A` be a commutative `O`-algebra with `π = 0` and a
power-multiplicative ring seminorm `f`. For a family `x : ℤ → A` with `x (i + 1) ^ q = x i`
and `f (x 0) < 1`, take the series `∑ᵢ πⁱ [x i]` with Teichmüller representatives.

* `TauCeti.RamifiedWittVector.summable_lubinTateSeries` proves summability in the interval ring
  for any positive exponents `r, s` and value `0 < c < 1` of `π`.
* `TauCeti.RamifiedWittVector.intervalRingFrobenius_tsum_lubinTateSeries` gives the eigenvalue
  `π` under the Frobenius from `[q r, q s]` to `[r, s]` under the same hypotheses.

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

/-- The negative tail is dominated by a geometric series after finitely many terms. -/
private theorem summable_lubinTateSeries_neg
    (hneg : ∀ n : ℕ, x (-(n : ℤ)) = x 0 ^ (q ^ n))
    (ht : ‖τ (x 0)‖ < 1) :
    Summable fun n : ℕ ↦ ((u ^ (-(n : ℤ)) : Bˣ) : B) * τ (x (-(n : ℤ))) := by
  -- The negative tail uses the exact norm of a single term and a geometric majorant.
  have hq : 1 < q := Finite.one_lt_card
  have hpos (n : ℕ) : 0 < q ^ n := pow_pos (zero_lt_one.trans hq) _
  have hn := isPowMul_norm_intervalRing hpow hπ hc hr hs
  have hg := summable_geometric_of_lt_one hc.1.le hc.2
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (pow_pos hc.1 2) ht
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have he := (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hq').const_mul_left (d : ℝ)
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [he.eventuallyLE] with n hn'
  have hdn : d * n ≤ q ^ n := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) * n),
      abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) ^ n)] at hn'
    exact_mod_cast hn'
  apply le_of_mul_le_mul_left _ (pow_pos hc.1 n)
  have hu : ((u ^ (n : ℤ) : Bˣ) : B) = algebraMap O B π ^ n := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [← norm_algebraMap_self_pow_mul_intervalRing, ← hu, ← mul_assoc, ← Units.val_mul]
  rw [zpow_neg, mul_inv_cancel, Units.val_one, one_mul]
  have hnorm : ‖τ (x 0) ^ (q ^ n)‖ = ‖τ (x 0)‖ ^ (q ^ n) := hn _ (hpos n)
  rw [hneg, map_pow, hnorm]
  calc
    _ ≤ ‖τ (x 0)‖ ^ (d * n) := pow_le_pow_of_le_one (norm_nonneg _) ht.le hdn
    _ ≤ (c ^ 2) ^ n := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hd.le _
    _ = c ^ n * c ^ n := by rw [sq, mul_pow]

/-- The positive and negative tails of the Lubin–Tate series converge on each annulus. -/
theorem summable_lubinTateSeries (hx : ∀ i, x (i + 1) ^ q = x i) (hx₀ : f (x 0) < 1) :
    Summable fun i : ℤ ↦ ((u ^ i : Bˣ) : B) * τ (x i) := by
  have hq : 1 < q := Finite.one_lt_card
  have hpos (n : ℕ) : 0 < q ^ n := pow_pos (zero_lt_one.trans hq) _
  have hxpow (i : ℤ) (n : ℕ) : x (i + n) ^ (q ^ n) = x i := by
    have hstep (k : ℕ) : x (i + ↑(k + 1)) ^ q = x (i + k) := by
      rw [Nat.cast_succ, ← add_assoc, hx]
    simpa using TauCeti.pow_pow_of_succ_pow_eq (t := fun k ↦ x (i + k)) (p := q) hstep 0 n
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
    have hroot : x n ^ (q ^ n) = x 0 := by simpa using hxpow 0 n
    rw [← map_pow, hroot, max_eq_left ht.le] at h
    exact h
  · refine summable_lubinTateSeries_neg hpow hπ hc hr hs x ?_ ht
    intro n
    simpa using (hxpow (-(n : ℤ)) n).symm

local notation "hr'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hr : 0 < (q : ℝ) * r)
local notation "hs'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hs : 0 < (q : ℝ) * s)
local notation "B'" => IntervalRing hpow hπ hc hr' hs'
local notation "u'" =>
  IsUnit.unit (Huber.IsPseudoUniformizer.isUnit
    (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr' hs'))
local notation "τ'" => MonoidHom.comp (RingHom.toMonoidHom (algebraMap Wᵇ B'))
  (boundedTeichmuller _ _ hπ)

/-- The Frobenius on the rescaled interval sends the Lubin–Tate series to `π` times the
series on the original interval. -/
theorem intervalRingFrobenius_tsum_lubinTateSeries
    (hx : ∀ i, x (i + 1) ^ q = x i) (hx₀ : f (x 0) < 1) :
    intervalRingFrobenius hpow hπ hc hr hs (∑' i : ℤ, ((u' ^ i : B'ˣ) : B') * τ' (x i)) =
      algebraMap O B π * ∑' i : ℤ, ((u ^ i : Bˣ) : B) * τ (x i) := by
  let g := intervalRingFrobenius hpow hπ hc hr hs
  have hu : Units.map g.toRingHom.toMonoidHom u' = u := by
    apply Units.ext
    rw [Units.coe_map, RingHom.coe_toMonoidHom, IsUnit.unit_spec, IsUnit.unit_spec]
    exact g.commutes π
  have h := summable_lubinTateSeries hpow hπ hc hr hs x hx hx₀
  rw [(summable_lubinTateSeries hpow hπ hc hr' hs' x hx hx₀).map_tsum g
    continuous_intervalRingFrobenius, ← h.tsum_mul_left]
  refine (Equiv.addRight (1 : ℤ)).tsum_eq _ |>.symm.trans ?_
  refine tsum_congr fun i ↦ ?_
  have hui (j : ℤ) : g ((u' ^ j : B'ˣ) : B') = ((u ^ j : Bˣ) : B) := by
    have e := map_zpow (Units.map g.toRingHom.toMonoidHom) u' j
    rw [hu] at e
    have hcoe : g ((u' ^ j : B'ˣ) : B') = g.toRingHom ((u' ^ j : B'ˣ) : B') :=
      congrFun (AlgHom.coe_toRingHom g).symm _
    refine hcoe.trans ?_
    simpa only [Units.coe_map, RingHom.coe_toMonoidHom] using
      congrArg (fun z : Bˣ ↦ (z : B)) e
  rw [Equiv.coe_addRight, map_mul, hui]
  simp only [MonoidHom.comp_apply, RingHom.coe_toMonoidHom]
  rw [intervalRingFrobenius_algebraMap, boundedFrobenius_boundedTeichmuller, hx]
  rw [zpow_add, zpow_one, Units.val_mul, IsUnit.unit_spec]
  rw [mul_comm _ (algebraMap O B π), mul_assoc]

end TauCeti.RamifiedWittVector
