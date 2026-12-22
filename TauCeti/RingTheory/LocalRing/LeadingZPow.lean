/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.RingTheory.LocalRing.MaximalIdeal.RingHom

/-!
# Leading terms over a local ring

Let `O` be a local ring with maximal ideal `𝔪`, let `K` be a field that is an `O`-algebra, and let
`t ∈ O`. An element `x` of `K` has *leading term* `t ^ d`, for an integer `d`, if `x = t ^ d * u`
with `u` the image of an element of the group `1 + 𝔪` of principal units. Then `x⁻¹` has leading
term `t ^ (-d)`, and when `t` has nonzero image in `K`, leading terms multiply. The elements with
leading term `t ^ 0` are the images of the elements of `1 + 𝔪`. If `t ∈ 𝔪` has nonzero image in `K`,
an element with leading term `t ^ d` comes from `O` if and only if `d ≥ 0`, and from `𝔪` if and only
if `d > 0`.

## Main definitions

* `TauCeti.HasLeadingZPow`: `x` has leading term `t ^ d`.

## Main results

* `TauCeti.HasLeadingZPow.mul`, `TauCeti.HasLeadingZPow.inv`, `TauCeti.HasLeadingZPow.zpow`,
  `TauCeti.HasLeadingZPow.prod`: products, inverses and powers.
* `TauCeti.HasLeadingZPow.add_of_lt`: for `t ∈ 𝔪` with nonzero image in `K`, adding a term with a
  larger exponent.
* `TauCeti.HasLeadingZPow.unique`: for such `t`, the exponent is unique.
* `TauCeti.HasLeadingZPow.exists_algebraMap_eq_iff`,
  `TauCeti.HasLeadingZPow.exists_mem_maximalIdeal_iff`, `TauCeti.hasLeadingZPow_zero_iff`: the
  elements that come from `O`, from `𝔪` and from `1 + 𝔪`.
-/

public section

open IsLocalRing

namespace TauCeti

variable {O K : Type*} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {t : O} {d e : ℤ}
  {x y : K}

/-- `x ∈ K` **has leading term** `t ^ d` if `x = t ^ d * u` with `u` the image of an element of
`1 + 𝔪`, where `𝔪` is the maximal ideal of the local ring `O`. -/
def HasLeadingZPow (t : O) (d : ℤ) (x : K) : Prop :=
  ∃ u ∈ (maximalIdeal O).principalUnitGroup, x = algebraMap O K t ^ d * algebraMap O K (u : O)

/-- The defining property of `HasLeadingZPow`. -/
theorem hasLeadingZPow_iff : HasLeadingZPow t d x ↔
    ∃ u ∈ (maximalIdeal O).principalUnitGroup,
      x = algebraMap O K t ^ d * algebraMap O K (u : O) :=
  Iff.rfl

/-- The elements with leading term `t ^ 0` are the images of the elements of `1 + 𝔪`. -/
theorem hasLeadingZPow_zero_iff :
    HasLeadingZPow t 0 x ↔ ∃ a : O, a - 1 ∈ maximalIdeal O ∧ algebraMap O K a = x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, Ideal.mem_principalUnitGroup.mp hu, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨u, rfl⟩ := isUnit_of_mem_nonunits_one_sub_self a
      ((mem_maximalIdeal _).mp (by simpa using neg_mem ha))
    exact ⟨u, Ideal.mem_principalUnitGroup.mpr ha, by simp⟩

namespace HasLeadingZPow

/-- `t ^ d` has leading term `t ^ d`. -/
@[simp]
theorem self (t : O) (d : ℤ) : HasLeadingZPow t d (algebraMap O K t ^ d) :=
  ⟨1, one_mem _, by simp⟩

/-- `1` has leading term `t ^ 0`. -/
@[simp]
theorem one (t : O) : HasLeadingZPow t 0 (1 : K) := by
  simpa using self (K := K) t 0

/-- Leading terms multiply when `t` has nonzero image in `K`. -/
theorem mul (ht : algebraMap O K t ≠ 0) (hx : HasLeadingZPow t d x) (hy : HasLeadingZPow t e y) :
    HasLeadingZPow t (d + e) (x * y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨u * w, mul_mem hu hw, by rw [zpow_add₀ ht, Units.val_mul, map_mul, mul_mul_mul_comm]⟩

/-- If `x` has leading term `t ^ d`, then `x⁻¹` has leading term `t ^ (-d)`. -/
theorem inv (hx : HasLeadingZPow t d x) : HasLeadingZPow t (-d) x⁻¹ := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨u⁻¹, inv_mem hu, by rw [mul_inv, zpow_neg, ← map_units_inv]⟩

/-- When `t` has nonzero image in `K`, the quotient of elements with leading terms `t ^ d` and
`t ^ e` has leading term `t ^ (d - e)`. -/
theorem div (ht : algebraMap O K t ≠ 0) (hx : HasLeadingZPow t d x) (hy : HasLeadingZPow t e y) :
    HasLeadingZPow t (d - e) (x / y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul ht hy.inv

/-- If `x` has leading term `t ^ d`, then `x ^ n` has leading term `t ^ (n * d)`. -/
theorem pow (hx : HasLeadingZPow t d x) (n : ℕ) : HasLeadingZPow t (n * d) (x ^ n) := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨u ^ n, pow_mem hu n, by
    rw [mul_pow, mul_comm (n : ℤ), zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]⟩

/-- If `x` has leading term `t ^ d`, then `x ^ n` has leading term `t ^ (n * d)`, for an
integer `n`. -/
theorem zpow (hx : HasLeadingZPow t d x) (n : ℤ) : HasLeadingZPow t (n * d) (x ^ n) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hx.pow n
  · simpa using (hx.pow n).inv

/-- Leading terms multiply in finite products when `t` has nonzero image in `K`. -/
theorem prod (ht : algebraMap O K t ≠ 0) {κ : Type*} (s : Finset κ) {d : κ → ℤ} {x : κ → K}
    (h : ∀ j ∈ s, HasLeadingZPow t (d j) (x j)) :
    HasLeadingZPow t (∑ j ∈ s, d j) (∏ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul ht
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- If `t` has nonzero image in `K`, an element with a leading term is nonzero. -/
theorem ne_zero (ht : algebraMap O K t ≠ 0) (hx : HasLeadingZPow t d x) : x ≠ 0 := by
  obtain ⟨u, -, rfl⟩ := hx
  exact mul_ne_zero (zpow_ne_zero d ht) (u.isUnit.map (algebraMap O K)).ne_zero

/-- If `t ∈ 𝔪` and `d > 0`, an element with leading term `t ^ d` is the image of an element of
`𝔪`. -/
theorem exists_mem_maximalIdeal (htm : t ∈ maximalIdeal O) (hd : 0 < d)
    (hx : HasLeadingZPow t d x) : ∃ a ∈ maximalIdeal O, algebraMap O K a = x := by
  obtain ⟨u, -, rfl⟩ := hx
  lift d to ℕ using hd.le
  exact ⟨t ^ d * u, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ htm d (by exact_mod_cast hd)),
    by simp⟩

/-- Let `t ∈ 𝔪` have nonzero image in `K`. An element with leading term `t ^ d` is the image of an
element of `O` if and only if `d ≥ 0`. -/
theorem exists_algebraMap_eq_iff (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O)
    (hx : HasLeadingZPow t d x) : (∃ a : O, algebraMap O K a = x) ↔ 0 ≤ d := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun hd => ?_⟩
  · by_contra! hd
    obtain ⟨c, hc, hcx⟩ := hx.inv.exists_mem_maximalIdeal htm (neg_pos.mpr hd)
    exact (algebraMap O K).map_ne_one_of_mem_maximalIdeal (Ideal.mul_mem_left _ a hc)
      (by rw [map_mul, ha, hcx, mul_inv_cancel₀ (hx.ne_zero ht)])
  · obtain ⟨u, -, rfl⟩ := hx
    lift d to ℕ using hd
    exact ⟨t ^ d * u, by simp⟩

/-- Let `t ∈ 𝔪` have nonzero image in `K`. An element with leading term `t ^ d` is the image of an
element of `𝔪` if and only if `d > 0`. -/
theorem exists_mem_maximalIdeal_iff (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O)
    (hx : HasLeadingZPow t d x) :
    (∃ a ∈ maximalIdeal O, algebraMap O K a = x) ↔ 0 < d := by
  refine ⟨fun ⟨a, ham, ha⟩ => ?_, fun hd => hx.exists_mem_maximalIdeal htm hd⟩
  by_contra! hd
  obtain ⟨c, hcx⟩ := (hx.inv.exists_algebraMap_eq_iff ht htm).mpr (neg_nonneg.mpr hd)
  exact (algebraMap O K).map_ne_one_of_mem_maximalIdeal (Ideal.mul_mem_right c _ ham)
    (by rw [map_mul, ha, hcx, mul_inv_cancel₀ (hx.ne_zero ht)])

/-- For `t ∈ 𝔪` with nonzero image in `K`, the exponent of a leading term is unique. -/
theorem unique (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O)
    (hd : HasLeadingZPow t d x) (he : HasLeadingZPow t e x) : d = e := by
  wlog hde : e < d generalizing d e
  · rcases (not_lt.mp hde).eq_or_lt with h | h
    · exact h
    · exact (this he hd h).symm
  obtain ⟨a, ha, hax⟩ := (hd.div ht he).exists_mem_maximalIdeal htm (sub_pos.mpr hde)
  exact absurd (hax.trans (div_self (hd.ne_zero ht)))
    ((algebraMap O K).map_ne_one_of_mem_maximalIdeal ha)

/-- Let `t ∈ 𝔪` have nonzero image in `K`. Adding an element with a leading term of larger exponent
does not change the leading term. -/
theorem add_of_lt (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O) (hde : d < e)
    (hx : HasLeadingZPow t d x) (hy : HasLeadingZPow t e y) : HasLeadingZPow t d (x + y) := by
  obtain ⟨a, ha, hax⟩ := (hy.div ht hx).exists_mem_maximalIdeal htm (sub_pos.mpr hde)
  have h : HasLeadingZPow t 0 (1 + y / x) :=
    hasLeadingZPow_zero_iff.mpr ⟨1 + a, by simpa using ha, by rw [map_add, map_one, hax]⟩
  have hx0 := hx.ne_zero ht
  rw [show x + y = x * (1 + y / x) by rw [mul_add, mul_one, mul_div_cancel₀ _ hx0]]
  simpa using hx.mul ht h

end HasLeadingZPow

end TauCeti
