/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic
import Mathlib.Tactic.LinearCombination

/-!
# Higher group homology of `ℤ[1/m]`

For a nonzero integer `m`, the additive group of `ℤ[1/m]` is the increasing union of the
infinite cyclic subgroups `m⁻ʳ ℤ`. Thus `TauCeti.isZero_groupHomology_of_directed_zpowers`
applies to every representation of this group, not just the trivial representation.

## Main results

* `TauCeti.isZero_groupHomology_localizationAway`: `Hₙ(ℤ[1/m], A) = 0` for `n ≥ 2` and every
  representation `A` over a commutative ring.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter V, Proposition 5.3.
-/

public section

open CategoryTheory Limits IsLocalization.Away

universe u

namespace TauCeti

variable {m : ℤ} {L : Type u} [CommRing L] [Algebra ℤ L] [IsLocalization.Away m L]

variable (L m) in
/-- The generator `m⁻ʳ` of the subgroup `m⁻ʳ ℤ` of `ℤ[1/m]`, in multiplicative notation. -/
private noncomputable abbrev invPowGen (r : ℕ) : Multiplicative L :=
  Multiplicative.ofAdd (invSelf (S := L) m ^ r)

/-- The `a`-th power of the generator `m⁻ʳ` is `a m⁻ʳ`, in additive notation. -/
private theorem toAdd_invPowGen_zpow (r : ℕ) (a : ℤ) :
    (invPowGen m L r ^ a).toAdd = algebraMap ℤ L a * invSelf (S := L) m ^ r := by
  rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, eq_intCast]

private theorem invPowGen_mem_zpowers_succ (r : ℕ) :
    invPowGen m L r ∈ Subgroup.zpowers (invPowGen m L (r + 1)) := by
  refine Subgroup.mem_zpowers_iff.2 ⟨m, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_invPowGen_zpow, toAdd_ofAdd]
  linear_combination invSelf (S := L) m ^ r * mul_invSelf (S := L) m

private theorem directed_zpowers_invPowGen :
    Directed (· ≤ ·) fun r ↦ Subgroup.zpowers (invPowGen m L r) :=
  Monotone.directed_le <| monotone_nat_of_le_succ fun r ↦
    Subgroup.zpowers_le.2 (invPowGen_mem_zpowers_succ r)

private theorem iSup_zpowers_invPowGen : ⨆ r, Subgroup.zpowers (invPowGen m L r) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ (Subgroup.mem_iSup_of_directed directed_zpowers_invPowGen).2 ?_
  -- every element of `ℤ[1/m]` is `a / mʳ` for some integer `a` and some `r`
  obtain ⟨r, a, h⟩ := surj m y.toAdd
  refine ⟨r, Subgroup.mem_zpowers_iff.2 ⟨a, Multiplicative.toAdd.injective ?_⟩⟩
  have hr : (algebraMap ℤ L m * invSelf (S := L) m) ^ r = 1 := by
    rw [mul_invSelf, one_pow]
  rw [toAdd_invPowGen_zpow]
  linear_combination -(invSelf (S := L) m ^ r) * h + y.toAdd * hr

private theorem not_isOfFinOrder_invPowGen (hm : m ≠ 0) (r : ℕ) :
    ¬IsOfFinOrder (invPowGen m L r) := by
  intro h
  obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
  replace hn1 := congrArg Multiplicative.toAdd hn1
  rw [toAdd_invPowGen_zpow, toAdd_one] at hn1
  -- clearing the denominator `mʳ`, the integer `n` vanishes in `ℤ[1/m]`
  have hr : (algebraMap ℤ L m * invSelf (S := L) m) ^ r = 1 := by
    rw [mul_invSelf, one_pow]
  have hn0 : algebraMap ℤ L n = 0 := by
    linear_combination algebraMap ℤ L m ^ r * hn1 - algebraMap ℤ L n * hr
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers m) _ n).1 hn0
  exact hn ((mul_eq_zero.1 hc).resolve_left (pow_ne_zero _ hm))

/-- **The homology of `ℤ[1/m]` in degrees at least two.** For a nonzero integer `m`, the
additive group of a localization `L = ℤ[1/m]` has vanishing homology in degrees `n ≥ 2` with
coefficients in any representation `A`. -/
theorem isZero_groupHomology_localizationAway {k : Type u} [CommRing k]
    {A : Rep k (Multiplicative L)} (hm : m ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    IsZero (groupHomology A n) :=
  isZero_groupHomology_of_directed_zpowers (A := A) (not_isOfFinOrder_invPowGen hm)
    directed_zpowers_invPowGen iSup_zpowers_invPowGen hn

end TauCeti
