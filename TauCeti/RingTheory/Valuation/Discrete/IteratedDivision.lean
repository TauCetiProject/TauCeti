/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Blowup chains in valuation rings

Suppose each subring `R n` of a DVR `V` contains the inverses of its elements that are units
in `V`. Suppose also that at each step some nonzero nonunit in `R n` divides every nonunit
of `V` in `R n` with quotient in `R (n + 1)`. If every element of `V` is a quotient of two
elements of `R 0` with nonzero denominator, then `⨆ n, R n = V`
(`ValuationSubring.iSup_eq_toSubring_of_exists_div_mem_succ`).

## References

* J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, proof of Lemma 2.45.
-/

public section

namespace ValuationSubring

section IteratedDivision

open IsDiscreteValuationRing

variable {K : Type*} [Field K]

/-- A subring contains inverses of all its elements that are units in `V`. -/
abbrev ClosedUnderUnitInverses (V : ValuationSubring K) {R : Subring K}
    (h : R ≤ V.toSubring) : Prop :=
  ∀ x (hx : x ∈ R), IsUnit (⟨x, h hx⟩ : V) → x⁻¹ ∈ R

/-- Some nonzero `t ∈ R` that is a nonunit of `V` divides every nonunit of `V` in `R` with
quotient in `S`. -/
abbrev HasDivisionStep (V : ValuationSubring K) {R : Subring K} (h : R ≤ V.toSubring)
    (S : Subring K) : Prop :=
  ∃ (t : K) (ht : t ∈ R), t ≠ 0 ∧ ¬ IsUnit (⟨t, h ht⟩ : V) ∧
    ∀ b (hb : b ∈ R), ¬ IsUnit (⟨b, h hb⟩ : V) → b / t ∈ S

/-- Valuation-order reduction step along a blowup chain in a DVR `V`. -/
private theorem div_mem_of_addVal_eq (V : ValuationSubring K) [IsDiscreteValuationRing V]
    (R : ℕ → Subring K) (hle : ∀ n, R n ≤ V.toSubring)
    (hlocal : ∀ n, V.ClosedUnderUnitInverses (hle n))
    (hstep : ∀ n, V.HasDivisionStep (hle n) (R (n + 1))) :
    ∀ k : ℕ, ∀ n, ∀ a ∈ R n, ∀ b (hb : b ∈ R n), b ≠ 0 → a / b ∈ V →
      addVal V ⟨b, hle n hb⟩ = (k : ℕ∞) → ∃ m, a / b ∈ R m := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n a ha b hb hb0 hab hk
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨n, div_eq_mul_inv a b ▸ (R n).mul_mem ha (hlocal n b hb (addVal_eq_zero_iff.mp hk))⟩
    · have hb_nu : ¬ IsUnit (⟨b, hle n hb⟩ : V) := by
        rw [← addVal_eq_zero_iff, hk]; exact Nat.cast_ne_zero.mpr hk0
      have hmul_a : (⟨a, hle n ha⟩ : V) = (⟨a / b, hab⟩ : V) * (⟨b, hle n hb⟩ : V) :=
        Subtype.ext (div_mul_cancel₀ a hb0).symm
      have ha_nu : ¬ IsUnit (⟨a, hle n ha⟩ : V) :=
        fun ha_u ↦ hb_nu <| isUnit_of_mul_isUnit_right (hmul_a ▸ ha_u)
      obtain ⟨t, ht, ht0, ht_nu, hdiv⟩ := hstep n
      have hbt : b / t ∈ R (n + 1) := hdiv b hb hb_nu
      have hat : a / t ∈ R (n + 1) := hdiv a ha ha_nu
      have ht_ne : (⟨t, hle n ht⟩ : V) ≠ 0 := fun h ↦ ht0 (congrArg Subtype.val h)
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp ht_ne)
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ ht_nu <|
        addVal_eq_zero_iff.mp (by rw [← hd, hd0, Nat.cast_zero])
      have hadd := congrArg (addVal V)
        (Subtype.ext (div_mul_cancel₀ b ht0).symm : (⟨b, hle n hb⟩ : V) =
          ⟨b / t, hle (n + 1) hbt⟩ * ⟨t, hle n ht⟩)
      rw [addVal_mul, hk, ← hd] at hadd
      have hbt_ne : addVal V ⟨b / t, hle (n + 1) hbt⟩ ≠ ⊤ :=
        fun htop ↦ ENat.natCast_ne_top k (by rwa [htop, top_add] at hadd)
      obtain ⟨m', hm'⟩ := ENat.ne_top_iff_exists.mp hbt_ne
      rw [← hm', ← Nat.cast_add, Nat.cast_inj] at hadd
      simpa [div_div_div_cancel_right₀ ht0 a b] using ih m' (by omega) (n + 1) (a / t) hat (b / t)
        hbt (div_ne_zero hb0 ht0) ((div_div_div_cancel_right₀ ht0 a b).symm ▸ hab) hm'.symm

/-- **Blowup chain exhaustion.** Suppose each `R n` contains the inverse of every element
of `R n` that is a unit in the DVR `V`. Suppose also that some nonzero `t ∈ R n` is a nonunit
of `V` and satisfies `b / t ∈ R (n + 1)` for every `b ∈ R n` that is a nonunit of `V`, at each
stage `n`. Then `⨆ n, R n = V` if every element of `V` is a quotient of two elements of `R 0`
with nonzero denominator. -/
theorem iSup_eq_toSubring_of_exists_div_mem_succ (V : ValuationSubring K)
    [IsDiscreteValuationRing V]
    (R : ℕ → Subring K) (hle : ∀ n, R n ≤ V.toSubring)
    (hfrac : ∀ x ∈ V, ∃ a ∈ R 0, ∃ b ∈ R 0, b ≠ 0 ∧ x = a / b)
    (hlocal : ∀ n, V.ClosedUnderUnitInverses (hle n))
    (hstep : ∀ n, V.HasDivisionStep (hle n) (R (n + 1))) :
    ⨆ n, R n = V.toSubring := by
  refine le_antisymm (iSup_le hle) fun x hx ↦ ?_
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
  have hb_ne : (⟨b, hle 0 hb⟩ : V) ≠ 0 := fun h ↦ hb0 (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp hb_ne)
  obtain ⟨m, hm⟩ := div_mem_of_addVal_eq V R hle hlocal hstep k 0 a ha b hb hb0 hx hk.symm
  exact (le_iSup R m) hm

end IteratedDivision

end ValuationSubring
