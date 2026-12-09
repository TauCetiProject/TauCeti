/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The characteristic of the residue field of a valuation subring

The residue field of a valuation subring `O` of a field `K` has the characteristic of `K` exactly
when `O` contains the prime subfield of `K`. Since a valuation subring containing a subfield
contains every element algebraic over it, this happens exactly when `O` contains the constant
field `algebraicClosure (⊥ : Subfield K) K` of `K`. For instance the `p`-adic valuation ring
`ℤ_(p)` of `ℚ` has residue field `𝔽_p`, of characteristic `p ≠ 0`, and indeed it does not contain
`1 / p`.

## Main results

* `ValuationSubring.ringChar_residueField_eq_iff_bot_subset`: the residue field of `O` has the
  characteristic of `K` exactly when `O` contains the prime subfield of `K`.
* `ValuationSubring.ringChar_residueField_eq_iff_algebraicClosure_subset`: equivalently, when `O`
  contains the constant field of `K`.
* `ValuationSubring.valuation_natCast_eq_one_iff`: a natural number has valuation `1` at `O`
  exactly when the residue characteristic does not divide it.
* `ValuationSubring.ringChar_residueField_comap`: pulling a valuation subring back along a field
  isomorphism does not change the characteristic of its residue field.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307), §1.
-/

public section

open IsLocalRing

namespace ValuationSubring

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The residue field of a valuation subring `O` of `K` has the characteristic of `K` exactly
when `O` contains the prime subfield of `K`. -/
theorem ringChar_residueField_eq_iff_bot_subset :
    ringChar (ResidueField O) = ringChar K ↔ ((⊥ : Subfield K) : Set K) ⊆ O := by
  constructor
  · intro h x hx
    -- A natural number that is nonzero in `K` is a unit of `O`.
    have hnat : ∀ n : ℕ, (n : K) ≠ 0 → (n : K)⁻¹ ∈ O := fun n hn ↦ by
      rw [ne_eq, ringChar.spec, ← h, ← isUnit_natCast_iff_not_dvd,
        O.valuation_eq_one_iff] at hn
      rw [← O.valuation_le_one_iff, map_inv₀, ← map_natCast O.subtype, coe_subtype, hn, inv_one]
    -- An element of the prime subfield is a quotient of two integers.
    rw [SetLike.mem_coe, ← Subfield.closure_empty, Subfield.mem_closure_iff,
      Subring.closure_empty] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := Subring.mem_bot.1 hy
    obtain ⟨b, rfl⟩ := Subring.mem_bot.1 hz
    rw [div_eq_mul_inv]
    refine O.mul_mem _ _ (intCast_mem O a) ?_
    rcases eq_or_ne (b : K) 0 with hb | hb
    · rw [hb, inv_zero]
      exact O.zero_mem
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b <;> push_cast at hb ⊢
    · exact hnat n hb
    · rw [inv_neg]
      exact O.neg_mem _ (hnat n (neg_ne_zero.mp hb))
  · intro h
    refine Nat.dvd_antisymm (ringChar.dvd ?_) ?_
    · -- The characteristic of `K` vanishes in `O`, hence in the residue field.
      have hzero : ((ringChar K : ℕ) : O) = 0 :=
        Subtype.ext (by push_cast; exact CharP.cast_eq_zero K _)
      rw [← map_natCast (residue O), hzero, map_zero]
    · -- The residue characteristic is a nonunit of `O`, so it vanishes in `K`.
      by_contra hdvd
      rw [← ringChar.spec] at hdvd
      have hmem : ((ringChar (ResidueField O) : K))⁻¹ ∈ O := h (Subfield.inv_mem _ (by simp))
      refine (mem_maximalIdeal _).1 (natCast_ringChar_mem_maximalIdeal O)
        (.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_))
      push_cast
      exact mul_inv_cancel₀ hdvd

/-- The residue field of a valuation subring `O` of `K` has the characteristic of `K` exactly
when `O` contains the constant field of `K`, the elements algebraic over the prime subfield. -/
theorem ringChar_residueField_eq_iff_algebraicClosure_subset :
    ringChar (ResidueField O) = ringChar K ↔
      (algebraicClosure (⊥ : Subfield K) K : Set K) ⊆ O := by
  rw [ringChar_residueField_eq_iff_bot_subset]
  refine ⟨fun h x hx ↦ O.mem_of_isAlgebraic (fun c ↦ h c.property) (mem_algebraicClosure_iff.1 hx),
    fun h x hx ↦ h ?_⟩
  exact (algebraicClosure (⊥ : Subfield K) K).algebraMap_mem ⟨x, hx⟩

/-- The residue fields of `O.comap e` and of `O` have the same characteristic, for a field
isomorphism `e : K ≃+* L` and a valuation subring `O` of `L`. -/
theorem ringChar_residueField_comap {L : Type*} [Field L] (e : K ≃+* L) (O : ValuationSubring L) :
    ringChar (ResidueField (O.comap (e : K →+* L))) = ringChar (ResidueField O) :=
  letI := (ResidueField.mapEquiv (e.valuationSubringComap O)).toRingHom.toAlgebra
  Algebra.ringChar_eq _ _

/-- **Natural numbers prime to the residue characteristic.** A natural number `n` has valuation
`1` at a valuation subring `O` exactly when the characteristic of the residue field of `O` does
not divide `n`. -/
theorem valuation_natCast_eq_one_iff {n : ℕ} :
    O.valuation n = 1 ↔ ¬ ringChar (ResidueField O) ∣ n := by
  rw [← isUnit_natCast_iff_not_dvd, O.valuation_eq_one_iff, ← map_natCast O.subtype, coe_subtype]

end ValuationSubring
