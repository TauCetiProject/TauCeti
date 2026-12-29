/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.WithZero
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.RingTheory.Valuation.ValuationSubring
public import TauCeti.Topology.Algebra.InfiniteSum.QuotientGroup
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.LocalRing.Card

/-!
# Scaling sums over the cosets of a discrete valuation ring

Let `O` be a valuation subring of a field `K` that is a discrete valuation ring with finite residue
field of `q` elements. Multiplication by `a ∈ Kˣ` scales a Haar measure of `K` by the normalized
absolute value `|a|`, with `|ϖ| = q⁻¹` for a uniformizer `ϖ`. This file proves the discrete form of
this statement, for sums over `K ⧸ O` instead of integrals. No topology on `K` is needed.

## Main definitions

* `ValuationSubring.ennAbs`: the normalized absolute value of `K`, with values in `ℝ≥0∞`.

## Main results

* `ValuationSubring.tsum_quotient_out_eq_ennAbs_mul`: `∑ f(x) = |a| ∑ f(a x)`, the sums over
  `x ∈ K ⧸ O`, for functions such that both sides make sense.
-/

public section

open scoped ENNReal

open IsLocalRing

namespace ValuationSubring

/-- For a uniformizer `ϖ` of `O`, the index of `{z | v z ≤ v (ϖ ^ k)}` in `O` is `q ^ k`, where
`q = Nat.card (IsLocalRing.ResidueField O)`. -/
theorem relIndex_leAddSubgroup_pow {K : Type*} [Field K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) :
    (O.valuation.leAddSubgroup (O.valuation ((ϖ : K) ^ k))).relIndex O.toSubring.toAddSubgroup =
      Nat.card (ResidueField O) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, relIndex_leAddSubgroup_mul O (by simpa using pow_le_one (O.valuation_le_one ϖ) k)
      (O.valuation_le_one ϖ) (by simpa using hϖ.ne_zero), ih, pow_succ,
      relIndex_leAddSubgroup_eq_card_residueField O]
    · exact (O.valuation_lt_one_iff ϖ).1 hϖ.not_isUnit
    · intro x hx
      have hxO : x ∈ O := (O.valuation_le_one_iff x).1 hx.le
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
        (hϖ.maximalIdeal_eq ▸ (O.valuation_lt_one_iff ⟨x, hxO⟩).2 hx)
      have hy' : (y : K) * ϖ = x := congrArg Subtype.val hy
      rw [← hy', map_mul]
      exact mul_le_of_le_one_left' (O.valuation_le_one y)

variable {K : Type*} [Field K] (O : ValuationSubring K) [IsDiscreteValuationRing O]
  [Finite (ResidueField O)]

/-- The normalized absolute value of `K` for a valuation subring `O` that is a discrete valuation
ring with finite residue field of `q` elements, with values in `ℝ≥0∞`: a uniformizer has absolute
value `q⁻¹`. The values lie in `ℝ≥0∞` because it is used to compare sums there. -/
noncomputable def ennAbs : K →*₀ ℝ≥0∞ :=
  ENNReal.ofNNRealHom.toMonoidWithZeroHom.comp <|
    (WithZeroMulInt.toNNReal (e := Nat.card (ResidueField O))
      (Nat.cast_ne_zero.2 Nat.card_pos.ne')).comp
      ((IsDiscreteValuationRing.maximalIdeal O).valuation K : K →*₀ _)

variable {O}

/-- The absolute value of an element is finite. -/
theorem ennAbs_ne_top (x : K) : O.ennAbs x ≠ ∞ := ENNReal.coe_ne_top

/-- An element and its negative have the same absolute value. -/
@[simp]
theorem ennAbs_neg (x : K) : O.ennAbs (-x) = O.ennAbs x := by
  simp only [ennAbs, MonoidWithZeroHom.comp_apply]
  congr 2
  exact Valuation.map_neg _ _

/-- The absolute value of the `k`-th power of a uniformizer is `q ^ (-k)`. -/
theorem ennAbs_zpow {ϖ : O} (hϖ : Irreducible ϖ) (k : ℤ) :
    O.ennAbs ((ϖ : K) ^ k) = (Nat.card (ResidueField O) : ℝ≥0∞) ^ (-k) := by
  have h := TauCeti.IsDiscreteValuationRing.valuation_algebraMap_zpow_of_irreducible K hϖ k
  have hq : (Nat.card (ResidueField O) : NNReal) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : O.ennAbs ((ϖ : K) ^ k) =
      ((WithZeroMulInt.toNNReal hq (WithZero.exp (-k)) : NNReal) : ℝ≥0∞) :=
    congrArg (fun x ↦ ((WithZeroMulInt.toNNReal hq x : NNReal) : ℝ≥0∞)) h
  rw [this, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
    ENNReal.coe_zpow hq, ENNReal.coe_natCast]

/-- The units of `O` have absolute value one. -/
theorem ennAbs_eq_one_of_isUnit {u : O} (hu : IsUnit u) : O.ennAbs (u : K) = 1 := by
  have h : (IsDiscreteValuationRing.maximalIdeal O).valuation K (algebraMap O K u) = 1 :=
    (TauCeti.IsDiscreteValuationRing.integers_valuation_maximalIdeal
      K).isUnit_iff_valuation_eq_one.1 hu
  have : O.ennAbs (u : K) = O.ennAbs 1 := by
    simp only [ennAbs, MonoidWithZeroHom.comp_apply]
    congr 2
    exact h.trans (map_one _).symm
  rw [this, map_one]

/-- Scaling a sum over `K ⧸ O` by an element of `O`: the representatives of the cosets of `a O`
refine those of `O`, with index `|a|⁻¹`. -/
private theorem tsum_quotient_out_eq_ennAbs_mul_of_mem {f : K → ℝ≥0∞}
    (hf : ∀ x, ∀ y ∈ O, f (x + y) = f x) {a : O} (ha : a ≠ 0) :
    ∑' q : K ⧸ O.toSubring.toAddSubgroup, f q.out =
      O.ennAbs a * ∑' q : K ⧸ O.toSubring.toAddSubgroup, f (a * q.out) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  set a : O := u * ϖ ^ k
  have ha' : (a : K) ≠ 0 := by simpa using ha
  set M := O.toSubring.toAddSubgroup
  have hmap : M.map (AddAut.mulLeft (Units.mk0 (a : K) ha')).toAddMonoidHom =
      O.valuation.leAddSubgroup (O.valuation ((ϖ : K) ^ k)) := by
    have hv : O.valuation (a : K) = O.valuation ((ϖ : K) ^ k) := by
      simp [a, (O.valuation_eq_one_iff _).1 u.isUnit]
    ext x
    rw [Valuation.mem_leAddSubgroup_iff, ← hv]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (map_mul O.valuation (a : K) y).trans_le
        (mul_le_of_le_one_right' ((O.valuation_le_one_iff y).2 hy))
    · refine fun hx ↦ ⟨(a : K)⁻¹ * x, (O.valuation_le_one_iff _).1 ?_, mul_inv_cancel_left₀ ha' x⟩
      rwa [map_mul, map_inv₀, inv_mul_le_one₀ (by simpa [pos_iff_ne_zero] using ha)]
  have hle : M.map (AddAut.mulLeft (Units.mk0 (a : K) ha')).toAddMonoidHom ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    exact O.mul_mem _ _ a.property hx
  have h1 := AddSubgroup.tsum_quotient_out_comp_addEquiv (AddAut.mulLeft (Units.mk0 (a : K) ha')) M
    (f := f) fun x y hy ↦ hf x _ (O.mul_mem _ _ a.property hy)
  have h2 := AddSubgroup.tsum_quotient_out_of_le hle (f := f) hf
  have h3 : (ENat.card (M ⧸ (M.map
      (AddAut.mulLeft (Units.mk0 (a : K) ha')).toAddMonoidHom).addSubgroupOf M) : ℝ≥0∞) =
        (Nat.card (ResidueField O) : ℝ≥0∞) ^ k := by
    have h : Nat.card (M ⧸ (M.map
        (AddAut.mulLeft (Units.mk0 (a : K) ha')).toAddMonoidHom).addSubgroupOf M) =
          Nat.card (ResidueField O) ^ k := by
      rw [hmap]
      exact O.relIndex_leAddSubgroup_pow hϖ k
    have := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ Nat.card_pos.ne'))
    rw [← Nat.cast_pow, ← h, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
  have h4 : O.ennAbs (a : K) = ((Nat.card (ResidueField O) : ℝ≥0∞) ^ k)⁻¹ := by
    rw [Subring.coe_mul, map_mul, ennAbs_eq_one_of_isUnit u.isUnit, one_mul, Subring.coe_pow,
      ← zpow_natCast, ennAbs_zpow hϖ, ENNReal.zpow_neg, zpow_natCast]
  rw [h3] at h2
  have h5 : ∑' q : K ⧸ M, f (a * q.out) = _ := h1.trans h2
  rw [h5, h4, ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
  · exact pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

/-- **Scaling a sum over `K ⧸ O`.** If both `f` and `x ↦ f (a * x)` are invariant under translation
by `O`, then the sum of `f` over `K ⧸ O` is `|a|` times the sum of `x ↦ f (a * x)`. -/
theorem tsum_quotient_out_eq_ennAbs_mul {a : K} (ha : a ≠ 0) {f : K → ℝ≥0∞}
    (hf : ∀ x, ∀ y ∈ O, f (x + y) = f x) (hfa : ∀ x, ∀ y ∈ O, f (a * (x + y)) = f (a * x)) :
    ∑' q : K ⧸ O.toSubring.toAddSubgroup, f q.out =
      O.ennAbs a * ∑' q : K ⧸ O.toSubring.toAddSubgroup, f (a * q.out) := by
  obtain h | h := O.mem_or_inv_mem a
  · exact tsum_quotient_out_eq_ennAbs_mul_of_mem hf (a := ⟨a, h⟩)
      (by simpa [Subtype.ext_iff] using ha)
  · have := tsum_quotient_out_eq_ennAbs_mul_of_mem (f := fun x ↦ f (a * x)) hfa (a := ⟨a⁻¹, h⟩)
      (by simpa [Subtype.ext_iff] using ha)
    simp only [mul_inv_cancel_left₀ ha] at this
    rw [this, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]

end ValuationSubring
