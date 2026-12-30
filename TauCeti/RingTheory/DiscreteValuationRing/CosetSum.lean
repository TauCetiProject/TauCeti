/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.AbsoluteValue
public import TauCeti.Topology.Algebra.InfiniteSum.QuotientGroup

/-!
# Scaling sums over the cosets of a discrete valuation ring

Let `O` be a valuation subring of a field `K` that is a discrete valuation ring with finite residue
field of `q` elements. If `K` is complete, hence a local field, then multiplication by `a ∈ Kˣ`
scales a Haar measure of `K` by the normalized absolute value `|a|`, with `|ϖ| = q⁻¹` for a
uniformizer `ϖ` (`ValuationSubring.ennAbs`). This file proves the discrete form of this statement,
for sums over `K ⧸ O` instead of integrals. It needs neither completeness nor a topology on `K`.

## Main results

* `ValuationSubring.tsum_quotient_out_eq_ennAbs_mul`: `∑ f(x) = |a| ∑ f(a x)`, the sums over
  `x ∈ K ⧸ O`, for functions such that both sides make sense.
-/

public section

open scoped ENNReal

open IsLocalRing

namespace ValuationSubring

variable {K : Type*} [Field K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [Finite (ResidueField O)]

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
    rw [Valuation.mem_leAddSubgroup_iff, ← hv, O.valuation_le_iff, AddSubgroup.mem_map]
    -- `AddAut.mulLeft` sends `y` to `a * y` by definition
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, (mul_comm _ _).trans h⟩,
      fun ⟨y, h⟩ ↦ ⟨y, y.property, (mul_comm _ _).trans h⟩⟩
  have hle : M.map (AddAut.mulLeft (Units.mk0 (a : K) ha')).toAddMonoidHom ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    exact O.mul_mem _ _ a.property hx
  have h1 := AddSubgroup.tsum_quotient_out_comp_addEquiv M
    (AddAut.mulLeft (Units.mk0 (a : K) ha')) (f := f) fun x y hy ↦
      hf x _ (O.mul_mem _ _ a.property hy)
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
