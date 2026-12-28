/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuationSubring.ResidueFieldMap

/-!
# The characteristic of the residue field of a valuation subring

The residue field of a valuation subring `O` of a field `K` has the characteristic of `K` exactly
when `O` contains the prime subfield of `K`. Since a valuation subring containing a subfield
contains every element algebraic over it, this happens exactly when `O` contains the constant
field `algebraicClosure (⊥ : Subfield K) K` of `K`. For instance the `p`-adic valuation ring
`ℤ_(p)` of `ℚ` has residue field `𝔽_p`, of characteristic `p ≠ 0`, and indeed it does not contain
`1 / p`. In positive characteristic, on the other hand, the residue characteristic is always that
of `K`.

The residue of an element of the prime subfield lies in the prime subfield of the residue field.
Hence a valuation subring of a prime field, such as `ℚ`, has a residue field algebraic over its
prime subfield.

Refining a valuation keeps a positive residue characteristic: if `O ⊆ B` and the residue field of
`B` has characteristic `q > 0`, then so does that of `O`. For the composite valuation on
`ℚ_p((t))` the coarse `t`-adic valuation has residue characteristic `0` while the fine one has
residue characteristic `p`, so residue characteristic `0` does not persist.

## Main results

* `ValuationSubring.ringChar_residueField_eq_iff_bot_subset`: the residue field of `O` has the
  characteristic of `K` exactly when `O` contains the prime subfield of `K`.
* `ValuationSubring.ringChar_residueField_eq_iff_algebraicClosure_subset`: equivalently, when `O`
  contains the constant field of `K`.
* `ValuationSubring.valuation_natCast_eq_one_iff`: a natural number has valuation `1` at `O`
  exactly when the residue characteristic does not divide it.
* `ValuationSubring.valuation_natCast_lt_one`: the residue characteristic has valuation less
  than `1`.
* `Valuation.map_natCast_eq_one_of_natCast_ne_zero_residueField`,
  `Valuation.natCast_ne_zero_of_natCast_ne_zero_residueField`: a natural number that is nonzero in
  the residue field of a valuation has valuation `1`, so it is nonzero in the field.
* `Valuation.eq_zero_of_intCast_lt_one`: if the residue characteristic is `0`, then no nonzero
  integer has valuation less than `1`.
* `ValuationSubring.ringChar_residueField_eq_iff_valuation_lt_one`: a prime is the residue
  characteristic exactly when its valuation is less than `1`.
* `ValuationSubring.exists_valuation_sub_intCast_lt_one_of_pow_eq_self`: in residue characteristic
  `q`, an element `x` with `x ^ q = x` is congruent to an integer modulo the maximal ideal.
* `ValuationSubring.ringChar_residueField_of_ringChar_ne_zero`: in positive characteristic the
  residue field always has the characteristic of the field.
* `ValuationSubring.residue_mem_bot`: the residue of an element of the prime subfield lies in the
  prime subfield of the residue field.
* `ValuationSubring.isAlgebraic_residueField_of_subsingleton`: the residue field of a valuation
  subring of a prime field is algebraic over its prime subfield.
* `ValuationSubring.ringChar_residueField_comap`: pulling a valuation subring back along a
  homomorphism of fields does not change the characteristic of its residue field.
* `ValuationSubring.ringChar_residueField_eq_of_le`,
  `ValuationSubring.ringExpChar_residueField_eq_of_le`: a coarsening with residue characteristic
  `q > 0` forces residue characteristic `q`.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307), §1.
* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), §2.6.2, for residue characteristics along a chain of coarsenings.
-/

public section

open IsLocalRing

namespace Valuation

/-- A natural number that is nonzero in the residue field of a valuation has valuation `1`. -/
theorem map_natCast_eq_one_of_natCast_ne_zero_residueField {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {n : ℕ}
    (hn : (n : ResidueField v.valuationSubring) ≠ 0) : v n = 1 := by
  rw [← map_natCast (residue v.valuationSubring), residue_ne_zero_iff_isUnit] at hn
  simpa using (integer.integers v).one_of_isUnit hn

/-- A natural number that is nonzero in the residue field of a valuation on a field `K` is nonzero
in `K`. -/
theorem natCast_ne_zero_of_natCast_ne_zero_residueField {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {n : ℕ}
    (hn : (n : ResidueField v.valuationSubring) ≠ 0) : (n : K) ≠ 0 :=
  v.ne_zero_iff.mp
    ((v.map_natCast_eq_one_of_natCast_ne_zero_residueField hn).symm ▸ one_ne_zero)

/-- If the residue field of a valuation has characteristic zero, then no nonzero integer is in
the maximal ideal. -/
theorem eq_zero_of_intCast_lt_one {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [CharZero (ResidueField v.valuationSubring)] {n : ℤ}
    (h : v (n : K) < 1) : n = 0 := by
  have hval : v ((n : v.valuationSubring) : K) < 1 := by simpa using h
  have h0 : residue v.valuationSubring n = 0 :=
    (residue_eq_zero_iff _).2 (v.mem_maximalIdeal_iff.2 hval)
  rwa [map_intCast, Int.cast_eq_zero] at h0

end Valuation

namespace ValuationSubring

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- **Natural numbers prime to the residue characteristic.** A natural number `n` has valuation
`1` at a valuation subring `O` exactly when the characteristic of the residue field of `O` does
not divide `n`. -/
theorem valuation_natCast_eq_one_iff {n : ℕ} :
    O.valuation n = 1 ↔ ¬ ringChar (ResidueField O) ∣ n := by
  rw [← isUnit_natCast_iff_not_dvd, O.valuation_eq_one_iff, ← map_natCast O.subtype, coe_subtype]

/-- If the residue field has characteristic `p`, then `p` has valuation less than `1`. -/
theorem valuation_natCast_lt_one (p : ℕ) [CharP (ResidueField O) p] : O.valuation (p : K) < 1 := by
  have : (p : O) ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  simpa using (O.valuation_lt_one_iff _).1 this

/-- A prime `q` is the characteristic of the residue field of a valuation subring `O` exactly when
its valuation is less than `1`, that is when `q` lies in the maximal ideal of `O`. -/
theorem ringChar_residueField_eq_iff_valuation_lt_one {q : ℕ} (hq : q.Prime) :
    ringChar (ResidueField O) = q ↔ O.valuation q < 1 := by
  rw [ringChar.eq_iff, charP_residueField_iff hq, O.valuation_lt_one_iff, SubringClass.coe_natCast]

/-- **Fixed points of `x ↦ x ^ q` are congruent to integers.** If the prime `q` lies in the maximal
ideal of a valuation subring `O`, every `x` with `x ^ q = x` is congruent to an integer modulo the
maximal ideal. -/
theorem exists_valuation_sub_intCast_lt_one_of_pow_eq_self {q : ℕ} (hq : q.Prime)
    (hqO : O.valuation q < 1) {x : K} (hxq : x ^ q = x) :
    ∃ n : ℤ, O.valuation (x - n) < 1 := by
  have : Fact q.Prime := ⟨hq⟩
  -- `x` is integral over `ℤ`, so it lies in `O`
  have hx : x ∈ O := O.mem_of_isIntegral_int (TauCeti.isIntegral_of_pow_eq_self hq.one_lt.ne' hxq)
  have : CharP (ResidueField O) q :=
    ringChar.eq_iff.1 ((O.ringChar_residueField_eq_iff_valuation_lt_one hq).2 hqO)
  -- the residue of `x` is fixed by the Frobenius map, so it lies in the prime field
  have ha : residue O ⟨x, hx⟩ ^ q = residue O ⟨x, hx⟩ := by
    rw [← map_pow]
    exact congrArg (residue O) (Subtype.ext hxq)
  obtain ⟨n, hn⟩ := (mem_bot_iff_intCast q _).1 ((Subfield.mem_bot_iff_pow_eq_self _ q).2 ha)
  refine ⟨n, (O.valuation_lt_one_iff (⟨x, hx⟩ - (n : O))).1 ?_⟩
  rw [← residue_eq_zero_iff, map_sub, map_intCast, hn, sub_self]

/-- The residue field of a valuation subring `O` of `K` has the characteristic of `K` exactly
when `O` contains the prime subfield of `K`. -/
theorem ringChar_residueField_eq_iff_bot_subset :
    ringChar (ResidueField O) = ringChar K ↔ ((⊥ : Subfield K) : Set K) ⊆ O := by
  constructor
  · intro h x hx
    -- A natural number that is nonzero in `K` is a unit of `O`.
    have hnat : ∀ n : ℕ, (n : K) ≠ 0 → (n : K)⁻¹ ∈ O := fun n hn ↦ by
      rw [ne_eq, ringChar.spec, ← h, ← O.valuation_natCast_eq_one_iff] at hn
      rw [← O.valuation_le_one_iff, map_inv₀, hn, inv_one]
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

/-- In positive characteristic the residue field of every valuation subring has the characteristic
of the field. -/
theorem ringChar_residueField_of_ringChar_ne_zero (h : ringChar K ≠ 0) :
    ringChar (ResidueField O) = ringChar K := by
  have hO : ringChar O = ringChar K :=
    ringChar.eq_iff.2 (O.subtype.charP Subtype.val_injective (ringChar K))
  rw [← hO]
  exact ringChar_residueField_of_prime_ringChar
    (hO ▸ (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right h)

/-- The residue of an element of the prime subfield lies in the prime subfield of the residue
field. -/
theorem residue_mem_bot {x : O} (hx : (x : K) ∈ (⊥ : Subfield K)) :
    residue O x ∈ (⊥ : Subfield (ResidueField O)) := by
  -- Write `x * b = a` with coprime integers `a` and `b`. Then `b` is a unit of `O`: otherwise
  -- `a = x * b` would lie in the maximal ideal as well, and so would `1 = u * a + w * b`.
  obtain ⟨a, b, ⟨u, w, huw⟩, -, hab⟩ := Subfield.exists_isCoprime_of_mem_bot hx
  have hx : x * (b : O) = (a : O) := Subtype.ext (by push_cast; exact hab)
  have hunit : IsUnit (b : O) := by
    by_contra hbm
    rw [← _root_.mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal] at hbm
    have ham : (a : O) ∈ maximalIdeal O := hx ▸ Ideal.mul_mem_left _ x hbm
    refine (maximalIdeal O).ne_top_iff_one.1 (Ideal.IsMaximal.ne_top inferInstance) ?_
    have h1 := congrArg (Int.cast : ℤ → O) huw
    push_cast at h1
    rw [← h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ham) (Ideal.mul_mem_left _ _ hbm)
  have hres : residue O x = (a : ResidueField O) / (b : ResidueField O) := by
    rw [eq_div_iff (by simpa using (residue_ne_zero_iff_isUnit _).2 hunit),
      ← map_intCast (residue O), ← map_intCast (residue O), ← map_mul, hx]
  rw [hres]
  exact div_mem (intCast_mem _ _) (intCast_mem _ _)

/-- The residue field of a valuation subring of a prime field, such as the residue field `𝔽_p` of
`ℤ_(p) ⊆ ℚ`, is algebraic over its prime subfield. -/
theorem isAlgebraic_residueField_of_subsingleton [Subsingleton (Subfield K)] :
    Algebra.IsAlgebraic (⊥ : Subfield (ResidueField O)) (ResidueField O) := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective z
  have hx : (x : K) ∈ (⊥ : Subfield K) := by
    rw [Subsingleton.elim (⊥ : Subfield K) ⊤]
    exact Subfield.mem_top _
  exact isAlgebraic_algebraMap (⟨_, O.residue_mem_bot hx⟩ : (⊥ : Subfield (ResidueField O)))

/-- The residue fields of `O.comap f` and of `O` have the same characteristic, for a
homomorphism of fields `f : K →+* L` and a valuation subring `O` of `L`: the residue field of
`O.comap f` embeds in that of `O` (`ValuationSubring.residueFieldMapComap`). -/
theorem ringChar_residueField_comap {L : Type*} [Field L] (f : K →+* L) (O : ValuationSubring L) :
    ringChar (ResidueField (O.comap f)) = ringChar (ResidueField O) :=
  letI := (O.residueFieldMapComap f).toAlgebra
  Algebra.ringChar_eq _ _

/-- **A positive residue characteristic persists under refinement.** If `B` is a coarsening of a
valuation subring `O` and the residue field of `B` has positive characteristic `q`, then so does
the residue field of `O`. So along the chain of coarsenings of a valuation of finite height the
residue characteristic is `0` up to some step and constant from there on. -/
theorem ringChar_residueField_eq_of_le {B : ValuationSubring K} (h : O ≤ B)
    (hB : ringChar (ResidueField B) ≠ 0) :
    ringChar (ResidueField O) = ringChar (ResidueField B) := by
  have hq := (CharP.char_is_prime_or_zero (ResidueField B) _).resolve_right hB
  have hmem : ((ringChar (ResidueField B) : O) : K) ∈ O.nonunits :=
    nonunits_le_nonunits.mpr h (by
      simpa using coe_mem_nonunits_iff.mpr (natCast_ringChar_mem_maximalIdeal B))
  have hdvd : ringChar (ResidueField O) ∣ ringChar (ResidueField B) := ringChar.dvd (by
    rw [← map_natCast (residue O), residue_eq_zero_iff]
    exact coe_mem_nonunits_iff.mp hmem)
  exact (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left CharP.ringChar_ne_one

/-- The residue fields of a valuation subring `O` and of a coarsening `B` have the same
characteristic exponent, unless that of `B` is `1`. -/
theorem ringExpChar_residueField_eq_of_le {B : ValuationSubring K} (h : O ≤ B)
    (hB : ringExpChar (ResidueField B) ≠ 1) :
    ringExpChar (ResidueField O) = ringExpChar (ResidueField B) := by
  have hB' : ringChar (ResidueField B) ≠ 0 := fun h0 ↦ hB (by simp [ringExpChar, h0])
  rw [ringExpChar, ringExpChar, ringChar_residueField_eq_of_le O h hB']

end ValuationSubring
