/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PValuation.Basic
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.FieldTheory.Finite.Card
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Valuation.QuotientCard

/-!
# The ramification index and residue degree of a p-valuation

Let `V` be a valuation subring of a field `K` and `p` a prime. The *ramification index* of `V`
is the number `e` of values `γ` of `V` with `|p| ≤ γ < 1`, and when the residue field `k` has
`p ^ f` elements, `f` is the *residue degree*. If `V` is a p-valuation of p-rank `d`, then `e` is
finite and `d = e · f`. Conversely, if `K` has characteristic `0`, `k` is finite of
characteristic `p` and `e` is finite, then `V` is a p-valuation, of p-rank `e · f`. In p-rank `1`
both `e` and `f` are `1`.

For natural numbers `e` and `f`, a p-valuation is *of type `(e, f)`* when its ramification index
is at most `e` and its residue degree divides `f`. When `K` has characteristic `0` and `0 < f`,
this holds exactly when `|p| < 1`, at most `e` values of `V` lie in `[|p|, 1)`, and
`x ^ p ^ f = x` for every `x` in the residue field.

Every element of the value group is a value of `V`, so the values of `V` in `[|p|, 1)` form the
interval `Set.Ico (V.valuation p) 1` of the value group. The counting is that of
`Valuation.natCard_quotient_span_singleton` and
`Valuation.ncard_range_inter_Ico_mul_eq_of_natCard_quotient_eq_pow`, for the element `a = p`.
No discreteness is assumed: the value group of a p-valuation may have higher rank.

## Main definitions and results

* `TauCeti.IsPValuation.finite_Ico`: a p-valuation has finitely many values in `[|p|, 1)`.
* `TauCeti.IsPValuation.ncard_Ico_mul_eq`: **`d = e · f`** for a p-valuation of p-rank `d` whose
  residue field has `p ^ f` elements.
* `TauCeti.IsPValuation.ncard_Ico_eq_one`, `TauCeti.IsPValuation.natCard_residueField_eq`: a
  p-valuation of p-rank `1` has `e = 1` and a residue field with `p` elements.
* `TauCeti.isPValuation_ncard_Ico_mul`: in characteristic `0`, finitely many values in
  `[|p|, 1)` and a residue field with `p ^ f` elements, for a prime `p`, give a p-valuation of
  p-rank `e · f`.
* `TauCeti.exists_isPValuation_iff`: in characteristic `0`, `V` is a p-valuation of some p-rank
  exactly when its residue field is finite of characteristic `p` and its values in `[|p|, 1)`
  are finitely many.
* `TauCeti.IsPValuationOfType p e f V`: `V` is a p-valuation of type `(e, f)`.
* `TauCeti.IsPValuationOfType.valuation_natCast_lt_one`,
  `TauCeti.IsPValuationOfType.encard_Ico_le`, `TauCeti.IsPValuationOfType.pow_pow_eq_self`: a
  p-valuation of type `(e, f)` has `|p| < 1`, at most `e` values in `[|p|, 1)`, and
  `x ^ p ^ f = x` on the residue field.
* `TauCeti.IsPValuation.isPValuationOfType`: a p-valuation of p-rank `d` is of type `(d, d)`.
* `TauCeti.isPValuationOfType_iff`: in characteristic `0` and for `0 < f`, the type `(e, f)` is
  characterised by `|p| < 1`, at most `e` values in `[|p|, 1)`, and `x ^ p ^ f = x` on the
  residue field.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984: §2 (p.15) for `d = e · f` and its converse, and p.93 for the type `(e, f)`.
-/

public section

open IsLocalRing

namespace TauCeti

variable {K : Type*} [Field K] {p d e f : ℕ} {V : ValuationSubring K}

/-! The counting lemmas of `TauCeti.RingTheory.Valuation.QuotientCard` concern the valuation
subring of a valuation `v` and the set `Set.range v ∩ Set.Ico (v a) 1`. The following private
forms restate them for `V` itself and the interval `Set.Ico (V.valuation n) 1`, using that `V` is
the valuation subring of `V.valuation` and that `V.valuation` is surjective. -/

/-- `Valuation.finite_range_inter_Ico_of_finite_quotient` for `V` and `a = n`. -/
private theorem finite_Ico_of_finite_quotient (n : ℕ) (h : Finite (V ⧸ Ideal.span {(n : V)})) :
    (Set.Ico (V.valuation n) 1).Finite := by
  rw [← V.valuationSubring_valuation] at h
  simpa [V.valuation_surjective.range_eq] using
    V.valuation.finite_range_inter_Ico_of_finite_quotient (a := n)

/-- `Valuation.natCard_quotient_span_singleton` for `V` and `a = n`. -/
private theorem natCard_quotient_span_natCast_eq_pow_ncard_Ico {n : ℕ} (hn : (n : K) ≠ 0)
    (hS : (Set.Ico (V.valuation n) 1).Finite) :
    Nat.card (V ⧸ Ideal.span {(n : V)}) =
      Nat.card (ResidueField V) ^ (Set.Ico (V.valuation n) 1).ncard := by
  have hc := V.valuation.natCard_quotient_span_singleton (a := n)
    (fun h0 ↦ hn (by simpa using congrArg Subtype.val h0))
    (by simpa [V.valuation_surjective.range_eq] using hS)
  rw [V.valuationSubring_valuation] at hc
  simpa [V.valuation_surjective.range_eq] using hc

/-- `Valuation.ncard_range_inter_Ico_mul_eq_of_natCard_quotient_eq_pow` for `V` and `a = n`. -/
private theorem ncard_Ico_mul_eq_of_natCard_quotient_eq_pow {n q : ℕ} (hn : (n : K) ≠ 0)
    (hq : 1 < q) (hd : Nat.card (V ⧸ Ideal.span {(n : V)}) = q ^ d)
    (hf : Nat.card (ResidueField V) = q ^ f) : (Set.Ico (V.valuation n) 1).ncard * f = d := by
  rw [← V.valuationSubring_valuation] at hd hf
  simpa [V.valuation_surjective.range_eq] using
    V.valuation.ncard_range_inter_Ico_mul_eq_of_natCard_quotient_eq_pow
      (a := n) (fun h0 ↦ hn (by simpa using congrArg Subtype.val h0)) hq hd hf

namespace IsPValuation

/-- A p-valuation has only finitely many values in `[|p|, 1)`: its ramification index is
finite. -/
theorem finite_Ico (h : IsPValuation p d V) : (Set.Ico (V.valuation p) 1).Finite :=
  finite_Ico_of_finite_quotient p h.finite_quotient

/-- **`d = e · f`.** If `V` is a p-valuation of p-rank `d` whose residue field has `p ^ f`
elements, then `e * f = d`, where `e` is the number of values of `V` in `[|p|, 1)`. -/
theorem ncard_Ico_mul_eq (h : IsPValuation p d V) (hf : Nat.card (ResidueField V) = p ^ f) :
    (Set.Ico (V.valuation p) 1).ncard * f = d := by
  have := h.charZero
  exact ncard_Ico_mul_eq_of_natCard_quotient_eq_pow (Nat.cast_ne_zero.mpr h.prime.ne_zero)
    h.prime.one_lt h.card_quotient hf

/-- A p-valuation of p-rank `1` has ramification index `1`: exactly one value of `V` lies in
`[|p|, 1)`, namely `|p|`. -/
theorem ncard_Ico_eq_one (h : IsPValuation p 1 V) : (Set.Ico (V.valuation p) 1).ncard = 1 := by
  obtain ⟨f, -, -, hf⟩ := h.exists_card_residueField_eq_pow
  exact Nat.eq_one_of_mul_eq_one_right (h.ncard_Ico_mul_eq hf)

/-- A p-valuation of p-rank `1` has residue degree `1`: its residue field has `p` elements. -/
theorem natCard_residueField_eq (h : IsPValuation p 1 V) : Nat.card (ResidueField V) = p := by
  obtain ⟨f, -, -, hf⟩ := h.exists_card_residueField_eq_pow
  rw [hf, Nat.eq_one_of_mul_eq_one_left (h.ncard_Ico_mul_eq hf), pow_one]

end IsPValuation

/-- **Converse of `d = e · f`.** Let `K` have characteristic `0` and `p` be prime. If `V` has only
finitely many values in `[|p|, 1)`, `e` of them, and its residue field has `p ^ f` elements, then
`V` is a p-valuation of p-rank `e * f`. -/
theorem isPValuation_ncard_Ico_mul [CharZero K] (hp : p.Prime)
    (hS : (Set.Ico (V.valuation p) 1).Finite) (hf : Nat.card (ResidueField V) = p ^ f) :
    IsPValuation p ((Set.Ico (V.valuation p) 1).ncard * f) V := by
  have : Finite (ResidueField V) :=
    Nat.finite_of_card_ne_zero (hf ▸ pow_ne_zero _ hp.ne_zero)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact Finite.one_lt_card.ne' (hf.trans (pow_zero p))
  -- The cast of `Nat.card (ResidueField V) = p ^ f` lies in the prime ideal `𝔪`, so `p ∈ 𝔪` and
  -- `|p| < 1`.
  have hp1 : V.valuation p < 1 := by
    have hmem := natCard_residueField_mem_maximalIdeal (R := V)
    rw [hf, Nat.cast_pow] at hmem
    simpa using (V.valuation_lt_one_iff _).mp
      ((maximalIdeal.isMaximal V).isPrime.mem_of_pow_mem _ hmem)
  have he : (Set.Ico (V.valuation p) 1).ncard ≠ 0 :=
    ((Set.ncard_pos hS).mpr ⟨_, le_rfl, hp1⟩).ne'
  refine ⟨hp, ‹_›, Nat.pos_of_ne_zero (mul_ne_zero he hf0), ?_⟩
  rw [natCard_quotient_span_natCast_eq_pow_ncard_Ico (Nat.cast_ne_zero.mpr hp.ne_zero) hS, hf,
    ← pow_mul, mul_comm]

/-- **p-valuations among valuation subrings.** Let `K` have characteristic `0`. Then `V` is a
p-valuation of some p-rank exactly when its residue field is finite of characteristic `p` and `V`
has only finitely many values in `[|p|, 1)`. (The characteristic `p` of a finite field is
prime.) -/
theorem exists_isPValuation_iff [CharZero K] :
    (∃ d, IsPValuation p d V) ↔ CharP (ResidueField V) p ∧ Finite (ResidueField V) ∧
      (Set.Ico (V.valuation p) 1).Finite := by
  refine ⟨fun ⟨d, h⟩ ↦ ⟨h.charP_residueField, h.finite_residueField, h.finite_Ico⟩,
    fun ⟨_, _, hS⟩ ↦ ?_⟩
  have := Fintype.ofFinite (ResidueField V)
  obtain ⟨f, hp, hf⟩ := FiniteField.card (ResidueField V) p
  exact ⟨_, isPValuation_ncard_Ico_mul hp hS (Nat.card_eq_fintype_card.trans hf)⟩

/-- A p-valuation `V` is *of type `(e, f)`* when its ramification index, the number of values of
`V` in `[|p|, 1)`, is at most `e`, and its residue degree divides `f`: the residue field has
`p ^ f'` elements for some `f' ∣ f`. -/
structure IsPValuationOfType (p e f : ℕ) (V : ValuationSubring K) : Prop where
  /-- `V` is a p-valuation of some p-rank. -/
  exists_isPValuation : ∃ d, IsPValuation p d V
  /-- The set of values of `V` in `[|p|, 1)` has `Set.ncard` at most `e`. This set is finite, by
  `exists_isPValuation` and `IsPValuation.finite_Ico`, so this bounds its actual number of
  elements; `IsPValuationOfType.encard_Ico_le` states the bound without a finiteness proviso. -/
  ncard_Ico_le : (Set.Ico (V.valuation p) 1).ncard ≤ e
  /-- The residue field has `Nat.card` equal to `p ^ f'` for a divisor `f'` of `f`. The residue
  field is finite, by `exists_isPValuation` and `IsPValuation.finite_residueField`, so this is
  its actual number of elements. -/
  exists_dvd_natCard_residueField_eq_pow : ∃ f', f' ∣ f ∧ Nat.card (ResidueField V) = p ^ f'

namespace IsPValuationOfType

/-- The prime `p` has value less than `1` for a p-valuation of type `(e, f)`. -/
theorem valuation_natCast_lt_one (h : IsPValuationOfType p e f V) : V.valuation p < 1 :=
  let ⟨_, hV⟩ := h.exists_isPValuation
  hV.valuation_natCast_lt_one

/-- A p-valuation of type `(e, f)` has at most `e` values in `[|p|, 1)`. -/
theorem encard_Ico_le (h : IsPValuationOfType p e f V) : (Set.Ico (V.valuation p) 1).encard ≤ e :=
  let ⟨_, hV⟩ := h.exists_isPValuation
  Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨hV.finite_Ico, h.ncard_Ico_le⟩

/-- Every element `x` of the residue field of a p-valuation of type `(e, f)` satisfies
`x ^ p ^ f = x`, since the residue degree divides `f`. -/
theorem pow_pow_eq_self (h : IsPValuationOfType p e f V) (x : ResidueField V) : x ^ p ^ f = x :=
  let ⟨_, hV⟩ := h.exists_isPValuation
  let ⟨_, hf', hcard⟩ := h.exists_dvd_natCard_residueField_eq_pow
  (FiniteField.forall_pow_pow_eq_self_iff_dvd hV.prime.one_lt hcard).mpr hf' x

end IsPValuationOfType

/-- A p-valuation of p-rank `d` is of type `(d, d)`: its ramification index is at most `d` and
its residue degree divides `d`. -/
theorem IsPValuation.isPValuationOfType (h : IsPValuation p d V) : IsPValuationOfType p d d V := by
  obtain ⟨f, hf0, -, hf⟩ := h.exists_card_residueField_eq_pow
  have hd := h.ncard_Ico_mul_eq hf
  exact ⟨⟨d, h⟩, hd ▸ Nat.le_mul_of_pos_right _ hf0, f, hd ▸ dvd_mul_left f _, hf⟩

/-- **The type `(e, f)` of a p-valuation.** Let `K` have characteristic `0`, `p` be prime and
`0 < f`. Then `V` is a p-valuation of type `(e, f)` exactly when `|p| < 1`, at most `e` values of
`V` lie in `[|p|, 1)`, and every element `x` of the residue field satisfies `x ^ p ^ f = x`. -/
theorem isPValuationOfType_iff [CharZero K] (hp : p.Prime) (hf : 0 < f) :
    IsPValuationOfType p e f V ↔ V.valuation p < 1 ∧
      (Set.Ico (V.valuation p) 1).encard ≤ e ∧ ∀ x : ResidueField V, x ^ p ^ f = x := by
  refine ⟨fun h ↦ ⟨h.valuation_natCast_lt_one, h.encard_Ico_le, h.pow_pow_eq_self⟩,
    fun ⟨hp1, he, hx⟩ ↦ ?_⟩
  obtain ⟨hS, he⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp he
  have : Fact p.Prime := ⟨hp⟩
  have := (charP_residueField_iff hp).mpr ((V.valuation_lt_one_iff _).mpr (by simpa using hp1))
  -- The residue field embeds in its subring fixed by `x ↦ x ^ p ^ f`, which is finite.
  have := finite_frobeniusFixedSubring (ResidueField V) p f hf.ne'
  have : Finite (ResidueField V) :=
    Finite.of_injective (fun x ↦ (⟨x, mem_frobeniusFixedSubring.mpr (hx x)⟩ :
      frobeniusFixedSubring (ResidueField V) p f)) fun _ _ h ↦ congrArg Subtype.val h
  have := Fintype.ofFinite (ResidueField V)
  obtain ⟨f', -, hcard⟩ := FiniteField.card (ResidueField V) p
  rw [← Nat.card_eq_fintype_card] at hcard
  exact ⟨⟨_, isPValuation_ncard_Ico_mul hp hS hcard⟩, he, f',
    (FiniteField.forall_pow_pow_eq_self_iff_dvd hp.one_lt hcard).mp hx, hcard⟩

end TauCeti
