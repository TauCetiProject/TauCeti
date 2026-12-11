/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.Algebra.CharP.CharAndCard
import TauCeti.FieldTheory.Finite.Card
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Valuation.QuotientCard

/-!
# The ramification index and residue degree of a p-valuation

Let `V` be a valuation subring of a field `K` and `p` a prime. The *ramification index* of `V`
is the number `e` of values `γ` of `V` with `|p| ≤ γ < 1`, and when the residue field `k` has
`p ^ f` elements, `f` is the *residue degree*. If `V` is a p-valuation of p-rank `d`, then `e` is
finite and `d = e · f`. Conversely, if `K` has characteristic `0`, `k` is finite of
characteristic `p` and `e` is finite, then `V` is a p-valuation, of p-rank `e · f`.

For natural numbers `e` and `f`, a p-valuation is *of type `(e, f)`* when its ramification index
is at most `e` and its residue degree divides `f`. When `K` has characteristic `0` and `0 < f`,
this holds exactly when `|p| < 1`, at most `e` values of `V` lie in `[|p|, 1)`, and
`x ^ p ^ f = x` for every `x` in the residue field.

The counting is that of `Valuation.natCard_quotient_span_singleton` and
`Valuation.ncard_range_inter_Ico_mul_eq_of_natCard_quotient_eq_pow`, for the element `a = p`.
No discreteness is assumed: the value group of a p-valuation may have higher rank.

## Main definitions and results

* `TauCeti.IsPValuation.finite_range_inter_Ico`: a p-valuation has finitely many values in
  `[|p|, 1)`.
* `TauCeti.IsPValuation.ncard_range_inter_Ico_mul_eq`: **`d = e · f`** for a p-valuation of
  p-rank `d` whose residue field has `p ^ f` elements.
* `TauCeti.isPValuation_ncard_range_inter_Ico_mul`: in characteristic `0`, finitely many values
  in `[|p|, 1)` and a residue field with `p ^ f` elements, for a prime `p`, give a p-valuation of
  p-rank `e · f`.
* `TauCeti.IsPValuation.valuation_natCast_lt_one`: `|p| < 1` for a p-valuation.
* `TauCeti.exists_isPValuation_iff`: in characteristic `0`, `V` is a p-valuation of some p-rank
  exactly when its residue field is finite of characteristic `p` and its values in `[|p|, 1)`
  are finitely many.
* `TauCeti.IsPValuationOfType p e f V`: `V` is a p-valuation of type `(e, f)`.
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

namespace IsPValuation

/-- The prime `p` has value less than `1` for a p-valuation. -/
theorem valuation_natCast_lt_one (h : IsPValuation p d V) : V.valuation p < 1 := by
  simpa using (V.valuation_lt_one_iff _).mp h.natCast_mem_maximalIdeal

/-- A p-valuation has only finitely many values in `[|p|, 1)`: its ramification index is
finite. -/
theorem finite_range_inter_Ico (h : IsPValuation p d V) :
    (Set.range V.valuation ∩ Set.Ico (V.valuation p) 1).Finite := by
  have := h.finite_quotient
  -- Transport to the valuation subring of `V.valuation`, which equals `V`.
  rw [← V.valuationSubring_valuation] at this
  simpa using V.valuation.finite_range_inter_Ico_of_finite_quotient (a := p)

/-- **`d = e · f`.** If `V` is a p-valuation of p-rank `d` whose residue field has `p ^ f`
elements, then `e * f = d`, where `e` is the number of values of `V` in `[|p|, 1)`. -/
theorem ncard_range_inter_Ico_mul_eq (h : IsPValuation p d V)
    (hf : Nat.card (ResidueField V) = p ^ f) :
    (Set.range V.valuation ∩ Set.Ico (V.valuation p) 1).ncard * f = d := by
  have := h.charZero
  have hd := h.card_quotient
  -- Transport to the valuation subring of `V.valuation`, which equals `V`.
  rw [← V.valuationSubring_valuation] at hd hf
  simpa using V.valuation.ncard_range_inter_Ico_mul_eq_of_natCard_quotient_eq_pow
    (a := p) (by simpa using h.prime.ne_zero) h.prime.one_lt hd hf

end IsPValuation

/-- **Converse of `d = e · f`.** Let `K` have characteristic `0` and `p` be prime. If `V` has only
finitely many values in `[|p|, 1)`, `e` of them, and its residue field has `p ^ f` elements, then
`V` is a p-valuation of p-rank `e * f`. -/
theorem isPValuation_ncard_range_inter_Ico_mul [CharZero K] (hp : p.Prime)
    (hS : (Set.range V.valuation ∩ Set.Ico (V.valuation p) 1).Finite)
    (hf : Nat.card (ResidueField V) = p ^ f) :
    IsPValuation p ((Set.range V.valuation ∩ Set.Ico (V.valuation p) 1).ncard * f) V := by
  have : Finite (ResidueField V) :=
    Nat.finite_of_card_ne_zero (hf ▸ pow_ne_zero _ hp.ne_zero)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact Finite.one_lt_card.ne' (hf.trans (pow_zero p))
  -- A finite field with `p ^ f` elements has characteristic `p`, so `|p| < 1`.
  have hpm : (p : V) ∈ maximalIdeal V := by
    have := Fintype.ofFinite (ResidueField V)
    have : Fact p.Prime := ⟨hp⟩
    exact (charP_residueField_iff hp).mp
      (charP_of_card_eq_prime_pow (by rwa [← Nat.card_eq_fintype_card]))
  have hp1 : V.valuation p < 1 := by
    simpa using (V.valuation_lt_one_iff _).mp hpm
  have he : (Set.range V.valuation ∩ Set.Ico (V.valuation p) 1).ncard ≠ 0 :=
    (Set.ncard_pos hS).mpr ⟨_, ⟨p, rfl⟩, le_rfl, hp1⟩ |>.ne'
  refine ⟨hp, ‹_›, Nat.pos_of_ne_zero (mul_ne_zero he hf0), ?_⟩
  have hc := V.valuation.natCard_quotient_span_singleton (a := p)
    (by simpa using hp.ne_zero) (by simpa using hS)
  -- Transport back from the valuation subring of `V.valuation`, which equals `V`.
  rw [V.valuationSubring_valuation] at hc
  simpa [hf, ← pow_mul, mul_comm] using hc

/-- **p-valuations among valuation subrings.** Let `K` have characteristic `0`. Then `V` is a
p-valuation of some p-rank exactly when its residue field is finite of characteristic `p` and `V`
has only finitely many values in `[|p|, 1)`. (The characteristic `p` of a finite field is
prime.) -/
theorem exists_isPValuation_iff [CharZero K] :
    (∃ d, IsPValuation p d V) ↔ CharP (ResidueField V) p ∧ Finite (ResidueField V) ∧
      (Set.range V.valuation ∩ Set.Ico (V.valuation p) 1).Finite := by
  refine ⟨fun ⟨d, h⟩ ↦ ⟨h.charP_residueField, h.finite_residueField, h.finite_range_inter_Ico⟩,
    fun ⟨_, _, hS⟩ ↦ ?_⟩
  have := Fintype.ofFinite (ResidueField V)
  obtain ⟨f, hp, hf⟩ := FiniteField.card (ResidueField V) p
  exact ⟨_, isPValuation_ncard_range_inter_Ico_mul hp hS (Nat.card_eq_fintype_card.trans hf)⟩

/-- A p-valuation `V` is *of type `(e, f)`* when its ramification index, the number of values of
`V` in `[|p|, 1)`, is at most `e`, and its residue degree divides `f`: the residue field has
`p ^ f'` elements for some `f' ∣ f`. -/
structure IsPValuationOfType (p e f : ℕ) (V : ValuationSubring K) : Prop where
  /-- `V` is a p-valuation of some p-rank. -/
  exists_isPValuation : ∃ d, IsPValuation p d V
  /-- At most `e` values of `V` lie in `[|p|, 1)`. -/
  ncard_range_inter_Ico_le : (Set.range V.valuation ∩ Set.Ico (V.valuation p) 1).ncard ≤ e
  /-- The residue field has `p ^ f'` elements for a divisor `f'` of `f`. -/
  exists_dvd_natCard_residueField_eq_pow : ∃ f', f' ∣ f ∧ Nat.card (ResidueField V) = p ^ f'

/-- A p-valuation of p-rank `d` is of type `(d, d)`: its ramification index is at most `d` and
its residue degree divides `d`. -/
theorem IsPValuation.isPValuationOfType (h : IsPValuation p d V) : IsPValuationOfType p d d V := by
  obtain ⟨f, hf0, -, hf⟩ := h.exists_card_residueField_eq_pow
  have hd := h.ncard_range_inter_Ico_mul_eq hf
  exact ⟨⟨d, h⟩, hd ▸ Nat.le_mul_of_pos_right _ hf0, f, hd ▸ dvd_mul_left f _, hf⟩

/-- **The type `(e, f)` of a p-valuation.** Let `K` have characteristic `0`, `p` be prime and
`0 < f`. Then `V` is a p-valuation of type `(e, f)` exactly when `|p| < 1`, at most `e` values of
`V` lie in `[|p|, 1)`, and every element `x` of the residue field satisfies `x ^ p ^ f = x`. -/
theorem isPValuationOfType_iff [CharZero K] (hp : p.Prime) (hf : 0 < f) :
    IsPValuationOfType p e f V ↔ V.valuation p < 1 ∧
      (Set.range V.valuation ∩ Set.Ico (V.valuation p) 1).encard ≤ e ∧
      ∀ x : ResidueField V, x ^ p ^ f = x := by
  constructor
  · rintro ⟨⟨d, h⟩, he, f', hf', hcard⟩
    have := h.finite_residueField
    refine ⟨h.valuation_natCast_lt_one, ?_,
      (FiniteField.forall_pow_pow_eq_self_iff_dvd hp.one_lt hcard).mpr hf'⟩
    rw [← h.finite_range_inter_Ico.cast_ncard_eq]
    exact_mod_cast he
  · rintro ⟨hp1, he, hx⟩
    have hpm : (p : V) ∈ maximalIdeal V :=
      (V.valuation_lt_one_iff _).mpr (by simpa using hp1)
    have := (charP_residueField_iff hp).mpr hpm
    have := finite_of_forall_pow_eq_self (Nat.one_lt_pow hf.ne' hp.one_lt) hx
    have hS : (Set.range V.valuation ∩ Set.Ico (V.valuation p) 1).Finite :=
      Set.encard_lt_top_iff.mp (he.trans_lt (ENat.natCast_lt_top e))
    have := Fintype.ofFinite (ResidueField V)
    obtain ⟨f', -, hcard⟩ := FiniteField.card (ResidueField V) p
    rw [← Nat.card_eq_fintype_card] at hcard
    refine ⟨⟨_, isPValuation_ncard_range_inter_Ico_mul hp hS hcard⟩, ?_,
      f', (FiniteField.forall_pow_pow_eq_self_iff_dvd hp.one_lt hcard).mp hx, hcard⟩
    rw [← hS.cast_ncard_eq] at he
    exact_mod_cast he

end TauCeti
