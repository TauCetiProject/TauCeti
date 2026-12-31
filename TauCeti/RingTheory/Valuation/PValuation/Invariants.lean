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
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import TauCeti.RingTheory.Valuation.QuotientCard
import TauCeti.RingTheory.Valuation.ValuesBelowOne
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The ramification index and residue degree of a p-valuation

Let `V` be a valuation subring of a field `K` and `p` a prime. The *ramification index* of `V`
is the number `e` of values `γ` of `V` with `|p| ≤ γ < 1`, and when the residue field `k` has
`p ^ f` elements, `f` is the *residue degree*. If `V` is a p-valuation of p-rank `d`, then `e` is
finite and `d = e · f`. Conversely, if `K` has characteristic `0`, `k` is finite of
characteristic `p` and `e` is finite, then `V` is a p-valuation, of p-rank `e · f`. In p-rank `1`
both `e` and `f` are `1`.

The extreme cases `e = d` and `f = d` can be recognised directly. If `|x| ^ d = |p|` for some
`x`, then the values `|x| ^ i`, `1 ≤ i ≤ d`, give `e ≥ d`, so `V` is *totally ramified*: `e = d`
and `f = 1`, as for `ℚ_p(√p)`. If the residue field has at least `p ^ d` elements, then `f ≥ d`,
so `V` is *unramified*: `e = 1` and `f = d`.

For natural numbers `e` and `f`, a p-valuation is *of type `(e, f)`* when its ramification index
is at most `e` and its residue degree divides `f`. When `K` has characteristic `0` and `0 < f`,
this holds exactly when `|p| < 1`, at most `e` values of `V` lie in `[|p|, 1)`, and
`x ^ p ^ f = x` for every `x` in the residue field.

Every element of the value group is a value of `V`, so the values of `V` in `[|p|, 1)` form the
interval `Set.Ico (V.valuation p) 1` of the value group. The counting is that of
`ValuationSubring.natCard_quotient_span_singleton` and
`ValuationSubring.ncard_Ico_mul_eq_of_natCard_quotient_eq_pow`, for the element `a = p`.
No discreteness is assumed: the value group of a p-valuation may have higher rank.

## Main definitions and results

* `TauCeti.IsPValuation.finite_Ico`: a p-valuation has finitely many values in `[|p|, 1)`.
* `TauCeti.IsPValuation.ncard_Ico_mul_eq`: **`d = e · f`** for a p-valuation of p-rank `d` whose
  residue field has `p ^ f` elements.
* `TauCeti.IsPValuation.valuation_natCast_eq_pow_ncard`: `|p| = |π| ^ e` for a generator `π` of
  the maximal ideal.
* `TauCeti.IsPValuation.ncard_Ico_eq_one`, `TauCeti.IsPValuation.natCard_residueField_eq`: a
  p-valuation of p-rank `1` has `e = 1` and a residue field with `p` elements.
* `TauCeti.IsPValuation.le_ncard_Ico_of_valuation_pow_eq`: if `|x| ^ n = |p|`, then `n ≤ e`.
* `TauCeti.IsPValuation.ncard_Ico_eq_of_valuation_pow_eq`,
  `TauCeti.IsPValuation.natCard_residueField_eq_of_valuation_pow_eq`: if `|x| ^ d = |p|` for a
  p-valuation of p-rank `d`, then `e = d` and the residue field has `p` elements.
* `TauCeti.IsPValuation.ncard_Ico_eq_one_of_pow_le`,
  `TauCeti.IsPValuation.natCard_residueField_eq_of_pow_le`: if the residue field of a p-valuation
  of p-rank `d` has at least `p ^ d` elements, then `e = 1` and it has exactly `p ^ d` elements.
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

namespace IsPValuation

/-- A p-valuation has only finitely many values in `[|p|, 1)`: its ramification index is
finite. -/
theorem finite_Ico (h : IsPValuation p d V) : (Set.Ico (V.valuation p) 1).Finite := by
  have := h.finite_quotient
  exact V.finite_Ico_of_finite_quotient (a := p)

/-- **`d = e · f`.** If `V` is a p-valuation of p-rank `d` whose residue field has `p ^ f`
elements, then `e * f = d`, where `e` is the number of values of `V` in `[|p|, 1)`. -/
theorem ncard_Ico_mul_eq (h : IsPValuation p d V) (hf : Nat.card (ResidueField V) = p ^ f) :
    (Set.Ico (V.valuation p) 1).ncard * f = d := by
  have := h.charZero
  exact V.ncard_Ico_mul_eq_of_natCard_quotient_eq_pow (a := p)
    (Nat.cast_ne_zero.mpr h.prime.ne_zero) h.prime.one_lt h.card_quotient hf

/-- A p-valuation of p-rank `1` has ramification index `1`: exactly one value of `V` lies in
`[|p|, 1)`, namely `|p|`. -/
theorem ncard_Ico_eq_one (h : IsPValuation p 1 V) : (Set.Ico (V.valuation p) 1).ncard = 1 := by
  obtain ⟨f, -, -, hf⟩ := h.exists_card_residueField_eq_pow
  exact Nat.eq_one_of_mul_eq_one_right (h.ncard_Ico_mul_eq hf)

/-- A p-valuation of p-rank `1` has residue degree `1`: its residue field has `p` elements. -/
theorem natCard_residueField_eq (h : IsPValuation p 1 V) : Nat.card (ResidueField V) = p := by
  obtain ⟨f, -, -, hf⟩ := h.exists_card_residueField_eq_pow
  rw [hf, Nat.eq_one_of_mul_eq_one_left (h.ncard_Ico_mul_eq hf), pow_one]

/-- **A root of `|p|` bounds the ramification index from below.** If `V` is a p-valuation and
`|x| ^ n = |p|` for some `x : K`, then `V` has at least `n` values in `[|p|, 1)`, among them the
values `|x| ^ i` for `1 ≤ i ≤ n`. -/
theorem le_ncard_Ico_of_valuation_pow_eq (h : IsPValuation p d V) {x : K} {n : ℕ}
    (hx : V.valuation x ^ n = V.valuation p) : n ≤ (Set.Ico (V.valuation p) 1).ncard := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Nat.zero_le _
  have := h.charZero
  have hp1 := h.valuation_natCast_lt_one
  have hx1 : V.valuation x < 1 := (pow_lt_one_iff hn).mp (hx.trans_lt hp1)
  have hx0 : V.valuation x ≠ 0 := (pow_ne_zero_iff hn).mp
    (hx.trans_ne (V.valuation.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr h.prime.ne_zero)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hlt : V.valuation p < V.valuation x ^ m :=
    hx ▸ pow_right_strictAnti₀ (pos_iff_ne_zero.mpr hx0) hx1 m.lt_succ_self
  have hcard := V.valuation.add_one_le_encard_range_inter_Ico hx1 hlt
  rw [V.valuation_surjective.range_eq, Set.univ_inter, ← h.finite_Ico.cast_ncard_eq] at hcard
  exact_mod_cast hcard

/-- **Totally ramified p-valuations, residue degree.** If `V` is a p-valuation of p-rank `d` and
`|x| ^ d = |p|` for some `x : K`, then the residue field of `V` has `p` elements. -/
theorem natCard_residueField_eq_of_valuation_pow_eq (h : IsPValuation p d V) {x : K}
    (hx : V.valuation x ^ d = V.valuation p) : Nat.card (ResidueField V) = p := by
  obtain ⟨f, hf0, -, hf⟩ := h.exists_card_residueField_eq_pow
  have hd := h.ncard_Ico_mul_eq hf
  have he := h.le_ncard_Ico_of_valuation_pow_eq hx
  -- `d ≤ e` and `e * f = d` force `f = 1`.
  have hf1 : f ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by omega) (h.rank_pos.trans_le he)
  rw [hf, le_antisymm hf1 hf0, pow_one]

/-- **Totally ramified p-valuations, ramification index.** If `V` is a p-valuation of p-rank `d`
and `|x| ^ d = |p|` for some `x : K`, then `V` has exactly `d` values in `[|p|, 1)`. -/
theorem ncard_Ico_eq_of_valuation_pow_eq (h : IsPValuation p d V) {x : K}
    (hx : V.valuation x ^ d = V.valuation p) : (Set.Ico (V.valuation p) 1).ncard = d := by
  simpa using h.ncard_Ico_mul_eq (f := 1) (by rw [h.natCard_residueField_eq_of_valuation_pow_eq hx,
    pow_one])

/-- **Unramified p-valuations, residue degree.** If `V` is a p-valuation of p-rank `d` whose
residue field has at least `p ^ d` elements, then it has exactly `p ^ d` elements. -/
theorem natCard_residueField_eq_of_pow_le (h : IsPValuation p d V)
    (hk : p ^ d ≤ Nat.card (ResidueField V)) : Nat.card (ResidueField V) = p ^ d := by
  obtain ⟨f, -, hfd, hf⟩ := h.exists_card_residueField_eq_pow
  rw [hf] at hk ⊢
  rw [le_antisymm hfd ((Nat.pow_le_pow_iff_right h.prime.one_lt).mp hk)]

/-- **Unramified p-valuations, ramification index.** If `V` is a p-valuation of p-rank `d` whose
residue field has at least `p ^ d` elements, then `|p|` is the only value of `V` in
`[|p|, 1)`. -/
theorem ncard_Ico_eq_one_of_pow_le (h : IsPValuation p d V)
    (hk : p ^ d ≤ Nat.card (ResidueField V)) : (Set.Ico (V.valuation p) 1).ncard = 1 :=
  (Nat.mul_eq_right h.rank_pos.ne').mp (h.ncard_Ico_mul_eq (h.natCard_residueField_eq_of_pow_le hk))

/-- **The value of `p` at a prime element.** If `π` generates the maximal ideal of a p-valuation
`V`, then `|p| = |π| ^ e`, where the ramification index `e` is the number of values of `V` in
`[|p|, 1)`. -/
theorem valuation_natCast_eq_pow_ncard (h : IsPValuation p d V) {π : V}
    (hπ : Ideal.span {π} = maximalIdeal V) :
    V.valuation (p : K) = V.valuation (π : K) ^ (Set.Ico (V.valuation p) 1).ncard := by
  -- Count with a prime generator `ϖ` of the maximal ideal of `V.valuation.valuationSubring`.
  have h' : IsPValuation p d V.valuation.valuationSubring := by
    rwa [ValuationSubring.valuationSubring_valuation]
  obtain ⟨ϖ, hϖp, hϖ⟩ := h'.exists_prime_span_eq_maximalIdeal
  have hS : (Set.range V.valuation ∩ Set.Ico (V.valuation (p : K)) 1).Finite := by
    rw [V.valuation_surjective.range_eq, Set.univ_inter]
    exact h.finite_Ico
  have hpe := V.valuation.map_eq_pow_ncard_range_inter_Ico hϖ.symm
    (by exact_mod_cast hϖp.ne_zero) h.valuation_natCast_lt_one.le hS
  rw [V.valuation_surjective.range_eq, Set.univ_inter] at hpe
  -- `π` and `ϖ` both have the largest value below `1`.
  rwa [le_antisymm (V.valuation_le_of_span_eq_maximalIdeal hπ
      (V.valuation.map_lt_one_of_maximalIdeal_eq_span hϖ.symm))
    (V.valuation.map_le_of_maximalIdeal_eq_span hϖ.symm
      (V.valuation_lt_one_of_span_eq_maximalIdeal hπ))] at hpe

end IsPValuation

/-- **Converse of `d = e · f`.** Let `K` have characteristic `0` and `p` be prime. If `V` has only
finitely many values in `[|p|, 1)`, `e` of them, and its residue field has `p ^ f` elements, then
`V` is a p-valuation of p-rank `e * f`. -/
theorem isPValuation_ncard_Ico_mul [CharZero K] (hp : p.Prime)
    (hS : (Set.Ico (V.valuation p) 1).Finite) (hf : Nat.card (ResidueField V) = p ^ f) :
    IsPValuation p ((Set.Ico (V.valuation p) 1).ncard * f) V := by
  have : Finite (ResidueField V) := finite_of_natCard_eq_pow hp.ne_zero hf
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
  have hc := V.natCard_quotient_span_singleton (a := p)
    (Nat.cast_ne_zero.mpr hp.ne_zero) hS
  rwa [hf, ← pow_mul, mul_comm] at hc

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

/-- A p-valuation of type `(e, f)` has prime parameter `p`. -/
theorem prime (h : IsPValuationOfType p e f V) : p.Prime :=
  let ⟨_, hV⟩ := h.exists_isPValuation
  hV.prime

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
