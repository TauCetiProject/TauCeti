/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Highest
public import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.RelativeWeight
public import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.Basic.Complex.Basic

/-!
# Existence of joint harmonics

Let `n` rows `I` carry signs `s` and `n'` columns `I'` carry signs `t`, and let the doubled
parameters `l` of the rows and `m` of the columns, shifted by `γ` and `γ'`, match
(`TauCeti.DiscreteSeries.IsMatching` at the gap `500 (n + n')³`). Then a joint harmonic
(`TauCeti.IsJointHarmonic`) for these data exists: it is the product, over the finitely many
layers of the matching, of the minors of the matrix of variables along the layers. A row `r`
occurs in the layers at the levels below the absolute value of its relative weight
`TauCeti.fockRelWeight s t γ l r`, always paired with its matched column, so the product is
nonzero, termwise harmonic for the rows and for the columns, and `K`-highest of the weights
of the two lowest `K`-types.

The sign wrappers `rowSign` and `colSign` are the `decide` forms of the unit signs, and
`jointHarmonicPoly` and `layerMinor` are plain definitions; a few proofs unfold these
definitionally, and each such step is flagged by a comment where it occurs.

## Main results

* `TauCeti.DiscreteSeries.IsMatching.exists_isMatchedPair_of_fockRelWeight_ne_zero`: a row of
  nonzero relative weight is matched, and the sign of its relative weight is the product of
  the signs of the row and of its matched column.
* `TauCeti.DiscreteSeries.IsMatching.exists_isMatchedPair_of_outer`: a row of the same sign
  lying further out in the order of `l`, in the direction of the sign of the relative weight,
  is matched with a column of the same sign, and its relative weight is at least as large in
  absolute value.
* `TauCeti.DiscreteSeries.IsMatching.exists_isJointHarmonic`: for matching parameters, a
  joint harmonic exists.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean`, declarations
`New.IsMatch.exists_isMatchedPair_of_relWeight_ne_zero`,
`New.IsMatch.exists_isMatchedPair_of_outer`, `New.IsMatch.isLayering` and
`New.IsMatch.exists_isJointHarmonic`. There the column action is the contragredient of the
one here, so matched relative weights there are opposite; here they agree
(`TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq`). The layers there are sets of
variables of the Fock datum; here a layer is a set of rows, and the product of its minors is
formed with `Matrix.mvPolynomialMinor`.
-/

public section

namespace TauCeti

open Finset Fintype MvPolynomial Matrix

variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {gap : ℕ} {s : I → ℤˣ} {t : I' → ℤˣ} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}

/-- An integer `w ≠ 0` with `0 < u * w` for a unit `u = ±1` has sign `u`. -/
private theorem sign_eq_of_units_mul_pos {u : ℤˣ} {w : ℤ}
    (h : 0 < (u : ℤ) * w) : w.sign = (u : ℤ) := by
  rcases Int.units_eq_one_or u with h1 | h1
  · have hu : (u : ℤ) = 1 := by simp [h1]
    rw [hu] at h ⊢
    exact Int.sign_eq_one_of_pos (by simpa using h)
  · have hu : (u : ℤ) = -1 := by simp [h1]
    rw [hu] at h ⊢
    exact Int.sign_eq_neg_one_of_neg (by simpa using h)

namespace DiscreteSeries.IsMatching

omit [DecidableEq I] [DecidableEq I'] in
/-- **A row of nonzero relative weight is matched.** Let the parameters `l` of the rows and
`m` of the columns match, with gap at least `card I - card I'` in the sense that
`card I - card I' ≤ gap`. If the relative weight `TauCeti.fockRelWeight s t γ l r` of a row
`r` is nonzero, then `r` is matched with a column `c`, and the sign of its relative weight
is the product `s r * t c` of the signs of the row and the column. -/
theorem exists_isMatchedPair_of_fockRelWeight_ne_zero
    (hm : IsMatching gap s t γ' γ l m) (hgap : card I - card I' ≤ gap)
    {r : I} (h_ne : fockRelWeight s t γ l r ≠ 0) :
    ∃ c : I', IsMatchedPair s t γ' γ l m r c ∧
      ((s r * t c : ℤˣ) : ℤ) = (fockRelWeight s t γ l r).sign := by
  classical
  obtain ⟨c, h_pair⟩ | h_free := hm.left_matched_or_central r
  · refine ⟨c, h_pair, ?_⟩
    have h_large : (card I' : ℤ) - card I <
        ((s r * t c : ℤˣ) : ℤ) * shiftedEntry γ (card I') l r := by
      have h2 := (isMatchedPair_iff.1 h_pair).2
      rw [(isMatchedPair_iff.1 h_pair).1] at h2
      have h3 := lt_of_le_of_lt (le_abs_self ((card I' : ℤ) - card I)) h2
      rw [Units.val_mul] at h3 ⊢
      rwa [mul_comm ((t c : ℤˣ) : ℤ) ((s r : ℤˣ) : ℤ)] at h3
    have h_sign : 0 ≤ ((s r * t c : ℤˣ) : ℤ) * fockRelWeight s t γ l r :=
      hm.symm.units_mul_fockRelWeight_nonneg r (s r * t c) hgap h_large
    have hu0 : ((s r * t c : ℤˣ) : ℤ) ≠ 0 := by
      rcases Int.units_eq_one_or (s r * t c) with h | h <;> simp [h]
    have h_pos : 0 < ((s r * t c : ℤˣ) : ℤ) * fockRelWeight s t γ l r :=
      lt_of_le_of_ne h_sign (Ne.symm (mul_ne_zero hu0 h_ne))
    exact (sign_eq_of_units_mul_pos h_pos).symm
  · -- A central row has relative weight of both signs, hence zero.
    have h1 : (card I' : ℤ) - card I < (1 : ℤˣ) * shiftedEntry γ (card I') l r := by
      simp only [Units.val_one, one_mul]
      have h := abs_lt.1 h_free
      linarith [h.1]
    have h_nonneg : 0 ≤ fockRelWeight s t γ l r := by
      have h := hm.symm.units_mul_fockRelWeight_nonneg r 1 hgap h1
      simpa using h
    have h2 : (card I' : ℤ) - card I < (-1 : ℤˣ) * shiftedEntry γ (card I') l r := by
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
      have h := abs_lt.1 h_free
      linarith [h.2]
    have h_nonpos : fockRelWeight s t γ l r ≤ 0 := by
      have h := hm.symm.units_mul_fockRelWeight_nonneg r (-1) hgap h2
      simpa using h
    exact absurd (le_antisymm h_nonpos h_nonneg) h_ne

omit [DecidableEq I] [DecidableEq I'] in
/-- **Rows further out are matched.** Let the parameters `l` of the rows and `m` of the
columns match, with `card I - card I' ≤ gap`. Let the row `r` be matched with the column
`c` and have nonzero relative weight. A row `r'` of the same sign that lies further out in
`l`, in the direction of the sign `s r * t c` of the variable `(r, c)`, is matched with a
column of the sign of `c`, and its relative weight is at least as large in absolute value. -/
theorem exists_isMatchedPair_of_outer
    (hm : IsMatching gap s t γ' γ l m) (hgap : card I - card I' ≤ gap)
    {r r' : I} {c : I'} (h_pair : IsMatchedPair s t γ' γ l m r c)
    (h_ne : fockRelWeight s t γ l r ≠ 0) (h_row : s r' = s r)
    (h_out : 0 < ((s r * t c : ℤˣ) : ℤ) * (l r' - l r)) :
    ∃ c' : I', IsMatchedPair s t γ' γ l m r' c' ∧ t c' = t c ∧
      (fockRelWeight s t γ l r).natAbs ≤ (fockRelWeight s t γ l r').natAbs := by
  classical
  -- The lowest `K`-type is dominant: on rows of one sign it is antitone in `l`, and the
  -- relative weight differs from it by a term depending only on the sign.
  have h_dom : ∀ a b : I, s a = s b → l b < l a →
      fockRelWeight s t γ l b ≤ fockRelWeight s t γ l a := by
    intro a b hab hlt
    have hpar : ∀ x y : I, Even (l x - l y) := by
      intro x y
      obtain ⟨k, hk⟩ := hm.left.parity x
      obtain ⟨k', hk'⟩ := hm.left.parity y
      exact ⟨k - k', by omega⟩
    have h := isKDominant_iff.1 (isKDominant_lowestKType s hm.left.injective hpar) a b hab
      (by simpa using hlt)
    have hcard : #{c : I' | s b ≠ t c} = #{c : I' | s a ≠ t c} := by rw [hab]
    simp only [fockRelWeight_def]
    omega
  obtain ⟨c₀, h_pair₀, h_sign₀⟩ := hm.exists_isMatchedPair_of_fockRelWeight_ne_zero hgap h_ne
  obtain rfl : c = c₀ := (h_pair₀.right_eq_of_isMatchedPair hm.right.injective h_pair).symm
  -- The signed relative weight moves monotonically in the direction of its sign.
  have h_mono : ((s r * t c : ℤˣ) : ℤ) * fockRelWeight s t γ l r ≤
      ((s r * t c : ℤˣ) : ℤ) * fockRelWeight s t γ l r' := by
    rcases Int.units_eq_one_or (s r * t c) with h | h
    · have hu : ((s r * t c : ℤˣ) : ℤ) = 1 := by simp [h]
      rw [hu] at h_out ⊢
      simp only [one_mul] at h_out ⊢
      exact h_dom r' r h_row (by omega)
    · have hu : ((s r * t c : ℤˣ) : ℤ) = -1 := by simp [h]
      rw [hu] at h_out ⊢
      simp only [neg_mul, one_mul] at h_out ⊢
      exact neg_le_neg (h_dom r r' h_row.symm (by omega))
  have h_pos : 0 < ((s r * t c : ℤˣ) : ℤ) * fockRelWeight s t γ l r := by
    rw [h_sign₀, Int.sign_mul_self_eq_abs]
    exact abs_pos.2 h_ne
  have h_ne' : fockRelWeight s t γ l r' ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at h_mono
    exact absurd (h_mono.trans_lt h_pos) (lt_irrefl _)
  obtain ⟨c', h_pair', h_sign'⟩ := hm.exists_isMatchedPair_of_fockRelWeight_ne_zero hgap h_ne'
  have h_pos' : 0 < ((s r * t c : ℤˣ) : ℤ) * fockRelWeight s t γ l r' := h_pos.trans_le h_mono
  have h_sign_eq : (fockRelWeight s t γ l r').sign = (fockRelWeight s t γ l r).sign :=
    (sign_eq_of_units_mul_pos h_pos').trans h_sign₀
  refine ⟨c', h_pair', ?_, ?_⟩
  · -- Both matched columns give the same sign product, and `s r' = s r`.
    have h_prod : ((s r' * t c' : ℤˣ) : ℤ) = ((s r * t c : ℤˣ) : ℤ) := by
      rw [h_sign', h_sign_eq, h_sign₀]
    have h_eq : s r' * t c' = s r * t c := Units.ext h_prod
    rw [h_row] at h_eq
    exact mul_left_cancel h_eq
  · have h_abs : |(fockRelWeight s t γ l r : ℤ)| ≤ |(fockRelWeight s t γ l r' : ℤ)| := by
      have e1 : |(fockRelWeight s t γ l r : ℤ)| =
          ((s r * t c : ℤˣ) : ℤ) * fockRelWeight s t γ l r := by
        rw [h_sign₀]
        exact (Int.sign_mul_self_eq_abs _).symm
      have e2 : |(fockRelWeight s t γ l r' : ℤ)| =
          ((s r * t c : ℤˣ) : ℤ) * fockRelWeight s t γ l r' := by
        rw [h_sign₀, ← h_sign_eq]
        exact (Int.sign_mul_self_eq_abs _).symm
      rw [e1, e2]
      exact h_mono
    have e3 : ((fockRelWeight s t γ l r).natAbs : ℤ) = |(fockRelWeight s t γ l r : ℤ)| := by
      simp
    have e4 : ((fockRelWeight s t γ l r').natAbs : ℤ) = |(fockRelWeight s t γ l r' : ℤ)| := by
      simp
    refine Int.ofNat_le.1 ?_
    rw [e3, e4]
    exact h_abs


/-- The Boolean sign of a row: `true` for the sign `1` and `false` for the sign `-1`. This is
the sign function of `TauCeti.IsJointHarmonic` for the unit signs `s`. -/
private def rowSign (s : I → ℤˣ) (a : I) : Bool := decide (s a = 1)

/-- The Boolean sign of a column: `true` for the sign `1` and `false` for the sign `-1`. -/
private def colSign (t : I' → ℤˣ) (c : I') : Bool := decide (t c = 1)

/-- Two unit signs are equal if and only if their Boolean signs are equal. -/
private theorem decide_units_eq_iff {u v : ℤˣ} :
    (decide (u = 1) = decide (v = 1)) ↔ u = v := by
  rcases Int.units_eq_one_or u with h | h <;>
    rcases Int.units_eq_one_or v with h' | h' <;> simp [h, h']

/-- A unit sign is `1` or `-1` according to its Boolean sign. -/
private theorem units_eq_of_decide_eq {u : ℤˣ} {b : Bool} (h : decide (u = 1) = b) :
    u = if b then 1 else -1 := by
  by_cases hb : b = true
  · have hu : u = 1 := by
      have h2 : decide (u = 1) = true := by rw [h, hb]
      rwa [decide_eq_true_eq] at h2
    simp [hu, hb]
  · have hb2 : b = false := by cases b <;> simp_all
    have hu : u = -1 := by
      have h2 : decide (u = 1) = false := by rw [h, hb2]
      rw [decide_eq_false_iff_not] at h2
      rcases Int.units_eq_one_or u with h1 | h1
      · exact absurd h1 h2
      · exact h1
    simp [hu, hb2]

/-- The product of a sign with the absolute value of an integer is the integer. -/
private theorem natAbs_mul_sign (w : ℤ) : (w.natAbs : ℤ) * w.sign = w := by
  have e : (w.natAbs : ℤ) = |w| := by simp
  rcases lt_trichotomy w 0 with h | h | h
  · rw [e, abs_of_neg h, Int.sign_eq_neg_one_of_neg h]; ring
  · rw [h]; simp
  · rw [e, abs_of_pos h, Int.sign_eq_one_of_pos h, mul_one]

omit [DecidableEq I] [DecidableEq I'] in
/-- The gap `500 (n + n')³` of a matching dominates the difference of the numbers of rows
and columns. -/
private theorem card_sub_le : card I - card I' ≤ 500 * (card I + card I') ^ 3 := by
  rcases Nat.eq_zero_or_pos (card I + card I') with h | h
  · have h0 : card I = 0 := (Nat.add_eq_zero_iff.1 h).1
    simp [h0]
  · calc card I - card I' ≤ card I + card I' := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
      _ = (card I + card I') * 1 := (mul_one _).symm
      _ ≤ (card I + card I') * (500 * (card I + card I') ^ 2) :=
          Nat.mul_le_mul_left _ (by
            have hn : 1 ≤ (card I + card I') ^ 2 := Nat.one_le_pow 2 _ h
            omega)
      _ = 500 * (card I + card I') ^ 3 := by ring

omit [DecidableEq I] [DecidableEq I'] in
/-- The gap `500 (n + n')³` of a matching dominates the difference of the numbers of columns
and rows. -/
private theorem card_sub_le' : card I' - card I ≤ 500 * (card I + card I') ^ 3 := by
  rcases Nat.eq_zero_or_pos (card I + card I') with h | h
  · have h0 : card I' = 0 := (Nat.add_eq_zero_iff.1 h).2
    simp [h0]
  · calc card I' - card I ≤ card I + card I' := (Nat.sub_le _ _).trans (Nat.le_add_left _ _)
      _ = (card I + card I') * 1 := (mul_one _).symm
      _ ≤ (card I + card I') * (500 * (card I + card I') ^ 2) :=
          Nat.mul_le_mul_left _ (by
            have hn : 1 ≤ (card I + card I') ^ 2 := Nat.one_le_pow 2 _ h
            omega)
      _ = 500 * (card I + card I') ^ 3 := by ring

omit [DecidableEq I] in
/-- The lowest `K`-type depends on the signs only through their equality pattern, so the
Boolean signs and the unit signs give the same lowest `K`-type. -/
private theorem lowestKType_rowSign (a : I) :
    lowestKType (rowSign s) l a = lowestKType s l a := by
  have h2r : twoRhoOn l (fun i j ↦ rowSign s i = rowSign s j) a =
      twoRhoOn l (fun i j ↦ s i = s j) a := by
    rw [twoRhoOn_def, twoRhoOn_def]
    congr 1
    · exact_mod_cast congrArg Finset.card
        (Finset.filter_congr (fun b _ ↦ and_congr decide_units_eq_iff Iff.rfl))
    · exact_mod_cast congrArg Finset.card
        (Finset.filter_congr (fun b _ ↦ and_congr decide_units_eq_iff Iff.rfl))
  rw [lowestKType_def, lowestKType_def, h2r]

omit [DecidableEq I'] in
/-- The lowest `K`-type of the columns for the Boolean signs and for the unit signs. -/
private theorem lowestKType_colSign (c : I') :
    lowestKType (colSign t) m c = lowestKType t m c := by
  have h2r : twoRhoOn m (fun i j ↦ colSign t i = colSign t j) c =
      twoRhoOn m (fun i j ↦ t i = t j) c := by
    rw [twoRhoOn_def, twoRhoOn_def]
    congr 1
    · exact_mod_cast congrArg Finset.card
        (Finset.filter_congr (fun b _ ↦ and_congr decide_units_eq_iff Iff.rfl))
    · exact_mod_cast congrArg Finset.card
        (Finset.filter_congr (fun b _ ↦ and_congr decide_units_eq_iff Iff.rfl))
  rw [lowestKType_def, lowestKType_def, h2r]

attribute [local instance] Classical.propDecidable

/-- The rows of the layer at level `k` and sign pair `(u, v)` of a matching: the rows of
Boolean sign `u` that are matched with a column of Boolean sign `v` and whose relative
weight exceeds `k` in absolute value. -/
private noncomputable def layerRows (_hm : IsMatching gap s t γ' γ l m) (k : ℕ) (u v : Bool) :
    Finset I :=
  univ.filter fun r ↦ rowSign s r = u ∧
    (∃ c : I', IsMatchedPair s t γ' γ l m r c ∧ colSign t c = v) ∧
    k < (fockRelWeight s t γ l r).natAbs

omit [DecidableEq I] [DecidableEq I'] in
private theorem mem_layerRows {hm : IsMatching gap s t γ' γ l m} {k : ℕ} {u v : Bool} {r : I} :
    r ∈ hm.layerRows k u v ↔ rowSign s r = u ∧
      (∃ c : I', IsMatchedPair s t γ' γ l m r c ∧ colSign t c = v) ∧
      k < (fockRelWeight s t γ l r).natAbs := by
  simp [layerRows]

/-- The column matched with a row of a layer. -/
private noncomputable def layerCol (hm : IsMatching gap s t γ' γ l m) (k : ℕ) (u v : Bool)
    (x : ↥(hm.layerRows k u v)) : I' :=
  Classical.choose (mem_layerRows.mp x.property).right.left

omit [DecidableEq I] [DecidableEq I'] in
private theorem layerCol_spec (hm : IsMatching gap s t γ' γ l m) (k : ℕ) (u v : Bool)
    (x : ↥(hm.layerRows k u v)) :
    IsMatchedPair s t γ' γ l m x.val (hm.layerCol k u v x) ∧
      colSign t (hm.layerCol k u v x) = v :=
  Classical.choose_spec (mem_layerRows.mp x.property).right.left

omit [DecidableEq I] [DecidableEq I'] in
private theorem layerRow_sign (hm : IsMatching gap s t γ' γ l m) {k : ℕ} {u v : Bool}
    (x : ↥(hm.layerRows k u v)) : rowSign s x.val = u :=
  (mem_layerRows.mp x.property).left

omit [DecidableEq I] [DecidableEq I'] in
private theorem layerRow_level (hm : IsMatching gap s t γ' γ l m) {k : ℕ} {u v : Bool}
    (x : ↥(hm.layerRows k u v)) : k < (fockRelWeight s t γ l x.val).natAbs :=
  (mem_layerRows.mp x.property).right.right

omit [DecidableEq I] [DecidableEq I'] in
private theorem layerCol_injective (hm : IsMatching gap s t γ' γ l m) (k : ℕ) (u v : Bool) :
    Function.Injective (hm.layerCol k u v) := by
  intro x y hxy
  have hx := (hm.layerCol_spec k u v x).1
  have hy := (hm.layerCol_spec k u v y).1
  rw [hxy] at hx
  exact Subtype.ext (hx.left_eq_of_isMatchedPair hm.left.injective hy)

/-- The minor of the matrix of variables along a layer of a matching. -/
private noncomputable def layerMinor (hm : IsMatching gap s t γ' γ l m) (k : ℕ) (u v : Bool) :
    MvPolynomial (I × I') ℂ :=
  mvPolynomialMinor ℂ (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) (hm.layerCol k u v)


/-- **A layer minor is `K`-highest for the rows.** The minor along the layer at level `k`
and sign pair `(u, v)` of a matching is `K`-highest for the rows in the order of `l`, of
the weight of the vacuum plus `1` on the rows of the layer if `u = v`, and minus `1` on
the rows of the layer if `u ≠ v`. -/
private theorem layerMinor_isKHighest_rows
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) (k : ℕ) (u v : Bool) :
    IsKHighest (fockRowHom ℂ (rowSign s) (colSign t)) (rowSign s) l
      ((fun a ↦ ((#{c | rowSign s a = colSign t c} : ℂ) -
          #{c | rowSign s a ≠ colSign t c}) / 2) +
        fun a ↦ if a ∈ hm.layerRows k u v then (if u = v then (1 : ℂ) else -1) else 0)
      (hm.layerMinor k u v) := by
  classical
  by_cases huv : u = v
  · have heven : ∀ x y : ↥(hm.layerRows k u v),
        IsEvenPair (rowSign s) (colSign t) ((x : I), hm.layerCol k u v y) := by
      intro x y
      refine isEvenPair_iff.2 ?_
      -- The even-pair predicate on the literal pair `(↑x, layerCol y)` reduces, by
      -- definition of the pair projections, to this equality of signs.
      change rowSign s (x : I) = colSign t (hm.layerCol k u v y)
      rw [hm.layerRow_sign x, (hm.layerCol_spec k u v y).2, huv]
    have hclosed : ∀ a b : I, rowSign s a = rowSign s b → l b < l a →
        b ∈ Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) →
        a ∈ Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) := by
      intro a b hab hlt hb
      obtain ⟨x, hx⟩ := hb
      have hx' : (x : I) = b := hx
      subst hx'
      have hne : fockRelWeight s t γ l (x : I) ≠ 0 :=
        Int.natAbs_pos.1 (lt_of_le_of_lt (Nat.zero_le k) (hm.layerRow_level x))
      have hprod : ((s (x : I) * t (hm.layerCol k u v x) : ℤˣ) : ℤ) = 1 := by
        rw [units_eq_of_decide_eq (hm.layerRow_sign x),
          units_eq_of_decide_eq (hm.layerCol_spec k u v x).2, ← huv]
        cases u <;> simp
      obtain ⟨c', h_pair', h_sign', h_le⟩ := hm.exists_isMatchedPair_of_outer card_sub_le
        (hm.layerCol_spec k u v x).1 hne (decide_units_eq_iff.1 hab)
        (by rw [hprod, one_mul]; exact sub_pos.2 hlt)
      refine ⟨⟨a, ?_⟩, rfl⟩
      rw [mem_layerRows]
      refine ⟨hab.trans (hm.layerRow_sign x), ⟨c', h_pair', ?_⟩,
        (hm.layerRow_level x).trans_le h_le⟩
      -- `colSign t` is `decide (t · = 1)` by definition.
      change decide (t c' = 1) = v
      rw [h_sign']
      exact (hm.layerCol_spec k u v x).2
    have h := isKHighest_fockRowHom_mvPolynomialMinor_of_isEvenPair (K := ℂ)
      (isKHighest_fockRowHom_one (K := ℂ) (rowSign s) (colSign t) l) heven hclosed
    have hweight : (fun a ↦ ((#{c | rowSign s a = colSign t c} : ℂ) -
          #{c | rowSign s a ≠ colSign t c}) / 2) +
          (Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I))).indicator 1 =
        (fun a ↦ ((#{c | rowSign s a = colSign t c} : ℂ) -
          #{c | rowSign s a ≠ colSign t c}) / 2) +
          fun a ↦ if a ∈ hm.layerRows k u v then (if u = v then (1 : ℂ) else -1) else 0 := by
      funext a
      by_cases ha : a ∈ hm.layerRows k u v
      · have hmem : a ∈ Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) := ⟨⟨a, ha⟩, rfl⟩
        rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_mem hmem, Pi.one_apply, ite_eq_left ha,
          ite_eq_left huv]
      · have hnmem : a ∉ Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) := by
          rintro ⟨x, hx⟩
          have hx' : (x : I) = a := hx
          exact ha (hx' ▸ x.property)
        rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_notMem hnmem, ite_eq_right ha]
    rwa [hweight] at h
  · have hodd : ∀ x y : ↥(hm.layerRows k u v),
        ¬ IsEvenPair (rowSign s) (colSign t) ((x : I), hm.layerCol k u v y) := by
      intro x y hxy
      apply huv
      have hxy' : rowSign s (x : I) = colSign t (hm.layerCol k u v y) := isEvenPair_iff.1 hxy
      rw [hm.layerRow_sign x, (hm.layerCol_spec k u v y).2] at hxy'
      exact hxy'
    have hclosed : ∀ a b : I, rowSign s a = rowSign s b → l b < l a →
        a ∈ Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) →
        b ∈ Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) := by
      intro a b hab hlt ha
      obtain ⟨x, hx⟩ := ha
      have hx' : (x : I) = a := hx
      subst hx'
      have hne : fockRelWeight s t γ l (x : I) ≠ 0 :=
        Int.natAbs_pos.1 (lt_of_le_of_lt (Nat.zero_le k) (hm.layerRow_level x))
      have hprod : ((s (x : I) * t (hm.layerCol k u v x) : ℤˣ) : ℤ) = -1 := by
        rw [units_eq_of_decide_eq (hm.layerRow_sign x),
          units_eq_of_decide_eq (hm.layerCol_spec k u v x).2]
        cases u <;> cases v <;> simp_all
      obtain ⟨c', h_pair', h_sign', h_le⟩ := hm.exists_isMatchedPair_of_outer card_sub_le
        (hm.layerCol_spec k u v x).1 hne (decide_units_eq_iff.1 hab.symm)
        (by rw [hprod]; simp; omega)
      refine ⟨⟨b, ?_⟩, rfl⟩
      rw [mem_layerRows]
      refine ⟨hab.symm.trans (hm.layerRow_sign x), ⟨c', h_pair', ?_⟩,
        (hm.layerRow_level x).trans_le h_le⟩
      -- `colSign t` is `decide (t · = 1)` by definition.
      change decide (t c' = 1) = v
      rw [h_sign']
      exact (hm.layerCol_spec k u v x).2
    have h := isKHighest_fockRowHom_mvPolynomialMinor_of_not_isEvenPair (K := ℂ)
      (isKHighest_fockRowHom_one (K := ℂ) (rowSign s) (colSign t) l) hodd hclosed
    have hweight : (fun a ↦ ((#{c | rowSign s a = colSign t c} : ℂ) -
          #{c | rowSign s a ≠ colSign t c}) / 2) -
          (Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I))).indicator 1 =
        (fun a ↦ ((#{c | rowSign s a = colSign t c} : ℂ) -
          #{c | rowSign s a ≠ colSign t c}) / 2) +
          fun a ↦ if a ∈ hm.layerRows k u v then (if u = v then (1 : ℂ) else -1) else 0 := by
      funext a
      by_cases ha : a ∈ hm.layerRows k u v
      · have hmem : a ∈ Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) := ⟨⟨a, ha⟩, rfl⟩
        rw [Pi.sub_apply, Pi.add_apply, Set.indicator_of_mem hmem, Pi.one_apply, ite_eq_left ha,
          ite_eq_right huv, sub_eq_add_neg]
      · have hnmem : a ∉ Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) := by
          rintro ⟨x, hx⟩
          have hx' : (x : I) = a := hx
          exact ha (hx' ▸ x.property)
        rw [Pi.sub_apply, Pi.add_apply, Set.indicator_of_notMem hnmem, ite_eq_right ha, sub_zero,
          add_zero]
    rwa [hweight] at h


/-- **A layer minor is `K`-highest for the columns, in swapped form.** The transpose of
the minor along the layer at level `k` and sign pair `(u, v)` of a matching is `K`-highest
for the rows of the swapped problem, of the weight of the vacuum plus `1` on the columns
in the range of the layer if `u = v`, and minus `1` there if `u ≠ v`. -/
private theorem layerMinor_isKHighest_swap
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) (k : ℕ) (u v : Bool) :
    IsKHighest (fockRowHom ℂ (colSign t) (rowSign s)) (colSign t) m
      ((fun c ↦ ((#{a | colSign t c = rowSign s a} : ℂ) -
          #{a | colSign t c ≠ rowSign s a}) / 2) +
        fun c ↦ if c ∈ Set.range (hm.layerCol k u v) then (if u = v then (1 : ℂ) else -1)
          else 0)
      (mvPolynomialMinor ℂ (hm.layerCol k u v)
        (fun x : ↥(hm.layerRows k u v) ↦ (x : I))) := by
  classical
  by_cases huv : u = v
  · have heven : ∀ x y : ↥(hm.layerRows k u v),
        IsEvenPair (colSign t) (rowSign s) (hm.layerCol k u v x, (y : I)) := by
      intro x y
      refine isEvenPair_iff.2 ?_
      -- The even-pair predicate on the literal pair `(layerCol x, ↑y)` reduces, by
      -- definition of the pair projections, to this equality of signs.
      change colSign t (hm.layerCol k u v x) = rowSign s (y : I)
      rw [(hm.layerCol_spec k u v x).2, hm.layerRow_sign y, huv]
    have hclosed : ∀ a b : I', colSign t a = colSign t b → m b < m a →
        b ∈ Set.range (hm.layerCol k u v) → a ∈ Set.range (hm.layerCol k u v) := by
      intro a b hab hlt hb
      obtain ⟨x, hx⟩ := hb
      subst hx
      have hspec : colSign t (hm.layerCol k u v x) = v := (hm.layerCol_spec k u v x).2
      have hne : fockRelWeight t s γ' m (hm.layerCol k u v x) ≠ 0 := by
        have heq : fockRelWeight s t γ l (x : I) =
            fockRelWeight t s γ' m (hm.layerCol k u v x) :=
          hm.symm.fockRelWeight_eq (hm.layerCol_spec k u v x).1.symm
        rw [← heq]
        exact Int.natAbs_pos.1 (lt_of_le_of_lt (Nat.zero_le k) (hm.layerRow_level x))
      have hprod : ((t (hm.layerCol k u v x) * s (x : I) : ℤˣ) : ℤ) = 1 := by
        rw [units_eq_of_decide_eq hspec, units_eq_of_decide_eq (hm.layerRow_sign x), ← huv]
        cases u <;> simp
      obtain ⟨r', h_pair', h_sign', h_le⟩ := hm.symm.exists_isMatchedPair_of_outer
        card_sub_le' (hm.layerCol_spec k u v x).1.symm hne (decide_units_eq_iff.1 hab)
        (by rw [hprod, one_mul]; exact sub_pos.2 hlt)
      have hmem : r' ∈ hm.layerRows k u v := by
        rw [mem_layerRows]
        refine ⟨?_, ⟨a, h_pair'.symm, ?_⟩, ?_⟩
        · have h1 : rowSign s r' = rowSign s (x : I) := by
            -- `rowSign s` is `decide (s · = 1)` by definition.
            change decide (s r' = 1) = decide (s (x : I) = 1)
            rw [h_sign']
          exact h1.trans (hm.layerRow_sign x)
        · have hta : t a = t (hm.layerCol k u v x) := decide_units_eq_iff.1 hab
          -- `colSign t` is `decide (t · = 1)` by definition.
          change decide (t a = 1) = v
          rw [hta]
          exact hspec
        · have heq1 : fockRelWeight s t γ l (x : I) =
              fockRelWeight t s γ' m (hm.layerCol k u v x) :=
            hm.symm.fockRelWeight_eq (hm.layerCol_spec k u v x).1.symm
          have heq2 : fockRelWeight s t γ l r' = fockRelWeight t s γ' m a :=
            hm.symm.fockRelWeight_eq h_pair'
          have h1 := hm.layerRow_level x
          rw [heq1] at h1
          have h2 := h1.trans_le h_le
          rwa [← heq2] at h2
      exact ⟨⟨r', hmem⟩, (hm.layerCol_spec k u v ⟨r', hmem⟩).1.right_eq_of_isMatchedPair
        hm.right.injective h_pair'.symm⟩
    have h := isKHighest_fockRowHom_mvPolynomialMinor_of_isEvenPair (K := ℂ)
      (isKHighest_fockRowHom_one (K := ℂ) (colSign t) (rowSign s) m) heven hclosed
    have hweight : (fun c ↦ ((#{a | colSign t c = rowSign s a} : ℂ) -
          #{a | colSign t c ≠ rowSign s a}) / 2) +
          (Set.range (hm.layerCol k u v)).indicator 1 =
        (fun c ↦ ((#{a | colSign t c = rowSign s a} : ℂ) -
          #{a | colSign t c ≠ rowSign s a}) / 2) +
          fun c ↦ if c ∈ Set.range (hm.layerCol k u v) then (if u = v then (1 : ℂ) else -1)
            else 0 := by
      funext c
      by_cases hc : c ∈ Set.range (hm.layerCol k u v)
      · rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_mem hc, Pi.one_apply, ite_eq_left hc,
          ite_eq_left huv]
      · rw [Pi.add_apply, Pi.add_apply, Set.indicator_of_notMem hc, ite_eq_right hc]
    rwa [hweight] at h
  · have hodd : ∀ x y : ↥(hm.layerRows k u v),
        ¬ IsEvenPair (colSign t) (rowSign s) (hm.layerCol k u v x, (y : I)) := by
      intro x y hxy
      apply huv
      have hxy' : colSign t (hm.layerCol k u v x) = rowSign s (y : I) := isEvenPair_iff.1 hxy
      rw [(hm.layerCol_spec k u v x).2, hm.layerRow_sign y] at hxy'
      exact hxy'.symm
    have hclosed : ∀ a b : I', colSign t a = colSign t b → m b < m a →
        a ∈ Set.range (hm.layerCol k u v) → b ∈ Set.range (hm.layerCol k u v) := by
      intro a b hab hlt ha
      obtain ⟨x, hx⟩ := ha
      subst hx
      have hspec : colSign t (hm.layerCol k u v x) = v := (hm.layerCol_spec k u v x).2
      have hne : fockRelWeight t s γ' m (hm.layerCol k u v x) ≠ 0 := by
        have heq : fockRelWeight s t γ l (x : I) =
            fockRelWeight t s γ' m (hm.layerCol k u v x) :=
          hm.symm.fockRelWeight_eq (hm.layerCol_spec k u v x).1.symm
        rw [← heq]
        exact Int.natAbs_pos.1 (lt_of_le_of_lt (Nat.zero_le k) (hm.layerRow_level x))
      have hprod : ((t (hm.layerCol k u v x) * s (x : I) : ℤˣ) : ℤ) = -1 := by
        rw [units_eq_of_decide_eq hspec, units_eq_of_decide_eq (hm.layerRow_sign x)]
        cases v <;> cases u <;> simp_all
      obtain ⟨r', h_pair', h_sign', h_le⟩ := hm.symm.exists_isMatchedPair_of_outer
        card_sub_le' (hm.layerCol_spec k u v x).1.symm hne (decide_units_eq_iff.1 hab.symm)
        (by rw [hprod]; simp; omega)
      have hmem : r' ∈ hm.layerRows k u v := by
        rw [mem_layerRows]
        refine ⟨?_, ⟨b, h_pair'.symm, ?_⟩, ?_⟩
        · have h1 : rowSign s r' = rowSign s (x : I) := by
            -- `rowSign s` is `decide (s · = 1)` by definition.
            change decide (s r' = 1) = decide (s (x : I) = 1)
            rw [h_sign']
          exact h1.trans (hm.layerRow_sign x)
        · have htb : t b = t (hm.layerCol k u v x) := decide_units_eq_iff.1 hab.symm
          -- `colSign t` is `decide (t · = 1)` by definition.
          change decide (t b = 1) = v
          rw [htb]
          exact hspec
        · have heq1 : fockRelWeight s t γ l (x : I) =
              fockRelWeight t s γ' m (hm.layerCol k u v x) :=
            hm.symm.fockRelWeight_eq (hm.layerCol_spec k u v x).1.symm
          have heq2 : fockRelWeight s t γ l r' = fockRelWeight t s γ' m b :=
            hm.symm.fockRelWeight_eq h_pair'
          have h1 := hm.layerRow_level x
          rw [heq1] at h1
          have h2 := h1.trans_le h_le
          rwa [← heq2] at h2
      exact ⟨⟨r', hmem⟩, (hm.layerCol_spec k u v ⟨r', hmem⟩).1.right_eq_of_isMatchedPair
        hm.right.injective h_pair'.symm⟩
    have h := isKHighest_fockRowHom_mvPolynomialMinor_of_not_isEvenPair (K := ℂ)
      (isKHighest_fockRowHom_one (K := ℂ) (colSign t) (rowSign s) m) hodd hclosed
    have hweight : (fun c ↦ ((#{a | colSign t c = rowSign s a} : ℂ) -
          #{a | colSign t c ≠ rowSign s a}) / 2) -
          (Set.range (hm.layerCol k u v)).indicator 1 =
        (fun c ↦ ((#{a | colSign t c = rowSign s a} : ℂ) -
          #{a | colSign t c ≠ rowSign s a}) / 2) +
          fun c ↦ if c ∈ Set.range (hm.layerCol k u v) then (if u = v then (1 : ℂ) else -1)
            else 0 := by
      funext c
      by_cases hc : c ∈ Set.range (hm.layerCol k u v)
      · rw [Pi.sub_apply, Pi.add_apply, Set.indicator_of_mem hc, Pi.one_apply, ite_eq_left hc,
          ite_eq_right huv, sub_eq_add_neg]
      · rw [Pi.sub_apply, Pi.add_apply, Set.indicator_of_notMem hc, ite_eq_right hc, sub_zero,
          add_zero]
    rwa [hweight] at h


/-- The product of all layer minors of a matching, over all levels below the total
height and all sign pairs: the joint harmonic polynomial of the matching. -/
private noncomputable def jointHarmonicPoly
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    MvPolynomial (I × I') ℂ :=
  ∏ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
    (Finset.univ : Finset (Bool × Bool)),
    hm.layerMinor x.1 x.2.1 x.2.2

omit [DecidableEq I'] in
/-- **The row layer sum.** Summing the signed layer contributions of a row `a` over all
levels and sign pairs gives the relative weight of `a`: at each level below the height
of `a` exactly one sign pair contributes, with the sign of the relative weight. -/
private theorem sum_layerRows_eq
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) (a : I) :
    ∑ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)),
        (if a ∈ hm.layerRows x.1 x.2.1 x.2.2 then
          (if x.2.1 = x.2.2 then (1 : ℂ) else -1) else 0) =
      (fockRelWeight s t γ l a : ℂ) := by
  classical
  have hstep : ∀ k : ℕ, (∑ w : Bool × Bool,
        (if a ∈ hm.layerRows k w.1 w.2 then (if w.1 = w.2 then (1 : ℂ) else -1) else 0)) =
      if k < (fockRelWeight s t γ l a).natAbs then ((fockRelWeight s t γ l a).sign : ℂ)
        else 0 := by
    intro k
    by_cases hk : k < (fockRelWeight s t γ l a).natAbs
    · rw [ite_eq_left hk]
      have hne : fockRelWeight s t γ l a ≠ 0 :=
        Int.natAbs_pos.1 (lt_of_le_of_lt (Nat.zero_le k) hk)
      obtain ⟨c₀, h_pair₀, h_sign₀⟩ := hm.exists_isMatchedPair_of_fockRelWeight_ne_zero
        card_sub_le hne
      have hmem : ∀ u v : Bool, (a ∈ hm.layerRows k u v) ↔
          u = rowSign s a ∧ v = colSign t c₀ := by
        intro u v
        constructor
        · intro h
          have h1 := (mem_layerRows.1 h).1
          obtain ⟨c, h_pair, h2⟩ := (mem_layerRows.1 h).2.1
          have hcc : c = c₀ := h_pair.right_eq_of_isMatchedPair hm.right.injective h_pair₀
          exact ⟨h1.symm, (hcc ▸ h2).symm⟩
        · intro ⟨h1, h2⟩
          rw [mem_layerRows]
          exact ⟨h1.symm, ⟨c₀, h_pair₀, h2.symm⟩, hk⟩
      have hval : (if rowSign s a = colSign t c₀ then (1 : ℂ) else -1) =
          ((fockRelWeight s t γ l a).sign : ℂ) := by
        have h1 : s a = if rowSign s a then 1 else -1 := units_eq_of_decide_eq rfl
        have h2 : t c₀ = if colSign t c₀ then 1 else -1 := units_eq_of_decide_eq rfl
        rw [← h_sign₀, h1, h2]
        cases hb1 : rowSign s a <;> cases hb2 : colSign t c₀ <;> simp
      rw [Finset.sum_eq_single (rowSign s a, colSign t c₀)]
      -- Definitional: the index pair `(rowSign s a, colSign t c₀)` projects to its two signs.
      · change (if a ∈ hm.layerRows k (rowSign s a) (colSign t c₀) then
            (if rowSign s a = colSign t c₀ then (1 : ℂ) else -1) else 0) =
          ((fockRelWeight s t γ l a).sign : ℂ)
        rw [ite_eq_left ((hmem _ _).2 ⟨rfl, rfl⟩)]
        exact hval
      · intro w _ hw
        rw [ite_eq_right]
        intro hmemw
        exact hw (Prod.ext ((hmem w.1 w.2).1 hmemw).1 ((hmem w.1 w.2).1 hmemw).2)
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hk]
      apply Finset.sum_eq_zero
      intro w _
      rw [ite_eq_right]
      intro hmemw
      exact hk (mem_layerRows.1 hmemw).2.2
  have hNH : (fockRelWeight s t γ l a).natAbs ≤ ∑ r, (fockRelWeight s t γ l r).natAbs :=
    Finset.single_le_sum (s := Finset.univ) (f := fun r ↦ (fockRelWeight s t γ l r).natAbs)
      (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  have hsum : ∑ k ∈ Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs),
        (if k < (fockRelWeight s t γ l a).natAbs then ((fockRelWeight s t γ l a).sign : ℂ)
          else 0) =
      ((fockRelWeight s t γ l a).natAbs : ℂ) * ((fockRelWeight s t γ l a).sign : ℂ) := by
    have hsub : ∑ k ∈ Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs),
          (if k < (fockRelWeight s t γ l a).natAbs then ((fockRelWeight s t γ l a).sign : ℂ)
            else 0) =
        ∑ _k ∈ Finset.range (fockRelWeight s t γ l a).natAbs,
          ((fockRelWeight s t γ l a).sign : ℂ) := by
      trans ∑ k ∈ Finset.range (fockRelWeight s t γ l a).natAbs,
        (if k < (fockRelWeight s t γ l a).natAbs then ((fockRelWeight s t γ l a).sign : ℂ)
          else 0)
      · exact (Finset.sum_subset (Finset.range_mono hNH) (fun _k _ hk2 ↦ by
          rw [ite_eq_right]
          intro hklt
          exact hk2 (Finset.mem_range.2 hklt))).symm
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [ite_eq_left hk]
    rw [hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  trans ∑ k ∈ Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs),
    ∑ w : Bool × Bool, (if a ∈ hm.layerRows k w.1 w.2 then
      (if w.1 = w.2 then (1 : ℂ) else -1) else 0)
  · rw [Finset.sum_product]
  · rw [Finset.sum_congr rfl (fun k _ ↦ hstep k), hsum, ← Int.cast_natCast, ← Int.cast_mul,
      natAbs_mul_sign]

omit [DecidableEq I] in
/-- **The column layer sum.** Summing the signed layer contributions of a column `c`
over all levels and sign pairs gives the relative weight of `c` for the swapped
matching. -/
private theorem sum_layerCols_eq
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) (c : I') :
    ∑ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)),
        (if c ∈ Set.range (hm.layerCol x.1 x.2.1 x.2.2) then
          (if x.2.1 = x.2.2 then (1 : ℂ) else -1) else 0) =
      (fockRelWeight t s γ' m c : ℂ) := by
  classical
  have hstep : ∀ k : ℕ, (∑ w : Bool × Bool,
        (if c ∈ Set.range (hm.layerCol k w.1 w.2) then
          (if w.1 = w.2 then (1 : ℂ) else -1) else 0)) =
      if k < (fockRelWeight t s γ' m c).natAbs then ((fockRelWeight t s γ' m c).sign : ℂ)
        else 0 := by
    intro k
    by_cases hk : k < (fockRelWeight t s γ' m c).natAbs
    · rw [ite_eq_left hk]
      have hne : fockRelWeight t s γ' m c ≠ 0 :=
        Int.natAbs_pos.1 (lt_of_le_of_lt (Nat.zero_le k) hk)
      obtain ⟨r₀, h_pair₀, h_sign₀⟩ := hm.symm.exists_isMatchedPair_of_fockRelWeight_ne_zero
        card_sub_le' hne
      have hmem : ∀ u v : Bool, (c ∈ Set.range (hm.layerCol k u v)) ↔
          u = rowSign s r₀ ∧ v = colSign t c := by
        intro u v
        constructor
        · rintro ⟨x, hx⟩
          have hspec : IsMatchedPair s t γ' γ l m (x : I) c := by
            have h := (hm.layerCol_spec k u v x).1
            rwa [hx] at h
          have hxr : (x : I) = r₀ :=
            hspec.left_eq_of_isMatchedPair hm.left.injective h_pair₀.symm
          refine ⟨?_, ?_⟩
          · have h1 := hm.layerRow_sign x
            rw [hxr] at h1
            exact h1.symm
          · have h2 := (hm.layerCol_spec k u v x).2
            rw [hx] at h2
            exact h2.symm
        · intro ⟨h1, h2⟩
          have hmem : r₀ ∈ hm.layerRows k u v := by
            rw [mem_layerRows]
            refine ⟨h1.symm, ⟨c, h_pair₀.symm, h2.symm⟩, ?_⟩
            have heq : fockRelWeight s t γ l r₀ = fockRelWeight t s γ' m c :=
              hm.symm.fockRelWeight_eq h_pair₀
            rw [heq]
            exact hk
          exact ⟨⟨r₀, hmem⟩, (hm.layerCol_spec k u v ⟨r₀, hmem⟩).1.right_eq_of_isMatchedPair
            hm.right.injective h_pair₀.symm⟩
      have hval : (if rowSign s r₀ = colSign t c then (1 : ℂ) else -1) =
          ((fockRelWeight t s γ' m c).sign : ℂ) := by
        have h1 : t c = if colSign t c then 1 else -1 := units_eq_of_decide_eq rfl
        have h2 : s r₀ = if rowSign s r₀ then 1 else -1 := units_eq_of_decide_eq rfl
        rw [← h_sign₀, h1, h2]
        cases hb1 : colSign t c <;> cases hb2 : rowSign s r₀ <;> simp
      rw [Finset.sum_eq_single (rowSign s r₀, colSign t c)]
      -- Definitional: the index pair `(rowSign s r₀, colSign t c)` projects to its two signs.
      · change (if c ∈ Set.range (hm.layerCol k (rowSign s r₀) (colSign t c)) then
            (if rowSign s r₀ = colSign t c then (1 : ℂ) else -1) else 0) =
          ((fockRelWeight t s γ' m c).sign : ℂ)
        rw [ite_eq_left ((hmem _ _).2 ⟨rfl, rfl⟩)]
        exact hval
      · intro w _ hw
        rw [ite_eq_right]
        intro hmemw
        exact hw (Prod.ext ((hmem w.1 w.2).1 hmemw).1 ((hmem w.1 w.2).1 hmemw).2)
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hk]
      apply Finset.sum_eq_zero
      intro w _
      rw [ite_eq_right]
      rintro ⟨x, hx⟩
      have hspec : IsMatchedPair s t γ' γ l m (x : I) c := by
        have h := (hm.layerCol_spec k w.1 w.2 x).1
        rwa [hx] at h
      have heq : fockRelWeight s t γ l (x : I) = fockRelWeight t s γ' m c :=
        hm.symm.fockRelWeight_eq hspec.symm
      have h := hm.layerRow_level x
      rw [heq] at h
      exact hk h
  have hNH : (fockRelWeight t s γ' m c).natAbs ≤ ∑ r, (fockRelWeight s t γ l r).natAbs := by
    by_cases h0 : fockRelWeight t s γ' m c = 0
    · simp [h0]
    · obtain ⟨r₀, h_pair₀, -⟩ := hm.symm.exists_isMatchedPair_of_fockRelWeight_ne_zero
        card_sub_le' h0
      have heq : fockRelWeight s t γ l r₀ = fockRelWeight t s γ' m c :=
        hm.symm.fockRelWeight_eq h_pair₀
      rw [← heq]
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun r ↦ (fockRelWeight s t γ l r).natAbs) (fun r _ ↦ Nat.zero_le _)
        (Finset.mem_univ r₀)
  have hsum : ∑ k ∈ Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs),
        (if k < (fockRelWeight t s γ' m c).natAbs then ((fockRelWeight t s γ' m c).sign : ℂ)
          else 0) =
      ((fockRelWeight t s γ' m c).natAbs : ℂ) * ((fockRelWeight t s γ' m c).sign : ℂ) := by
    have hsub : ∑ k ∈ Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs),
          (if k < (fockRelWeight t s γ' m c).natAbs then ((fockRelWeight t s γ' m c).sign : ℂ)
            else 0) =
        ∑ _k ∈ Finset.range (fockRelWeight t s γ' m c).natAbs,
          ((fockRelWeight t s γ' m c).sign : ℂ) := by
      trans ∑ k ∈ Finset.range (fockRelWeight t s γ' m c).natAbs,
        (if k < (fockRelWeight t s γ' m c).natAbs then ((fockRelWeight t s γ' m c).sign : ℂ)
          else 0)
      · exact (Finset.sum_subset (Finset.range_mono hNH) (fun _k _ hk2 ↦ by
          rw [ite_eq_right]
          intro hklt
          exact hk2 (Finset.mem_range.2 hklt))).symm
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [ite_eq_left hk]
    rw [hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  trans ∑ k ∈ Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs),
    ∑ w : Bool × Bool, (if c ∈ Set.range (hm.layerCol k w.1 w.2) then
      (if w.1 = w.2 then (1 : ℂ) else -1) else 0)
  · rw [Finset.sum_product]
  · rw [Finset.sum_congr rfl (fun k _ ↦ hstep k), hsum, ← Int.cast_natCast, ← Int.cast_mul,
      natAbs_mul_sign]


/-- **The product of the layer minors is `K`-highest for the rows**, of the weight of
the lowest `K`-type of `l`, shifted by `-γ + n' / 2`: the layer contributions of a row
sum to its relative weight, and the vacuum weight plus the relative weight is the
lowest `K`-type weight. -/
private theorem jointHarmonicPoly_isKHighest_rows
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    IsKHighest (fockRowHom ℂ (rowSign s) (colSign t)) (rowSign s) l
      (fun a ↦ (lowestKType (rowSign s) l a : ℂ) - γ + card I' / 2) (hm.jointHarmonicPoly) := by
  classical
  have hprod := isKHighest_fockRowHom_prod (K := ℂ)
    (isKHighest_fockRowHom_one (K := ℂ) (rowSign s) (colSign t) l)
    ((Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)))
    (μ := fun x a ↦ if a ∈ hm.layerRows x.1 x.2.1 x.2.2 then
      (if x.2.1 = x.2.2 then (1 : ℂ) else -1) else 0)
    (P := fun x ↦ hm.layerMinor x.1 x.2.1 x.2.2)
    (fun x _ ↦ hm.layerMinor_isKHighest_rows x.1 x.2.1 x.2.2)
  have hweight : (fun a ↦ ((#{c | rowSign s a = colSign t c} : ℂ) -
        #{c | rowSign s a ≠ colSign t c}) / 2) +
        ∑ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
            (Finset.univ : Finset (Bool × Bool)),
          (fun a ↦ if a ∈ hm.layerRows x.1 x.2.1 x.2.2 then
            (if x.2.1 = x.2.2 then (1 : ℂ) else -1) else 0) =
      fun a ↦ (lowestKType (rowSign s) l a : ℂ) - γ + card I' / 2 := by
    funext a
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [hm.sum_layerRows_eq a]
    have hcard_eq : #{c : I' | rowSign s a = colSign t c} = #{c : I' | s a = t c} :=
      congrArg Finset.card (Finset.filter_congr (fun c _ ↦ decide_units_eq_iff))
    have hcard_ne : #{c : I' | rowSign s a ≠ colSign t c} = #{c : I' | s a ≠ t c} :=
      congrArg Finset.card (Finset.filter_congr (fun c _ ↦ not_congr decide_units_eq_iff))
    have hsum : (#{c : I' | s a = t c} : ℂ) + (#{c : I' | s a ≠ t c} : ℂ) =
        (card I' : ℂ) := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I'))
        (p := fun c ↦ s a = t c)
      exact_mod_cast h
    rw [hcard_eq, hcard_ne, lowestKType_rowSign a, fockRelWeight_def]
    push_cast
    rw [← hsum]
    ring
  rwa [hweight] at hprod

/-- **The product of the layer minors is `K`-highest for the columns**, of the weight
of the lowest `K`-type of `m`, shifted by `-γ' + n / 2`. -/
private theorem jointHarmonicPoly_isKHighest_cols
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    IsKHighest (fockColHom ℂ (rowSign s) (colSign t)) (colSign t) m
      (fun c ↦ (lowestKType (colSign t) m c : ℂ) - γ' + card I / 2) (hm.jointHarmonicPoly) := by
  classical
  have hren : rename Prod.swap (hm.jointHarmonicPoly) =
      ∏ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
          (Finset.univ : Finset (Bool × Bool)),
        mvPolynomialMinor ℂ (hm.layerCol x.1 x.2.1 x.2.2)
          (fun y : ↥(hm.layerRows x.1 x.2.1 x.2.2) ↦ (y : I)) := by
    -- `jointHarmonicPoly` is the displayed product by definition.
    change rename Prod.swap (∏ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
        (Finset.univ : Finset (Bool × Bool)), hm.layerMinor x.1 x.2.1 x.2.2) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro x _
    -- `layerMinor` is the displayed minor by definition.
    change rename Prod.swap (mvPolynomialMinor ℂ
        (fun y : ↥(hm.layerRows x.1 x.2.1 x.2.2) ↦ (y : I))
        (hm.layerCol x.1 x.2.1 x.2.2)) = _
    exact Matrix.rename_swap_mvPolynomialMinor _ _
  rw [isKHighest_fockColHom_iff, hren]
  have hprod := isKHighest_fockRowHom_prod (K := ℂ)
    (isKHighest_fockRowHom_one (K := ℂ) (colSign t) (rowSign s) m)
    ((Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)))
    (μ := fun x c ↦ if c ∈ Set.range (hm.layerCol x.1 x.2.1 x.2.2) then
      (if x.2.1 = x.2.2 then (1 : ℂ) else -1) else 0)
    (P := fun x ↦ mvPolynomialMinor ℂ (hm.layerCol x.1 x.2.1 x.2.2)
      (fun y : ↥(hm.layerRows x.1 x.2.1 x.2.2) ↦ (y : I)))
    (fun x _ ↦ hm.layerMinor_isKHighest_swap x.1 x.2.1 x.2.2)
  have hweight : (fun c ↦ ((#{a | colSign t c = rowSign s a} : ℂ) -
        #{a | colSign t c ≠ rowSign s a}) / 2) +
        ∑ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
            (Finset.univ : Finset (Bool × Bool)),
          (fun c ↦ if c ∈ Set.range (hm.layerCol x.1 x.2.1 x.2.2) then
            (if x.2.1 = x.2.2 then (1 : ℂ) else -1) else 0) =
      fun c ↦ (lowestKType (colSign t) m c : ℂ) - γ' + card I / 2 := by
    funext c
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [hm.sum_layerCols_eq c]
    have hcard_eq : #{a : I | colSign t c = rowSign s a} = #{a : I | s a = t c} :=
      congrArg Finset.card (Finset.filter_congr
        (fun a _ ↦ decide_units_eq_iff.trans eq_comm))
    have hcard_ne : #{a : I | colSign t c ≠ rowSign s a} = #{a : I | s a ≠ t c} :=
      congrArg Finset.card (Finset.filter_congr
        (fun a _ ↦ (not_congr decide_units_eq_iff).trans (not_congr eq_comm)))
    have hne2 : #{a : I | t c ≠ s a} = #{a : I | s a ≠ t c} :=
      congrArg Finset.card (Finset.filter_congr (fun a _ ↦ not_congr eq_comm))
    have hsum : (#{a : I | s a = t c} : ℂ) + (#{a : I | s a ≠ t c} : ℂ) =
        (card I : ℂ) := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
        (p := fun a ↦ s a = t c)
      exact_mod_cast h
    rw [hcard_eq, hcard_ne, lowestKType_colSign c, fockRelWeight_def, hne2]
    push_cast
    rw [← hsum]
    ring
  rwa [hweight] at hprod

omit [DecidableEq I'] in
/-- The support bound for a layer minor in the rows: every variable of the minor has
its column matched to a row of the same sign as its own row. -/
private theorem layerMinor_mem_supported_rows
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) (k : ℕ) (u v : Bool) :
    hm.layerMinor k u v ∈ MvPolynomial.supported ℂ
      {p : I × I' | ∃ r, IsMatchedPair s t γ' γ l m r p.2 ∧ rowSign s p.1 = rowSign s r} := by
  classical
  refine MvPolynomial.supported_mono ?_ (Matrix.mvPolynomialMinor_mem_supported _ _)
  rintro ⟨a, c⟩ ⟨ha, hc⟩
  obtain ⟨y, hy⟩ := ha
  obtain ⟨y', hy'⟩ := hc
  refine ⟨(y' : I), ?_, ?_⟩
  · have h := (hm.layerCol_spec k u v y').1
    rwa [hy'] at h
  -- The support set consists of pairs; the first projection of `(a, c)` is `a`,
    -- by definition of the pair projections.
  · change rowSign s a = rowSign s (y' : I)
    have hy'2 : (y : I) = a := hy
    have h1 : rowSign s a = u := by
      rw [← hy'2]
      exact hm.layerRow_sign y
    rw [h1, hm.layerRow_sign y']

omit [DecidableEq I'] in
/-- The support bound for a layer minor in the columns: every variable of the minor
has its row matched to a column of the same sign as its own column. -/
private theorem layerMinor_mem_supported_cols
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) (k : ℕ) (u v : Bool) :
    hm.layerMinor k u v ∈ MvPolynomial.supported ℂ
      {p : I × I' | ∃ c₀, IsMatchedPair s t γ' γ l m p.1 c₀ ∧ colSign t p.2 = colSign t c₀} := by
  classical
  refine MvPolynomial.supported_mono ?_ (Matrix.mvPolynomialMinor_mem_supported _ _)
  rintro ⟨a, c⟩ ⟨ha, hc⟩
  obtain ⟨y, hy⟩ := ha
  obtain ⟨y', hy'⟩ := hc
  refine ⟨hm.layerCol k u v y, ?_, ?_⟩
  · have hy'2 : (y : I) = a := hy
    have h := (hm.layerCol_spec k u v y).1
    rwa [hy'2] at h
  -- The support set consists of pairs; the second projection of `(a, c)` is `c`,
    -- by definition of the pair projections.
  · change colSign t c = colSign t (hm.layerCol k u v y)
    have h1 : colSign t c = v := by
      have h := (hm.layerCol_spec k u v y').2
      rwa [hy'] at h
    rw [h1, (hm.layerCol_spec k u v y).2]

omit [DecidableEq I] [DecidableEq I'] in
/-- Two rows whose variables share a column in the row support bound have the same
sign: the partner of the column is unique. -/
private theorem matched_signs_rows
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    ∀ a b c, (a, c) ∈ {p : I × I' | ∃ r, IsMatchedPair s t γ' γ l m r p.2 ∧
        rowSign s p.1 = rowSign s r} →
      (b, c) ∈ {p : I × I' | ∃ r, IsMatchedPair s t γ' γ l m r p.2 ∧
        rowSign s p.1 = rowSign s r} → rowSign s a = rowSign s b := by
  intro a b c ha hb
  obtain ⟨r₁, hp₁, hs₁⟩ := ha
  obtain ⟨r₂, hp₂, hs₂⟩ := hb
  have hp₁' : IsMatchedPair s t γ' γ l m r₁ c := hp₁
  have hp₂' : IsMatchedPair s t γ' γ l m r₂ c := hp₂
  have hs₁' : rowSign s a = rowSign s r₁ := hs₁
  have hs₂' : rowSign s b = rowSign s r₂ := hs₂
  have hrr : r₁ = r₂ := hp₁'.left_eq_of_isMatchedPair hm.left.injective hp₂'
  rw [hs₁', hs₂', hrr]

omit [DecidableEq I] [DecidableEq I'] in
/-- Two columns whose variables share a row in the column support bound have the same
sign: the partner of the row is unique. -/
private theorem matched_signs_cols
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    ∀ a c d, (a, c) ∈ {p : I × I' | ∃ c₀, IsMatchedPair s t γ' γ l m p.1 c₀ ∧
        colSign t p.2 = colSign t c₀} →
      (a, d) ∈ {p : I × I' | ∃ c₀, IsMatchedPair s t γ' γ l m p.1 c₀ ∧
        colSign t p.2 = colSign t c₀} → colSign t c = colSign t d := by
  intro a c d hc hd
  obtain ⟨c₁, hp₁, hs₁⟩ := hc
  obtain ⟨c₂, hp₂, hs₂⟩ := hd
  have hp₁' : IsMatchedPair s t γ' γ l m a c₁ := hp₁
  have hp₂' : IsMatchedPair s t γ' γ l m a c₂ := hp₂
  have hs₁' : colSign t c = colSign t c₁ := hs₁
  have hs₂' : colSign t d = colSign t c₂ := hs₂
  have hcc : c₁ = c₂ := hp₁'.right_eq_of_isMatchedPair hm.right.injective hp₂'
  rw [hs₁', hs₂', hcc]

omit [DecidableEq I'] in
/-- The product of the layer minors lies in the row support bound. -/
private theorem jointHarmonicPoly_mem_supported_rows
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    hm.jointHarmonicPoly ∈ MvPolynomial.supported ℂ
      {p : I × I' | ∃ r, IsMatchedPair s t γ' γ l m r p.2 ∧ rowSign s p.1 = rowSign s r} := by
  classical
  -- `jointHarmonicPoly` is the displayed product by definition.
  change (∏ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)), hm.layerMinor x.1 x.2.1 x.2.2) ∈ _
  exact (MvPolynomial.supported ℂ _).prod_mem
    (fun x _ ↦ hm.layerMinor_mem_supported_rows x.1 x.2.1 x.2.2)

omit [DecidableEq I'] in
/-- The product of the layer minors lies in the column support bound. -/
private theorem jointHarmonicPoly_mem_supported_cols
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    hm.jointHarmonicPoly ∈ MvPolynomial.supported ℂ
      {p : I × I' | ∃ c₀, IsMatchedPair s t γ' γ l m p.1 c₀ ∧ colSign t p.2 = colSign t c₀} := by
  classical
  -- `jointHarmonicPoly` is the displayed product by definition.
  change (∏ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)), hm.layerMinor x.1 x.2.1 x.2.2) ∈ _
  exact (MvPolynomial.supported ℂ _).prod_mem
    (fun x _ ↦ hm.layerMinor_mem_supported_cols x.1 x.2.1 x.2.2)

omit [DecidableEq I'] in
/-- The product of the layer minors is nonzero: every layer minor is a nonzero
determinant, since its rows and columns are injective. -/
private theorem jointHarmonicPoly_ne_zero
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    hm.jointHarmonicPoly ≠ 0 := by
  classical
  -- `jointHarmonicPoly` is the displayed product by definition.
  change (∏ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)), hm.layerMinor x.1 x.2.1 x.2.2) ≠ 0
  rw [Finset.prod_ne_zero_iff]
  intro x _
  exact Matrix.mvPolynomialMinor_ne_zero Subtype.val_injective
    (hm.layerCol_injective x.1 x.2.1 x.2.2)

/-- **Existence of joint harmonics.** A matching between the row parameters `l` and
the column parameters `m` at the cubic gap admits a joint harmonic: a nonzero
polynomial in the variables `z a c` which is termwise harmonic and `K`-highest of the
lowest `K`-type weight for both the rows and the columns, for the Boolean signs
recording whether the unit signs are `1`. -/
theorem exists_isJointHarmonic
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    ∃ Φ, IsJointHarmonic ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) γ γ' l m Φ := by
  classical
  exact ⟨hm.jointHarmonicPoly, hm.jointHarmonicPoly_ne_zero,
    isRowTermwiseHarmonic_of_mem_supported hm.matched_signs_rows
      hm.jointHarmonicPoly_mem_supported_rows,
    isColTermwiseHarmonic_of_mem_supported hm.matched_signs_cols
      hm.jointHarmonicPoly_mem_supported_cols,
    hm.jointHarmonicPoly_isKHighest_rows, hm.jointHarmonicPoly_isKHighest_cols⟩

end DiscreteSeries.IsMatching

end TauCeti
