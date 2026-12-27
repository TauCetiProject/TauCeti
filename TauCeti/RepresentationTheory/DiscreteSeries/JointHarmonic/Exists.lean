/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Range
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Highest
public import TauCeti.Algebra.Ring.Int.Units
public import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.RelativeWeight
public import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.Basic.Complex.Basic

/-!
# Existence of joint harmonics

Let `n` rows `I` carry signs `s` and `n'` columns `I'` carry signs `t`, and let the doubled
parameters `l` of the rows and `m` of the columns, shifted by `γ` and `γ'`, match
(`TauCeti.DiscreteSeries.IsMatching` at a gap dominating both differences of the
numbers of rows and columns). Then a joint harmonic
(`TauCeti.IsJointHarmonic`) for these data exists: it is the product, over the finitely many
layers of the matching, of the minors of the matrix of variables along the layers. A row `r`
occurs in the layers at the levels below the absolute value of its relative weight
`TauCeti.fockRelWeight s t γ l r`, always paired with its matched column, so the product is
nonzero, termwise harmonic for the rows and for the columns, and `K`-highest for the rows
of the weight of the lowest `K`-type of `l` shifted by `-γ + n'/2`, and for the columns of
the weight of the lowest `K`-type of `m` shifted by `-γ' + n/2`.

## Main results

* `TauCeti.DiscreteSeries.IsMatching.exists_isJointHarmonic_of_gap_bounds`: for a matching
  at any gap dominating both card differences, a joint harmonic exists over any field `K`
  with `2 ≠ 0`.
* `TauCeti.DiscreteSeries.IsMatching.exists_isJointHarmonic`: the specialisation of the
  general existence theorem to the cubic gap `500 (n + n')³` over `ℂ`.

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.
* A. Paul, *First occurrence for the dual pairs `(U(p,q), U(r,s))`*,
  Canad. J. Math. 51 (1999), 636–657.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean`, declarations
`New.IsMatch.isLayering` and `New.IsMatch.exists_isJointHarmonic`. There the column action is the
contragredient of the one here, so matched relative weights there are opposite; here they agree
(`TauCeti.DiscreteSeries.IsMatching.fockRelWeight_eq`). The layers there are sets of
variables of the Fock datum; here a layer is a set of rows, and the product of its minors is
formed with `Matrix.mvPolynomialMinor`.
-/

public section

namespace TauCeti

open Finset Fintype MvPolynomial Matrix

variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {gap : ℕ} {s : I → ℤˣ} {t : I' → ℤˣ} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}
  {K : Type*} [Field K] [NeZero (2 : K)]

namespace DiscreteSeries.IsMatching

/-- The Boolean sign of an index: `true` for the sign `1` and `false` for the sign `-1`.
This is the sign function of `TauCeti.IsJointHarmonic` for unit signs. -/
private def boolSign {J : Type*} (s : J → ℤˣ) (a : J) : Bool := decide (s a = 1)

/-- Two Boolean signs are equal exactly when the unit signs are equal. -/
private theorem boolSign_eq_boolSign_iff {J J' : Type*} {s : J → ℤˣ} {t : J' → ℤˣ}
    {a : J} {c : J'} : boolSign s a = boolSign t c ↔ s a = t c :=
  decide_eq_decide.trans Int.units_eq_one_iff_eq_one_iff_eq

/-- The product of two unit signs is `1` if the Boolean signs agree, and `-1` otherwise. -/
private theorem units_mul_eq_ite_boolSign {J J' : Type*} (s : J → ℤˣ) (t : J' → ℤˣ)
    (a : J) (c : J') :
    ((s a * t c : ℤˣ) : ℤ) = if boolSign s a = boolSign t c then 1 else -1 := by
  simp only [boolSign_eq_boolSign_iff, Units.val_mul, Int.units_coe_mul_eq_ite]

attribute [local instance] Classical.propDecidable

/-- The rows of the layer at level `k` and sign pair `(u, v)` of a matching: the rows of
Boolean sign `u` that are matched with a column of Boolean sign `v` and whose relative
weight exceeds `k` in absolute value. -/
private noncomputable def layerRows (_hm : IsMatching gap s t γ' γ l m) (k : ℕ) (u v : Bool) :
    Finset I :=
  univ.filter fun r ↦ boolSign s r = u ∧
    (∃ c : I', IsMatchedPair s t γ' γ l m r c ∧ boolSign t c = v) ∧
    k < (fockRelWeight s t γ l r).natAbs

omit [DecidableEq I] [DecidableEq I'] in
private theorem mem_layerRows {hm : IsMatching gap s t γ' γ l m} {k : ℕ} {u v : Bool} {r : I} :
    r ∈ hm.layerRows k u v ↔ boolSign s r = u ∧
      (∃ c : I', IsMatchedPair s t γ' γ l m r c ∧ boolSign t c = v) ∧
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
      boolSign t (hm.layerCol k u v x) = v :=
  Classical.choose_spec (mem_layerRows.mp x.property).right.left

omit [DecidableEq I] [DecidableEq I'] in
private theorem layerRow_sign (hm : IsMatching gap s t γ' γ l m) {k : ℕ} {u v : Bool}
    (x : ↥(hm.layerRows k u v)) : boolSign s x.val = u :=
  (mem_layerRows.mp x.property).left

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
    MvPolynomial (I × I') K :=
  mvPolynomialMinor K (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) (hm.layerCol k u v)

omit [DecidableEq I] [DecidableEq I'] in
/-- **The columns of a layer.** They are the rows of the layer of the swapped matching at the same
level, with the two signs exchanged. The statements about the columns of a layer follow in this
way from those about its rows. -/
private theorem mem_range_layerCol (hm : IsMatching gap s t γ' γ l m) {k : ℕ} {u v : Bool}
    {c : I'} : c ∈ Set.range (hm.layerCol k u v) ↔ c ∈ hm.symm.layerRows k v u := by
  rw [mem_layerRows]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨hu, -, hk⟩ := mem_layerRows.1 x.property
    obtain ⟨h_pair, hv⟩ := hm.layerCol_spec k u v x
    rw [hm.symm.fockRelWeight_eq h_pair.symm] at hk
    exact ⟨hv, ⟨x, h_pair.symm, hu⟩, hk⟩
  · rintro ⟨hv, ⟨r, h_pair, hu⟩, hk⟩
    rw [← hm.symm.fockRelWeight_eq h_pair] at hk
    have hr : r ∈ hm.layerRows k u v := mem_layerRows.2 ⟨hu, ⟨c, h_pair.symm, hv⟩, hk⟩
    exact ⟨⟨r, hr⟩, (hm.layerCol_spec k u v ⟨r, hr⟩).1.right_eq_of_isMatchedPair
      hm.right.injective h_pair.symm⟩

omit [DecidableEq I] [DecidableEq I'] in
/-- **Membership closure for a layer.** A row of the same sign as a row of the layer is itself in
the layer if it lies further out in `l`, which means above for a layer of equal signs `u = v` and
below for a layer of unequal signs. -/
private theorem layerRows_closed (hm : IsMatching gap s t γ' γ l m)
    (hgap : card I - card I' ≤ gap) {k : ℕ} {u v : Bool} {a b : I}
    (hab : boolSign s a = boolSign s b)
    (h_out : 0 < (if u = v then 1 else -1 : ℤ) * (l a - l b)) (hb : b ∈ hm.layerRows k u v) :
    a ∈ hm.layerRows k u v := by
  obtain ⟨hu, ⟨c, h_pair, hv⟩, hk⟩ := mem_layerRows.1 hb
  obtain ⟨c', h_pair', h_sign', h_le⟩ := hm.exists_isMatchedPair_of_outer hgap h_pair
    (boolSign_eq_boolSign_iff.1 hab)
    (by rwa [units_mul_eq_ite_boolSign, hu, hv])
  exact mem_layerRows.2 ⟨hab.trans hu, ⟨c', h_pair', (boolSign_eq_boolSign_iff.2 h_sign').trans hv⟩,
    hk.trans_le h_le⟩

/-- **A minor with rows of one sign and columns of one sign is `K`-highest for the rows.** Let the
rows `f x` have the sign `u` and the columns `g x` the sign `v`, and let the set of the rows `f x`
contain with a row all rows of its sign further out in `l`: above if `u = v`, below if `u ≠ v`.
Then the minor on these rows and columns is `K`-highest, of the weight of the vacuum plus `1` on
its rows if `u = v`, and minus `1` on its rows if `u ≠ v`. -/
private theorem isKHighest_fockRowHom_mvPolynomialMinor {ε : I → Bool} {ε' : I' → Bool}
    {J : Type*} [Fintype J] [DecidableEq J] {f : J → I} {g : J → I'} {u v : Bool}
    (hf : ∀ x, ε (f x) = u) (hg : ∀ x, ε' (g x) = v)
    (hclosed : ∀ a b, ε a = ε b → 0 < (if u = v then 1 else -1 : ℤ) * (l a - l b) →
      b ∈ Set.range f → a ∈ Set.range f) :
    IsKHighest (fockRowHom K ε ε') ε l
      ((fun a ↦ ((#{c | ε a = ε' c} : K) - #{c | ε a ≠ ε' c}) / 2) +
        fun a ↦ if a ∈ Set.range f then (if u = v then (1 : K) else -1) else 0)
      (mvPolynomialMinor K f g) := by
  have h_one := isKHighest_fockRowHom_one (K := K) ε ε' l
  by_cases huv : u = v
  · have h := isKHighest_fockRowHom_mvPolynomialMinor_of_isEvenPair h_one
      (fun x y ↦ isEvenPair_iff.2 ((hf x).trans (huv.trans (hg y).symm)))
      fun a b hab hlt ↦ hclosed a b hab (by simpa [huv] using hlt)
    have h_weight : (Set.range f).indicator (1 : I → K) =
        fun a ↦ if a ∈ Set.range f then (if u = v then (1 : K) else -1) else 0 := by
      funext a
      simp [Set.indicator_apply, huv]
    rwa [h_weight] at h
  · have h := isKHighest_fockRowHom_mvPolynomialMinor_of_not_isEvenPair h_one
      (fun x y hxy ↦ huv ((hf x).symm.trans ((isEvenPair_iff.1 hxy).trans (hg y))))
      fun a b hab hlt ↦ hclosed b a hab.symm (by simpa [huv] using hlt)
    have h_weight : -(Set.range f).indicator (1 : I → K) =
        fun a ↦ if a ∈ Set.range f then (if u = v then (1 : K) else -1) else 0 := by
      funext a
      by_cases ha : a ∈ Set.range f <;> simp [ha, huv]
    rwa [sub_eq_add_neg, h_weight] at h

/-- **A layer minor is `K`-highest for the rows.** The minor along the layer at level `k`
and sign pair `(u, v)` of a matching is `K`-highest for the rows in the order of `l`, of
the weight of the vacuum plus `1` on the rows of the layer if `u = v`, and minus `1` on
the rows of the layer if `u ≠ v`. -/
private theorem layerMinor_isKHighest_rows
    (hm : IsMatching gap s t γ' γ l m) (hgap : card I - card I' ≤ gap) (k : ℕ) (u v : Bool) :
    IsKHighest (fockRowHom K (boolSign s) (boolSign t)) (boolSign s) l
      ((fun a ↦ ((#{c | boolSign s a = boolSign t c} : K) -
          #{c | boolSign s a ≠ boolSign t c}) / 2) +
        fun a ↦ if a ∈ hm.layerRows k u v then (if u = v then (1 : K) else -1) else 0)
      (hm.layerMinor k u v) := by
  have h_range (a : I) :
      a ∈ Set.range (fun x : ↥(hm.layerRows k u v) ↦ (x : I)) ↔ a ∈ hm.layerRows k u v := by
    simp
  have h := isKHighest_fockRowHom_mvPolynomialMinor (K := K) (l := l) hm.layerRow_sign
    (fun x ↦ (hm.layerCol_spec k u v x).2) fun a b hab h_out hb ↦
      (h_range a).2 (hm.layerRows_closed hgap hab h_out ((h_range b).1 hb))
  simpa only [layerMinor, h_range] using h

/-- **A layer minor is `K`-highest for the columns, in swapped form.** The transpose of
the minor along the layer at level `k` and sign pair `(u, v)` of a matching is `K`-highest
for the rows of the swapped problem, of the weight of the vacuum plus `1` on the columns
of the layer if `u = v`, and minus `1` there if `u ≠ v`. The columns of the layer are written as
the rows of the layer of the swapped matching. -/
private theorem layerMinor_isKHighest_swap
    (hm : IsMatching gap s t γ' γ l m) (hgap' : card I' - card I ≤ gap) (k : ℕ) (u v : Bool) :
    IsKHighest (fockRowHom K (boolSign t) (boolSign s)) (boolSign t) m
      ((fun c ↦ ((#{a | boolSign t c = boolSign s a} : K) -
          #{a | boolSign t c ≠ boolSign s a}) / 2) +
        fun c ↦ if c ∈ hm.symm.layerRows k v u then (if v = u then (1 : K) else -1) else 0)
      (mvPolynomialMinor K (hm.layerCol k u v)
        (fun x : ↥(hm.layerRows k u v) ↦ (x : I))) := by
  have h := isKHighest_fockRowHom_mvPolynomialMinor (K := K) (l := m)
    (fun x ↦ (hm.layerCol_spec k u v x).2) hm.layerRow_sign fun a b hab h_out hb ↦
      hm.mem_range_layerCol.2 (hm.symm.layerRows_closed hgap' hab h_out
        (hm.mem_range_layerCol.1 hb))
  simpa only [hm.mem_range_layerCol] using h

/-- The product of all layer minors of a matching, over all levels below the total
height and all sign pairs: the joint harmonic polynomial of the matching. -/
private noncomputable def jointHarmonicPoly
    (hm : IsMatching gap s t γ' γ l m) :
    MvPolynomial (I × I') K :=
  ∏ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
    (Finset.univ : Finset (Bool × Bool)),
    hm.layerMinor x.1 x.2.1 x.2.2

omit [DecidableEq I'] [NeZero (2 : K)] in
/-- At each level below the height of a row exactly one sign pair contributes to the
row layer sum, with the sign of the relative weight. -/
private theorem layerRows_sum_step (hm : IsMatching gap s t γ' γ l m)
    (hgap : card I - card I' ≤ gap) (a : I) (k : ℕ) :
    (∑ w : Bool × Bool,
      (if a ∈ hm.layerRows k w.1 w.2 then (if w.1 = w.2 then (1 : K) else -1) else 0)) =
    if k < (fockRelWeight s t γ l a).natAbs then ((fockRelWeight s t γ l a).sign : K)
      else 0 := by
  split_ifs with hk
  · obtain ⟨c₀, h_pair₀, h_sign₀⟩ := hm.exists_isMatchedPair_of_fockRelWeight_ne_zero hgap
      (Int.natAbs_pos.1 (Nat.zero_lt_of_lt hk))
    have h_mem (w : Bool × Bool) :
        a ∈ hm.layerRows k w.1 w.2 ↔ w = (boolSign s a, boolSign t c₀) := by
      rw [mem_layerRows, Prod.ext_iff]
      constructor
      · rintro ⟨h1, ⟨c, h_pair, h2⟩, -⟩
        obtain rfl := h_pair.right_eq_of_isMatchedPair hm.right.injective h_pair₀
        exact ⟨h1.symm, h2.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.symm, ⟨c₀, h_pair₀, h2.symm⟩, hk⟩
    simp only [h_mem, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← h_sign₀, units_mul_eq_ite_boolSign]
    split_ifs <;> simp
  · exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun h ↦ hk (mem_layerRows.1 h).2.2

omit [DecidableEq I'] [NeZero (2 : K)] in
/-- **The row layer sum.** Summing the signed layer contributions of a row `a` over all sign pairs
and all levels below a bound `N` for the height of `a` gives the relative weight of `a`: at each
level below the height exactly one sign pair contributes, with the sign of the relative
weight. -/
private theorem sum_layerRows_eq
    (hm : IsMatching gap s t γ' γ l m) (hgap : card I - card I' ≤ gap) (a : I) {N : ℕ}
    (hN : (fockRelWeight s t γ l a).natAbs ≤ N) :
    ∑ x ∈ Finset.range N ×ˢ (Finset.univ : Finset (Bool × Bool)),
        (if a ∈ hm.layerRows x.1 x.2.1 x.2.2 then
          (if x.2.1 = x.2.2 then (1 : K) else -1) else 0) =
      (fockRelWeight s t γ l a : K) := by
  refine (Finset.sum_product _ _ _).trans
    ((Finset.sum_congr rfl fun k _ ↦ hm.layerRows_sum_step hgap a k).trans ?_)
  rw [Finset.sum_range_ite_lt _ hN, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Int.cast_natCast, ← Int.cast_mul, mul_comm, Int.sign_mul_natAbs]

omit [DecidableEq I] [NeZero (2 : K)] in
/-- **The column layer sum.** Summing the signed layer contributions of a column `c`
over all levels and sign pairs gives the relative weight of `c` for the swapped
matching. This is the row layer sum of the swapped matching. -/
private theorem sum_layerCols_eq
    (hm : IsMatching gap s t γ' γ l m) (hgap' : card I' - card I ≤ gap) (c : I') :
    ∑ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)),
        (if c ∈ hm.symm.layerRows x.1 x.2.2 x.2.1 then
          (if x.2.2 = x.2.1 then (1 : K) else -1) else 0) =
      (fockRelWeight t s γ' m c : K) := by
  -- The height of `c` is that of its matched row.
  have hN : (fockRelWeight t s γ' m c).natAbs ≤ ∑ r, (fockRelWeight s t γ l r).natAbs := by
    by_cases h0 : fockRelWeight t s γ' m c = 0
    · simp [h0]
    · obtain ⟨r₀, h_pair₀, -⟩ := hm.symm.exists_isMatchedPair_of_fockRelWeight_ne_zero hgap' h0
      rw [← hm.symm.fockRelWeight_eq h_pair₀]
      exact Finset.single_le_sum (f := fun r ↦ (fockRelWeight s t γ l r).natAbs)
        (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)
  rw [← hm.symm.sum_layerRows_eq hgap' c hN]
  exact Finset.sum_equiv ((Equiv.refl ℕ).prodCongr (Equiv.prodComm Bool Bool)) (by simp)
    fun _ _ ↦ rfl

/-- **The product of the layer minors is `K`-highest for the rows**, of the weight of
the lowest `K`-type of `l`, shifted by `-γ + n' / 2`: the layer contributions of a row
sum to its relative weight, and the vacuum weight plus the relative weight is the
lowest `K`-type weight. -/
private theorem jointHarmonicPoly_isKHighest_rows
    (hm : IsMatching gap s t γ' γ l m) (hgap : card I - card I' ≤ gap) :
    IsKHighest (fockRowHom K (boolSign s) (boolSign t)) (boolSign s) l
      (fun a ↦ (lowestKType (boolSign s) l a : K) - γ + card I' / 2) (hm.jointHarmonicPoly) := by
  classical
  have hprod := isKHighest_fockRowHom_prod (K := K)
    (isKHighest_fockRowHom_one (K := K) (boolSign s) (boolSign t) l)
    ((Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)))
    (μ := fun x a ↦ if a ∈ hm.layerRows x.1 x.2.1 x.2.2 then
      (if x.2.1 = x.2.2 then (1 : K) else -1) else 0)
    (P := fun x ↦ hm.layerMinor x.1 x.2.1 x.2.2)
    (fun x _ ↦ hm.layerMinor_isKHighest_rows hgap x.1 x.2.1 x.2.2)
  have hweight : (fun a ↦ ((#{c | boolSign s a = boolSign t c} : K) -
        #{c | boolSign s a ≠ boolSign t c}) / 2) +
        ∑ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
            (Finset.univ : Finset (Bool × Bool)),
          (fun a ↦ if a ∈ hm.layerRows x.1 x.2.1 x.2.2 then
            (if x.2.1 = x.2.2 then (1 : K) else -1) else 0) =
      fun a ↦ (lowestKType (boolSign s) l a : K) - γ + card I' / 2 := by
    funext a
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [hm.sum_layerRows_eq hgap a (Finset.single_le_sum
      (f := fun r ↦ (fockRelWeight s t γ l r).natAbs) (fun r _ ↦ Nat.zero_le _)
      (Finset.mem_univ a))]
    exact (lowestKType_cast_eq_add_fockRelWeight s t γ l a).symm
  rwa [hweight] at hprod

omit [DecidableEq I'] [NeZero (2 : K)] in
/-- Renaming by the swap turns the joint harmonic polynomial into the product of the
transposed layer minors. -/
private theorem rename_swap_jointHarmonicPoly (hm : IsMatching gap s t γ' γ l m) :
    rename Prod.swap (hm.jointHarmonicPoly) =
      ∏ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
          (Finset.univ : Finset (Bool × Bool)),
        mvPolynomialMinor K (hm.layerCol x.1 x.2.1 x.2.2)
          (fun y : ↥(hm.layerRows x.1 x.2.1 x.2.2) ↦ (y : I)) := by
  unfold jointHarmonicPoly layerMinor
  rw [map_prod]
  exact Finset.prod_congr rfl fun x _ ↦ Matrix.rename_swap_mvPolynomialMinor _ _

omit [DecidableEq I] in
/-- The weight of the product of the layer minors for the columns is the lowest
`K`-type weight of `m`, shifted by `-γ' + n / 2`. -/
private theorem jointHarmonicPoly_cols_weight (hm : IsMatching gap s t γ' γ l m)
    (hgap' : card I' - card I ≤ gap) :
    (fun c ↦ ((#{a | boolSign t c = boolSign s a} : K) -
        #{a | boolSign t c ≠ boolSign s a}) / 2) +
        ∑ x ∈ (Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
            (Finset.univ : Finset (Bool × Bool)),
          (fun c ↦ if c ∈ hm.symm.layerRows x.1 x.2.2 x.2.1 then
            (if x.2.2 = x.2.1 then (1 : K) else -1) else 0) =
      fun c ↦ (lowestKType (boolSign t) m c : K) - γ' + card I / 2 := by
    funext c
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [hm.sum_layerCols_eq hgap' c]
    exact (lowestKType_cast_eq_add_fockRelWeight t s γ' m c).symm

/-- **The product of the layer minors is `K`-highest for the columns**, of the weight
of the lowest `K`-type of `m`, shifted by `-γ' + n / 2`. -/
private theorem jointHarmonicPoly_isKHighest_cols
    (hm : IsMatching gap s t γ' γ l m) (hgap' : card I' - card I ≤ gap) :
    IsKHighest (fockColHom K (boolSign s) (boolSign t)) (boolSign t) m
      (fun c ↦ (lowestKType (boolSign t) m c : K) - γ' + card I / 2) (hm.jointHarmonicPoly) := by
  classical
  rw [isKHighest_fockColHom_iff, hm.rename_swap_jointHarmonicPoly]
  have hprod := isKHighest_fockRowHom_prod (K := K)
    (isKHighest_fockRowHom_one (K := K) (boolSign t) (boolSign s) m)
    ((Finset.range (∑ r, (fockRelWeight s t γ l r).natAbs)) ×ˢ
      (Finset.univ : Finset (Bool × Bool)))
    (μ := fun x c ↦ if c ∈ hm.symm.layerRows x.1 x.2.2 x.2.1 then
      (if x.2.2 = x.2.1 then (1 : K) else -1) else 0)
    (P := fun x ↦ mvPolynomialMinor K (hm.layerCol x.1 x.2.1 x.2.2)
      (fun y : ↥(hm.layerRows x.1 x.2.1 x.2.2) ↦ (y : I)))
    (fun x _ ↦ hm.layerMinor_isKHighest_swap hgap' x.1 x.2.1 x.2.2)
  rwa [hm.jointHarmonicPoly_cols_weight hgap'] at hprod

/-- The variables `(a, c)` such that `c` is matched with a row of the sign of `a`, and `a` is
matched with a column of the sign of `c`. All variables of the layer minors have this form. -/
private def matchedVars (s : I → ℤˣ) (t : I' → ℤˣ) (γ γ' : ℤ) (l : I → ℤ) (m : I' → ℤ) :
    Set (I × I') :=
  {p | (∃ r, IsMatchedPair s t γ' γ l m r p.2 ∧ boolSign s p.1 = boolSign s r) ∧
    ∃ d, IsMatchedPair s t γ' γ l m p.1 d ∧ boolSign t p.2 = boolSign t d}

omit [DecidableEq I] [DecidableEq I'] in
/-- Two rows with variables of `matchedVars` in one column have the same sign: all rows matched with
this column have the same sign. -/
private theorem boolSign_eq_of_mem_matchedVars_rows (a b : I) (c : I')
    (ha : (a, c) ∈ matchedVars s t γ γ' l m) (hb : (b, c) ∈ matchedVars s t γ γ' l m) :
    boolSign s a = boolSign s b := by
  obtain ⟨⟨r, h_pair, h_sign⟩, -⟩ := ha
  obtain ⟨⟨r', h_pair', h_sign'⟩, -⟩ := hb
  have h : t c * s r' = t c * s r := h_pair'.mul_eq_iff_pos.2 (h_pair.mul_eq_iff_pos.1 rfl)
  exact h_sign.trans ((boolSign_eq_boolSign_iff.2 (mul_left_cancel h).symm).trans h_sign'.symm)

omit [DecidableEq I] [DecidableEq I'] in
/-- Two columns with variables of `matchedVars` in one row have the same sign: all columns matched
with this row have the same sign. -/
private theorem boolSign_eq_of_mem_matchedVars_cols (a : I) (c d : I')
    (hc : (a, c) ∈ matchedVars s t γ γ' l m) (hd : (a, d) ∈ matchedVars s t γ γ' l m) :
    boolSign t c = boolSign t d := by
  obtain ⟨-, r, h_pair, h_sign⟩ := hc
  obtain ⟨-, r', h_pair', h_sign'⟩ := hd
  have h : s a * t r' = s a * t r :=
    h_pair'.symm.mul_eq_iff_pos.2 (h_pair.symm.mul_eq_iff_pos.1 rfl)
  exact h_sign.trans ((boolSign_eq_boolSign_iff.2 (mul_left_cancel h).symm).trans h_sign'.symm)

omit [DecidableEq I'] [NeZero (2 : K)] in
/-- The product of the layer minors is a polynomial in the variables `matchedVars`: the rows of a
layer have one sign, its columns have one sign, and they are matched with each other. -/
private theorem jointHarmonicPoly_mem_supported (hm : IsMatching gap s t γ' γ l m) :
    hm.jointHarmonicPoly ∈ MvPolynomial.supported K (matchedVars s t γ γ' l m) := by
  classical
  unfold jointHarmonicPoly layerMinor
  refine (MvPolynomial.supported K _).prod_mem fun w _ ↦
    MvPolynomial.supported_mono ?_ (Matrix.mvPolynomialMinor_mem_supported _ _)
  rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  obtain ⟨hx, hx'⟩ := hm.layerCol_spec w.1 w.2.1 w.2.2 x
  obtain ⟨hy, hy'⟩ := hm.layerCol_spec w.1 w.2.1 w.2.2 y
  exact ⟨⟨y, hy, (hm.layerRow_sign x).trans (hm.layerRow_sign y).symm⟩, _, hx, hy'.trans hx'.symm⟩

omit [DecidableEq I'] [NeZero (2 : K)] in
/-- The product of the layer minors is nonzero: every layer minor is a nonzero
determinant, since its rows and columns are injective. -/
private theorem jointHarmonicPoly_ne_zero
    (hm : IsMatching gap s t γ' γ l m) :
    hm.jointHarmonicPoly ≠ (0 : MvPolynomial (I × I') K) := by
  classical
  unfold jointHarmonicPoly
  rw [Finset.prod_ne_zero_iff]
  intro x _
  exact Matrix.mvPolynomialMinor_ne_zero (R := K) Subtype.val_injective
    (hm.layerCol_injective x.1 x.2.1 x.2.2)

/-- **Existence of joint harmonics, general gap and field.** A matching between the
row parameters `l` and the column parameters `m` at a gap dominating both differences
of the numbers of rows and columns admits a joint harmonic over any field `K` with
`2 ≠ 0`: a nonzero polynomial in the variables `z a c` which is termwise harmonic and
`K`-highest for the rows of the lowest `K`-type weight of `l` shifted by `-γ + n'/2`,
and for the columns of the lowest `K`-type weight of `m` shifted by `-γ' + n/2`, for
the Boolean signs recording whether the unit signs are `1`. -/
theorem exists_isJointHarmonic_of_gap_bounds
    (hm : IsMatching gap s t γ' γ l m) (hgap : card I - card I' ≤ gap)
    (hgap' : card I' - card I ≤ gap) :
    ∃ Φ, IsJointHarmonic K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) γ γ' l m Φ := by
  classical
  exact ⟨hm.jointHarmonicPoly, hm.jointHarmonicPoly_ne_zero,
    isRowTermwiseHarmonic_of_mem_supported boolSign_eq_of_mem_matchedVars_rows
      hm.jointHarmonicPoly_mem_supported,
    isColTermwiseHarmonic_of_mem_supported boolSign_eq_of_mem_matchedVars_cols
      hm.jointHarmonicPoly_mem_supported,
    hm.jointHarmonicPoly_isKHighest_rows hgap, hm.jointHarmonicPoly_isKHighest_cols hgap'⟩

/-- **Existence of joint harmonics.** A matching between the row parameters `l` and
the column parameters `m` at the cubic gap `500 (n + n')³` admits a joint harmonic
over `ℂ`: a nonzero polynomial in the variables `z a c` which is termwise harmonic and
`K`-highest for the rows of the lowest `K`-type weight of `l` shifted by `-γ + n'/2`,
and for the columns of the lowest `K`-type weight of `m` shifted by `-γ' + n/2`, for
the Boolean signs recording whether the unit signs are `1`. -/
theorem exists_isJointHarmonic
    (hm : IsMatching (500 * (card I + card I') ^ 3) s t γ' γ l m) :
    ∃ Φ, IsJointHarmonic ℂ (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) γ γ' l m Φ := by
  have h : card I + card I' ≤ 500 * (card I + card I') ^ 3 :=
    (Nat.le_self_pow three_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact hm.exists_isJointHarmonic_of_gap_bounds
    (((Nat.sub_le _ _).trans (Nat.le_add_right _ _)).trans h)
    (((Nat.sub_le _ _).trans (Nat.le_add_left _ _)).trans h)

end DiscreteSeries.IsMatching

end TauCeti
