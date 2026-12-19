/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Decreasing rearrangements of nonnegative null families

The decreasing rearrangement lists the values of a nonnegative null family in descending
order, with multiplicities. It is padded by zeros when only finitely many values are positive,
including for an empty index type. The characterization by finite superlevel sets avoids
choosing an enumeration of the original index type.

The positive entries of a family tending to zero along the cofinite filter correspond one-to-one
to the positive terms of its rearrangement (`TauCeti.exists_equiv_eq_decreasingRearrangement`).

For a family tending to zero along the cofinite filter, its rearrangement tends to zero
and bounds every finite product, and every finite sum, by the product or sum of the same number
of initial terms. This supplies ordered bounds for determinants with arbitrarily indexed rows, and
bounds the sum of a family by the sum of its rearrangement.

The positive superlevel sets of a null family are finite
(`TauCeti.finite_setOf_le_of_tendsto_cofinite_zero`).
A nonnegative family whose positive superlevel sets are finite attains its maximum off every
finite set with nonempty complement (`TauCeti.exists_notMem_forall_le_of_finite_superlevel`), so a
positive such family has a decreasing enumeration, padded by zeros
(`TauCeti.exists_antitone_enumeration`): an injection `c : ℕ ↪ ι ⊕ ℕ` whose range contains every
`Sum.inl i`, along which `Sum.elim a 0` is antitone. Unlike the rearrangement it keeps track of
the original indices, as needed to list the eigenvectors of a compact positive operator
(F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955, §§ 93–97). The last two results are
adapted from B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>),
`CKMA/Analysis/IntegralEquation/Mercer.lean`.
-/

public section

open Filter Finset Topology

/-- A family converging along the cofinite filter exceeds any level above its limit
at only finitely many indices. -/
theorem Filter.Tendsto.finite_setOf_lt {ι α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIciTopology α] {r : ι → α} {l a : α} (hr : Tendsto r cofinite (𝓝 l)) (ha : l < a) :
    {i | a < r i}.Finite := by
  simpa only [Filter.eventually_cofinite, not_le] using hr.eventually_le_const ha

namespace TauCeti

variable {ι : Type*} {r : ι → ℝ}

private def rearrangementBounds (r : ι → ℝ) (n : ℕ) : Set ℝ :=
  insert 0 {a | ∃ s : Finset ι, s.card = n + 1 ∧ ∀ i ∈ s, a ≤ r i}

/-- The decreasing rearrangement of a bounded nonnegative family, padded by zeros.
The term at `n` is the supremum of the lower bounds on `n + 1` distinct entries, together
with zero. For a null family, a positive rearranged term is attained by an entry. -/
noncomputable def decreasingRearrangement (r : ι → ℝ) (n : ℕ) : ℝ :=
  sSup (rearrangementBounds r n)

theorem decreasingRearrangement_def (r : ι → ℝ) (n : ℕ) :
    decreasingRearrangement r n =
      sSup (insert 0 {a | ∃ s : Finset ι, s.card = n + 1 ∧ ∀ i ∈ s, a ≤ r i}) := (rfl)

private theorem nonempty_rearrangementBounds (r : ι → ℝ) (n : ℕ) :
    (rearrangementBounds r n).Nonempty :=
  ⟨0, Set.mem_insert _ _⟩

private theorem bddAbove_rearrangementBounds (hr : BddAbove (Set.range r)) (n : ℕ) :
    BddAbove (rearrangementBounds r n) := by
  obtain ⟨M, hM⟩ := hr
  refine ⟨max 0 M, ?_⟩
  rintro a (rfl | ⟨s, hs, ha⟩)
  · exact le_max_left _ _
  · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
    exact (ha i hi).trans ((hM (Set.mem_range_self i)).trans (le_max_right _ _))

/-- For an unbounded family the supremum defining the rearrangement is junk, and every term is
zero. -/
@[simp]
theorem decreasingRearrangement_eq_zero_of_not_bddAbove
    (hr : ¬ BddAbove (Set.range r)) (n : ℕ) : decreasingRearrangement r n = 0 := by
  apply Real.sSup_of_not_bddAbove
  rintro ⟨M, hM⟩
  apply hr
  have hT : {i | M + 1 ≤ r i}.Finite := by
    by_contra hinf
    obtain ⟨s, hsT, hs⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have hmem : M + 1 ∈ rearrangementBounds r n :=
      Set.mem_insert_of_mem _ ⟨s, hs, fun i hi ↦ hsT hi⟩
    linarith [hM hmem]
  obtain ⟨B, hB⟩ := (hT.image r).bddAbove
  refine ⟨max (M + 1) B, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : M + 1 ≤ r i
  · exact (hB ⟨i, hi, rfl⟩).trans (le_max_right _ _)
  · exact (not_le.1 hi).le.trans (le_max_left _ _)

/-- Rearranged bounds are nonnegative, even when there are no indices. -/
theorem decreasingRearrangement_nonneg (n : ℕ) : 0 ≤ decreasingRearrangement r n :=
  Real.sSup_nonneg' ⟨0, Set.mem_insert _ _, le_rfl⟩

/-- A lower bound on `n + 1` distinct entries is bounded by the `n`-th rearranged entry. -/
theorem le_decreasingRearrangement (hr : BddAbove (Set.range r))
    {n : ℕ} {s : Finset ι} (hs : s.card = n + 1) {a : ℝ} (ha : ∀ i ∈ s, a ≤ r i) :
    a ≤ decreasingRearrangement r n :=
  le_csSup (bddAbove_rearrangementBounds hr n) (Set.mem_insert_of_mem _ ⟨s, hs, ha⟩)

/-- The rearrangement is antitone. -/
theorem antitone_decreasingRearrangement : Antitone (decreasingRearrangement r) := by
  by_cases hr : BddAbove (Set.range r)
  · intro m n hmn
    apply csSup_le (nonempty_rearrangementBounds r n)
    rintro a (rfl | ⟨s, hs, ha⟩)
    · exact decreasingRearrangement_nonneg m
    · obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (by omega : m + 1 ≤ s.card)
      exact le_decreasingRearrangement hr ht (fun i hi ↦ ha i (hts hi))
  · intro m n _
    rw [decreasingRearrangement_eq_zero_of_not_bddAbove hr,
      decreasingRearrangement_eq_zero_of_not_bddAbove hr]

/-- A finite set containing every entry larger than `a` bounds the rearrangement from its
cardinality onward. In particular finite support gives zero padding. -/
theorem decreasingRearrangement_le_of_card_le {a : ℝ} (ha : 0 ≤ a)
    {s : Finset ι} {n : ℕ} (hs : s.card ≤ n) (hr : ∀ i ∉ s, r i ≤ a) :
    decreasingRearrangement r n ≤ a := by
  apply csSup_le (nonempty_rearrangementBounds r n)
  rintro b (rfl | ⟨t, ht, hb⟩)
  · exact ha
  · obtain ⟨i, hit, his⟩ := exists_mem_notMem_of_card_lt_card (by omega : s.card < t.card)
    exact (hb i hit).trans (hr i his)

/-- The rearrangement of the zero family is zero. -/
@[simp]
theorem decreasingRearrangement_zero (n : ℕ) :
    decreasingRearrangement (0 : ι → ℝ) n = 0 := by
  apply le_antisymm
  · exact decreasingRearrangement_le_of_card_le le_rfl (s := ∅) (by simp) (by simp)
  · exact decreasingRearrangement_nonneg n

/-- Strict superlevels characterize the rearrangement, retaining repeated values and their
multiplicities. The threshold may be zero. -/
theorem lt_decreasingRearrangement_iff (hr : BddAbove (Set.range r)) {a : ℝ}
    (ha : 0 ≤ a) (n : ℕ) :
    a < decreasingRearrangement r n ↔
      ∃ s : Finset ι, s.card = n + 1 ∧ ∀ i ∈ s, a < r i := by
  classical
  rw [decreasingRearrangement, lt_csSup_iff (bddAbove_rearrangementBounds hr n)
    (nonempty_rearrangementBounds r n)]
  constructor
  · rintro ⟨b, rfl | ⟨s, hs, hb⟩, hab⟩
    · exact (ha.not_gt hab).elim
    · exact ⟨s, hs, fun i hi ↦ hab.trans_le (hb i hi)⟩
  · rintro ⟨s, hs, hsa⟩
    have hne : s.Nonempty := card_pos.mp (by omega : 0 < s.card)
    refine ⟨s.inf' hne r, Set.mem_insert_of_mem _ ⟨s, hs, fun i hi ↦ inf'_le _ hi⟩, ?_⟩
    exact (lt_inf'_iff hne).mpr hsa

/-- At most `n` entries exceed the `n`-th rearranged entry. -/
theorem card_le_of_forall_decreasingRearrangement_lt (hr : BddAbove (Set.range r)) {n : ℕ}
    {s : Finset ι} (hs : ∀ i ∈ s, decreasingRearrangement r n < r i) : s.card ≤ n := by
  by_contra! h
  obtain ⟨u, hu, hu'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  exact lt_irrefl _ ((lt_decreasingRearrangement_iff hr (decreasingRearrangement_nonneg n)
    n).mpr ⟨u, hu', fun i hi ↦ hs i (hu hi)⟩)

/-- Only finitely many entries exceed a given rearranged entry. -/
theorem finite_setOf_decreasingRearrangement_lt (hr : BddAbove (Set.range r)) (n : ℕ) :
    {i | decreasingRearrangement r n < r i}.Finite := by
  by_contra h
  obtain ⟨t, ht, ht'⟩ := Set.Infinite.exists_subset_card_eq h (n + 1)
  have := card_le_of_forall_decreasingRearrangement_lt hr fun i hi ↦ ht hi
  omega

/-- A finite strict superlevel set becomes an initial segment of the same cardinality.
Thus the rearrangement preserves multiplicities, including ties. -/
theorem setOf_lt_decreasingRearrangement {a : ℝ}
    (ha : 0 ≤ a) (hfin : {i | a < r i}.Finite) :
    {n | a < decreasingRearrangement r n} = Set.Iio hfin.toFinset.card := by
  classical
  have hr : BddAbove (Set.range r) := by
    refine ((hfin.image r).bddAbove.union (bddAbove_Iic (a := a))).mono ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : a < r i
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (le_of_not_gt hi)
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_Iio, lt_decreasingRearrangement_iff hr ha]
  constructor
  · rintro ⟨s, hs, hsa⟩
    have hsub : s ⊆ hfin.toFinset := fun i hi ↦ hfin.mem_toFinset.mpr (hsa i hi)
    have := card_le_card hsub
    omega
  · intro hn
    obtain ⟨s, hsub, hs⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hn)
    exact ⟨s, hs, fun i hi ↦ hfin.mem_toFinset.mp (hsub hi)⟩

/-- If only finitely many entries exceed the nonnegative level `a`, then for every level `c` the
family and its rearrangement have equally many entries in `(a, c]`. -/
theorem ncard_setOf_lt_sdiff_setOf_lt_decreasingRearrangement {a c : ℝ} (ha : 0 ≤ a)
    (hfin : {i | a < r i}.Finite) :
    ({n | a < decreasingRearrangement r n} \ {n | c < decreasingRearrangement r n}).ncard =
      ({i | a < r i} \ {i | c < r i}).ncard := by
  rcases lt_or_ge c a with hca | hac
  · rw [Set.sdiff_eq_empty.2 fun n hn ↦ hca.trans hn, Set.sdiff_eq_empty.2 fun i hi ↦ hca.trans hi,
      Set.ncard_empty, Set.ncard_empty]
  have hfin' : {i | c < r i}.Finite := hfin.subset fun i hi ↦ hac.trans_lt hi
  have hsub : {n | c < decreasingRearrangement r n} ⊆ {n | a < decreasingRearrangement r n} :=
    fun n hn ↦ hac.trans_lt hn
  have hsub' : {i | c < r i} ⊆ {i | a < r i} := fun i hi ↦ hac.trans_lt hi
  -- At a nonnegative level with finitely many entries above it, both superlevel sets have the
  -- same number of elements.
  have hcard {t : ℝ} (ht : 0 ≤ t) (htfin : {i | t < r i}.Finite) :
      {n | t < decreasingRearrangement r n}.ncard = {i | t < r i}.ncard := by
    rw [setOf_lt_decreasingRearrangement ht htfin, Set.ncard_eq_toFinset_card _ htfin]
    simp [Set.ncard_eq_toFinset_card']
  have hfinR : {n | a < decreasingRearrangement r n}.Finite := by
    rw [setOf_lt_decreasingRearrangement ha hfin]
    exact Set.finite_Iio _
  rw [Set.ncard_sdiff' hsub hfinR, Set.ncard_sdiff hsub' hfin', hcard ha hfin,
    hcard (ha.trans hac) hfin']

/-- Discarding entries that are not positive does not change the rearrangement: restricting `r`
to a set of indices containing every positive entry has the same rearrangement. -/
theorem decreasingRearrangement_comp_subtypeVal {S : Set ι}
    (hS : ∀ i, 0 < r i → i ∈ S) (n : ℕ) :
    decreasingRearrangement (fun i : S ↦ r i) n = decreasingRearrangement r n := by
  classical
  by_cases hr : BddAbove (Set.range r)
  swap
  · have hr' : ¬ BddAbove (Set.range fun i : S ↦ r i) := by
      rintro ⟨M, hM⟩
      refine hr ⟨max M 0, ?_⟩
      rintro _ ⟨i, rfl⟩
      by_cases hi : 0 < r i
      · exact (hM ⟨⟨i, hS i hi⟩, rfl⟩).trans (le_max_left _ _)
      · exact (not_lt.1 hi).trans (le_max_right _ _)
    rw [decreasingRearrangement_eq_zero_of_not_bddAbove hr,
      decreasingRearrangement_eq_zero_of_not_bddAbove hr']
  have hr' : BddAbove (Set.range fun i : S ↦ r i) :=
    hr.mono (Set.range_comp_subset_range _ r)
  -- Both rearrangements have the same strict superlevels at nonnegative thresholds.
  have key (a : ℝ) (ha : 0 ≤ a) :
      a < decreasingRearrangement (fun i : S ↦ r i) n ↔ a < decreasingRearrangement r n := by
    rw [lt_decreasingRearrangement_iff hr' ha, lt_decreasingRearrangement_iff hr ha]
    constructor
    · rintro ⟨t, ht, hta⟩
      exact ⟨t.map (Function.Embedding.subtype _), by rw [card_map, ht], by simpa using hta⟩
    · rintro ⟨t, ht, hta⟩
      have htS : ∀ i ∈ t, i ∈ S := fun i hi ↦ hS i (ha.trans_lt (hta i hi))
      refine ⟨t.subtype (· ∈ S), ?_, fun i hi ↦ hta i (mem_subtype.mp hi)⟩
      rw [card_subtype, filter_true_of_mem htS, ht]
  have h₀ := decreasingRearrangement_nonneg (r := fun i : S ↦ r i) n
  have h₁ := decreasingRearrangement_nonneg (r := r) n
  rcases lt_trichotomy (decreasingRearrangement (fun i : S ↦ r i) n)
    (decreasingRearrangement r n) with h | h | h
  · exact absurd ((key _ h₀).mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((key _ h₁).mp h) (lt_irrefl _)

/-- A null family, for instance a summable one, has finite positive superlevel sets. -/
theorem finite_setOf_le_of_tendsto_cofinite_zero (hr : Tendsto r cofinite (𝓝 0)) {t : ℝ}
    (ht : 0 < t) : {i | t ≤ r i}.Finite := by
  simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const ht

/-- Every positive term of the rearrangement of a null family is an original entry. -/
theorem exists_eq_decreasingRearrangement (hr : Tendsto r cofinite (𝓝 0)) {n : ℕ}
    (hn : 0 < decreasingRearrangement r n) : ∃ i, r i = decreasingRearrangement r n := by
  classical
  set x := decreasingRearrangement r n
  have hfin := hr.finite_setOf_lt (half_pos hn)
  let t := (hfin.toFinset.filter (fun i ↦ r i < x)).image r
  let s := insert (x / 2) t
  have hs : s.Nonempty := ⟨_, mem_insert_self _ _⟩
  let b := s.max' hs
  have hhalf : x / 2 ≤ b := le_max' s _ (mem_insert_self _ _)
  have hbx : b < x := by
    apply (max'_lt_iff s hs).mpr
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact half_lt_self hn
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi).2
  -- Only finitely many entries exceed x / 2. If x is not attained, the maximum b
  -- leaves a gap (b, x) with no entries. The superlevels at b and x then force x < x.
  by_contra! hne
  have hstep (i : ι) (hi : b < r i) : x < r i := by
    by_contra! hix
    have hlt : r i < x := hix.lt_of_ne (hne i)
    have hit : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr (hhalf.trans_lt hi)
    have him : r i ∈ s := mem_insert_of_mem (mem_image.mpr ⟨i, mem_filter.mpr ⟨hit, hlt⟩, rfl⟩)
    exact hi.not_ge (le_max' s _ him)
  obtain ⟨u, hu, hur⟩ := (lt_decreasingRearrangement_iff hr.bddAbove_range_of_cofinite
    ((half_pos hn).le.trans hhalf) n).mp hbx
  exact (lt_irrefl x) ((lt_decreasingRearrangement_iff hr.bddAbove_range_of_cofinite hn.le n).mpr
    ⟨u, hu, fun i hi ↦ hstep i (hur i hi)⟩)

/-- A family tending to zero cofinitely has a null decreasing rearrangement. -/
theorem tendsto_decreasingRearrangement (hr : Tendsto r cofinite (𝓝 0)) :
    Tendsto (decreasingRearrangement r) atTop (𝓝 0) := by
  classical
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (decreasingRearrangement_nonneg n), fun ε hε ↦ ?_⟩
  have hfin := finite_setOf_le_of_tendsto_cofinite_zero hr (half_pos hε)
  filter_upwards [eventually_ge_atTop hfin.toFinset.card] with n hn
  exact (decreasingRearrangement_le_of_card_le (half_pos hε).le hn
    (fun i hi ↦ le_of_lt (lt_of_not_ge (by simpa using hi)))).trans_lt (half_lt_self hε)

/-- The rearrangement of a family tending to zero takes every positive value with the same
multiplicity as the family. -/
theorem ncard_setOf_decreasingRearrangement_eq (hr : Tendsto r cofinite (𝓝 0)) {c : ℝ}
    (hc : 0 < c) : {n | decreasingRearrangement r n = c}.ncard = {i | r i = c}.ncard := by
  have hfin {a : ℝ} (ha : 0 < a) := hr.finite_setOf_lt ha
  -- A threshold `a < c` without entries of the family in between.
  obtain ⟨a, ha, hac, hgap⟩ : ∃ a, 0 < a ∧ a < c ∧ ∀ i, a < r i → c ≤ r i := by
    have h1 : ∀ᶠ a in 𝓝[<] c, ∀ i ∈ {i | c / 2 < r i}, a < r i → c ≤ r i := by
      refine ((hfin (half_pos hc)).eventually_all).2 fun i _ ↦ ?_
      rcases lt_or_ge (r i) c with h | h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with a ha h'
        exact absurd h' (not_lt.2 (le_of_lt ha))
      · exact Eventually.of_forall fun _ _ ↦ h
    obtain ⟨a, h1, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT (half_lt_self hc))).exists
    exact ⟨a, (half_pos hc).trans h2, h3, fun i hi ↦ h1 i (lt_trans h2 hi) hi⟩
  have hseq : {n | decreasingRearrangement r n = c} =
      {n | a < decreasingRearrangement r n} \ {n | c < decreasingRearrangement r n} := by
    ext n
    refine ⟨fun h ↦ ⟨hac.trans_eq (Eq.symm h), fun h' ↦ (ne_of_gt h') h⟩, fun ⟨h, h'⟩ ↦ ?_⟩
    obtain ⟨i, hi⟩ := exists_eq_decreasingRearrangement hr (ha.trans h)
    exact (not_lt.1 h').antisymm (hi ▸ hgap i (hi ▸ h))
  have hfam : {i | r i = c} = {i | a < r i} \ {i | c < r i} := by
    ext i
    exact ⟨fun h ↦ ⟨hac.trans_eq (Eq.symm h), fun h' ↦ (ne_of_gt h') h⟩,
      fun ⟨h, h'⟩ ↦ (not_lt.1 h').antisymm (hgap i h)⟩
  rw [hseq, hfam, ncard_setOf_lt_sdiff_setOf_lt_decreasingRearrangement ha.le (hfin ha)]

/-- **Enumeration in decreasing order.** The positive entries of a family tending to zero
correspond one-to-one to the positive terms of its rearrangement, with equal values. Thus the
rearrangement lists the positive entries in descending order, with multiplicity. -/
theorem exists_equiv_eq_decreasingRearrangement (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ e : {n // 0 < decreasingRearrangement r n} ≃ {i // 0 < r i},
      ∀ n, r (e n) = decreasingRearrangement r n := by
  have hfib (c : ℝ) : Nonempty ({n : {n // 0 < decreasingRearrangement r n} //
      decreasingRearrangement r n = c} ≃ {i : {i // 0 < r i} // r i = c}) := by
    rcases le_or_gt c 0 with hc | hc
    · have h1 : IsEmpty {n : {n // 0 < decreasingRearrangement r n} //
          decreasingRearrangement r n = c} :=
        ⟨fun n ↦ (n.val.property.trans_eq n.property).not_ge hc⟩
      have h2 : IsEmpty {i : {i // 0 < r i} // r i = c} :=
        ⟨fun i ↦ (i.val.property.trans_eq i.property).not_ge hc⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    · have h := ncard_setOf_decreasingRearrangement_eq hr hc
      have h1 : {i | r i = c}.Finite :=
        (hr.finite_setOf_lt (half_pos hc)).subset fun i hi ↦ (half_lt_self hc).trans_eq (Eq.symm hi)
      have ht := tendsto_decreasingRearrangement hr
      rw [← Nat.cofinite_eq_atTop] at ht
      have h2 : {n | decreasingRearrangement r n = c}.Finite :=
        (ht.finite_setOf_lt (half_pos hc)).subset fun n hn ↦ (half_lt_self hc).trans_eq (Eq.symm hn)
      have := h1.to_subtype
      have := h2.to_subtype
      obtain ⟨e⟩ := Finite.card_eq.1 h
      exact ⟨(Equiv.subtypeSubtypeEquivSubtype fun h ↦ hc.trans_eq (Eq.symm h)).trans
        (e.trans (Equiv.subtypeSubtypeEquivSubtype fun h ↦ hc.trans_eq (Eq.symm h)).symm)⟩
  let e (c : ℝ) := (hfib c).some
  exact ⟨Equiv.ofFiberEquiv e, fun n ↦ Equiv.ofFiberEquiv_map e n⟩

/-- The entries of a finite set, listed in nonincreasing order, are bounded termwise by the
rearrangement. -/
private theorem exists_equiv_le_decreasingRearrangement (hr : BddAbove (Set.range r))
    (s : Finset ι) : ∃ g : Fin s.card ≃ s, ∀ k, r (g k) ≤ decreasingRearrangement r k := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let σ := Tuple.sortDesc fun k ↦ r (e k)
  have hg : Antitone fun k ↦ r (e (σ k)) := Tuple.antitone_sortDesc fun k ↦ r (e k)
  refine ⟨σ.trans e, fun k ↦ ?_⟩
  apply le_decreasingRearrangement hr (s := (Iic k).map
    (σ.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _))))
  · simp
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact hg (mem_Iic.mp hj)

/-- Every finite product of entries is bounded by the initial product of the rearrangement. -/
theorem prod_le_prod_decreasingRearrangement (hr₀ : ∀ i, 0 ≤ r i)
    (hr : BddAbove (Set.range r)) (s : Finset ι) :
    ∏ i ∈ s, r i ≤ ∏ k ∈ range s.card, decreasingRearrangement r k := by
  obtain ⟨g, hg⟩ := exists_equiv_le_decreasingRearrangement hr s
  calc
    ∏ i ∈ s, r i = ∏ k : Fin s.card, r (g k) := by
      rw [← prod_coe_sort s, ← g.prod_comp]
    _ ≤ ∏ k : Fin s.card, decreasingRearrangement r k :=
      prod_le_prod₀ (fun k _ ↦ hr₀ _) (fun k _ ↦ hg k)
    _ = _ := Fin.prod_univ_eq_prod_range _ _

/-- Every finite sum of entries is bounded by the initial sum of the rearrangement. -/
theorem sum_le_sum_decreasingRearrangement (hr : BddAbove (Set.range r)) (s : Finset ι) :
    ∑ i ∈ s, r i ≤ ∑ k ∈ range s.card, decreasingRearrangement r k := by
  obtain ⟨g, hg⟩ := exists_equiv_le_decreasingRearrangement hr s
  calc
    ∑ i ∈ s, r i = ∑ k : Fin s.card, r (g k) := by
      rw [← sum_coe_sort s, ← g.sum_comp]
    _ ≤ ∑ k : Fin s.card, decreasingRearrangement r k := sum_le_sum fun k _ ↦ hg k
    _ = _ := Fin.sum_univ_eq_sum_range _ _

/-- A nonnegative real family with finite positive superlevel sets attains its maximum on the
complement of a finite set, whenever that complement is nonempty. -/
theorem exists_notMem_forall_le_of_finite_superlevel {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hfin : ∀ t, 0 < t → {i | t ≤ b i}.Finite) {s : Finset ι} (hs : ∃ i, i ∉ s) :
    ∃ i, i ∉ s ∧ ∀ j, j ∉ s → b j ≤ b i := by
  by_cases h : ∃ i, i ∉ s ∧ 0 < b i
  · obtain ⟨i, hi, hip⟩ := h
    have ht : {j | j ∉ s ∧ b i ≤ b j}.Finite := (hfin _ hip).subset fun _ hj ↦ hj.2
    obtain ⟨m, hm, hmax⟩ := ht.exists_maximalFor b _ ⟨i, hi, le_rfl⟩
    refine ⟨m, hm.1, fun j hj ↦ ?_⟩
    by_contra! hlt
    exact hlt.not_ge (hmax ⟨hj, hm.2.trans hlt.le⟩ hlt.le)
  · push Not at h
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, fun j hj ↦ (h j hj).trans (hb i)⟩

/-- **Decreasing enumeration.** The terms of a positive real family `a : ι → ℝ` with finite
positive superlevel sets (such as a null or a summable family), padded with zeros indexed by `ℕ`,
can be enumerated in decreasing order: there is an injection `c : ℕ ↪ ι ⊕ ℕ` meeting every
`Sum.inl i` along which `Sum.elim a 0` is antitone. -/
theorem exists_antitone_enumeration (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hfin : ∀ t, 0 < t → {i | t ≤ a i}.Finite) :
    ∃ c : ℕ ↪ ι ⊕ ℕ, (∀ i, Sum.inl i ∈ Set.range c) ∧ Antitone (Sum.elim a (fun _ ↦ 0) ∘ c) := by
  classical
  let b : ι ⊕ ℕ → ℝ := Sum.elim a (fun _ ↦ 0)
  have hb (i : ι ⊕ ℕ) : 0 ≤ b i := by cases i <;> simp [b, (ha _).le]
  have hbfin (t : ℝ) (ht : 0 < t) : {i | t ≤ b i}.Finite := by
    refine ((hfin t ht).image Sum.inl).subset ?_
    rintro (i | n) hi
    · exact ⟨i, hi, rfl⟩
    · exact absurd hi ht.not_ge
  choose f hf using fun s : Finset (ι ⊕ ℕ) ↦
    exists_notMem_forall_le_of_finite_superlevel hb hbfin s.exists_notMem
  let s : ℕ → Finset (ι ⊕ ℕ) := Nat.rec ∅ fun _ u ↦ insert (f u) u
  let g (n : ℕ) := f (s n)
  have hstep (n : ℕ) : s (n + 1) = insert (g n) (s n) := rfl
  have hsmono : Monotone s :=
    monotone_nat_of_le_succ fun n ↦ by rw [hstep]; exact subset_insert _ _
  have hless {m n : ℕ} (h : m < n) : g m ≠ g n := by
    intro hmn
    have hm : g m ∈ s n :=
      hsmono (Nat.succ_le_of_lt h) (by rw [hstep]; exact mem_insert_self _ _)
    rw [hmn] at hm
    exact (hf (s n)).1 hm
  have hginj : Function.Injective g := fun m n h ↦
    le_antisymm (le_of_not_gt fun hn ↦ hless hn h.symm) (le_of_not_gt fun hm ↦ hless hm h)
  refine ⟨⟨g, hginj⟩, fun i ↦ ?_, fun m n h ↦
    (hf (s m)).2 (g n) fun hn ↦ (hf (s n)).1 (hsmono h hn)⟩
  by_contra hi
  have hmem (n : ℕ) : Sum.inl i ∉ s n := by
    induction n with
    | zero => exact notMem_empty _
    | succ n ih =>
      rw [hstep, mem_insert]
      exact fun h ↦ h.elim (fun he ↦ hi ⟨n, he.symm⟩) ih
  refine (Set.infinite_range_of_injective hginj) ((hbfin _ (ha i)).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact (hf (s n)).2 (Sum.inl i) (hmem n)

end TauCeti
