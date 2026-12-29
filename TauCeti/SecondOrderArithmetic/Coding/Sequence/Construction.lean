/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Formula

/-!
# Existence and uniqueness of finite sequence codes in models of `RCA₀`

This file proves the closure and coding theorems for canonical Gödel `β`-sequence codes using the
`Σ⁰₀` formulas of `Coding.Sequence.Formula` [S, II.2.6]:

* `L2.IsIncSeq.le_of_seqAt`: entries of a strictly increasing sequence dominate their index.
* `L2.existsUnique_isSeqCode_of_bounded`: every bounded coded graph functional on `{i | i < l}`
  has a unique canonical sequence code.
* `L2.existsUnique_extendsSeq`, `L2.existsUnique_prefix_of_isSeqCode`,
  `L2.exists_extendsSeq_of_isSeqCode_add_one`, and `L2.existsUnique_concatSeq`: closure under
  extension, truncation, deconstruction, and concatenation.
* `L2.existsUnique_seqCode`: every coded function on `{i | i < l}` in a model of `basicAxioms`,
  `Σ⁰₁` induction, and `Σ⁰₀` comprehension has a unique canonical sequence code of length `l`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.2.6.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-- In a strictly increasing sequence, every entry dominates its index: `i ≤ s(i)`. -/
theorem IsIncSeq.le_of_seqAt {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) {s n i y : N}
    (h : IsIncSeq s n) (hat : SeqAt s i y) : le i y := by
  let φ : BareFormula L2 3 0 :=
    allLtN (&0) (seqAtFormula (&0) (&2) (&3) ⟹ leFormula (&2) (&3))
  have hall : ∀ k : N, ∀ z : N, lt z s → SeqAt s k z → le k z := by
    refine induction_of_models_sigma0kInd hI φ (.of_isSigma00 (by simp [φ]))
      ![s, n] Fin.elim0 (fun k => by simp [φ, realize_seqAtFormula hB hI]) ?_ ?_
    · intro z _ _; exact zero_le hB hI z
    · intro k ih z _ hz
      obtain ⟨hseq, hmono⟩ := (isIncSeq_def s n).mp h
      have hkn : lt (add k one) n := hseq.lt_of_seqAt hB hI hz
      obtain ⟨w, hw, -⟩ := hseq.existsUnique_seqAt hB hI (lt_trans hB hI (lt_add_one hB k) hkn)
      have hkw : le k w := ih w (hw.lt_right hB hI) hw
      have hwz : lt w z := hmono k (add k one) w z (lt_add_one hB k) hkn hw hz
      exact (add_one_le_iff hB hI).mpr (lt_of_le_of_lt hB hI hkw hwz)
  exact hall i y (hat.lt_right hB hI) hat

/-! ### Existence and uniqueness of sequence codes -/

section Coding

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- A bounded coded set that is the graph of a total function on `{i | i < l}` has a unique
canonical sequence code of length `l`. -/
theorem existsUnique_isSeqCode_of_bounded (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {l : N} (S : CodedSet M) (hbdd : Set.Bounded lt (S : Set N))
    (hdom : ∀ p ∈ S, ∃ i j : N, lt i l ∧ p = pair i j)
    (huniq : ∀ i : N, lt i l → ∃! j : N, pair i j ∈ S) :
    ∃! s : N, IsSeqCode s l ∧ ∀ i j : N, lt i l → (SeqAt s i j ↔ pair i j ∈ S) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨s, hs, -⟩ := existsUnique_codesFiniteSet hB hI S hbdd
  obtain ⟨k, m, n, hc, hmem⟩ := codesFiniteSet_iff_exists_isCanonBeta.mp hs
  have hseq : IsSeqCode s l := (isSeqCode_def s l).mpr
    ⟨k, m, n, hc, fun p hp => hdom p ((hmem p).mpr hp),
      fun i hi => by
        obtain ⟨j, hj, hj_uniq⟩ := huniq i hi
        exact ⟨j, (hmem (pair i j)).mp hj, fun j' hj' => hj_uniq j' ((hmem (pair i j')).mpr hj')⟩⟩
  have heq : ∀ i j : N, lt i l → (SeqAt s i j ↔ pair i j ∈ S) := fun i j _ =>
    (seqAt_iff_betaMem_of_isCanonBeta hB hI0 hc).trans (hmem (pair i j)).symm
  refine ⟨s, ⟨hseq, heq⟩, fun s' ⟨hs', heq'⟩ => ?_⟩
  exact hs'.ext hB hI0 hseq fun i j hi => (heq' i j hi).trans (heq i j hi).symm

/-- Extending a coded sequence `s` of length `l` by an element `j` yields a unique coded sequence
`s'` of length `l + 1`. -/
theorem existsUnique_extendsSeq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {s l : N} (hs : IsSeqCode s l) (j : N) :
    ∃! s' : N, ExtendsSeq s l j s' := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨k, m, n, hc, hdom, huniq⟩ := (isSeqCode_def s l).mp hs
  let φ : BareFormula L2 6 0 :=
    betaMemFormula (&0) (&1) (&2) (&5) ⊔ (&5 =' pairTerm (&3) (&4))
  obtain ⟨S, hS⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 5 0 φ (.of_isSigma00 (by simp [φ])))
      ![k, m, n, l, j] Fin.elim0
  have hS_iff : ∀ p : N, p ∈ S ↔ BetaMem k m n p ∨ p = pair l j := fun p => by
    simpa [φ, realize_betaMemFormula hB hI0] using hS p
  have hbdd : Set.Bounded lt (S : Set N) := ⟨add k (add (pair l j) one), fun p hp => by
    rcases (hS_iff p).mp hp with hbm | rfl
    · exact lt_of_lt_of_le hB hI0 ((betaMem_def _ _ _ _).mp hbm).1 (le_add_right hB hI0 k _)
    · exact lt_of_lt_of_le hB hI0 (lt_add_one hB (pair l j)) (le_add_left hB hI0 k _)⟩
  have hdomS : ∀ p ∈ S, ∃ i y : N, lt i (add l one) ∧ p = pair i y := fun p hp => by
    rcases (hS_iff p).mp hp with hbm | rfl
    · obtain ⟨i, y, hi, rfl⟩ := hdom p hbm
      exact ⟨i, y, lt_trans hB hI0 hi (lt_add_one hB l), rfl⟩
    · exact ⟨l, j, lt_add_one hB l, rfl⟩
  have huniqS : ∀ i : N, lt i (add l one) → ∃! y : N, pair i y ∈ S := fun i hi => by
    rcases (le_def i l).mp ((lt_add_one_iff hB).mp hi) with hlt | rfl
    · obtain ⟨y, hy, hy_uniq⟩ := huniq i hlt
      refine ⟨y, (hS_iff _).mpr (.inl hy), fun y' hy' => ?_⟩
      rcases (hS_iff _).mp hy' with hbm | heq
      · exact hy_uniq y' hbm
      · exact absurd ((pair_inj hB hI0).mp heq).1 (ne_of_lt hB hI0 hlt)
    · refine ⟨j, (hS_iff _).mpr (.inr rfl), fun y' hy' => ?_⟩
      rcases (hS_iff _).mp hy' with hbm | heq
      · obtain ⟨i', y'', hi', heq'⟩ := hdom _ hbm
        exact absurd ((pair_inj hB hI0).mp heq').1 (ne_of_lt hB hI0 hi').symm
      · exact ((pair_inj hB hI0).mp heq).2
  obtain ⟨s', ⟨hs', hmem'⟩, -⟩ :=
    existsUnique_isSeqCode_of_bounded hB hI S hbdd hdomS huniqS
  have hext : ExtendsSeq s l j s' := (extendsSeq_def s l j s').mpr
    ⟨(isSeqCode_def s l).mpr ⟨k, m, n, hc, hdom, huniq⟩, hs', fun i y hi => by
      rw [seqAt_iff_betaMem_of_isCanonBeta hB hI0 hc,
        hmem' i y (lt_trans hB hI0 hi (lt_add_one hB l)), hS_iff]
      exact ⟨.inl, fun h => h.elim id fun heq =>
        absurd ((pair_inj hB hI0).mp heq).1 (ne_of_lt hB hI0 hi)⟩,
      (hmem' l j (lt_add_one hB l)).mpr ((hS_iff _).mpr (.inr rfl))⟩
  exact ⟨s', hext, fun s'' hs'' => hs''.unique hB hI0 hext⟩

/-- Every coded sequence `s` of length `l` has a unique prefix of any length `r ≤ l`. -/
theorem existsUnique_prefix_of_isSeqCode (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {s l r : N} (hs : IsSeqCode s l) (hrl : le r l) :
    ∃! s' : N, IsSeqCode s' r ∧ IsSeqPrefix s' s := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 3 0 :=
    exLtN (&1) (exLtN (&0) ((&2 =' pairTerm (&3) (&4)) ⊓ seqAtFormula (&0) (&3) (&4)))
  obtain ⟨S, hS⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 2 0 φ (.of_isSigma00 (by simp [φ])))
      ![s, r] Fin.elim0
  have hS_iff : ∀ p : N, p ∈ S ↔ ∃ i y : N, lt i r ∧ p = pair i y ∧ SeqAt s i y := fun p => by
    simp only [φ, BareFormula.Realize, realize_exLtN, SecondOrder.BoundedFormula.realize_inf,
      SecondOrder.BoundedFormula.realize_equal, realize_pairTerm, realize_seqAtFormula hB hI0,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr] at hS
    rw [hS p]
    exact ⟨fun ⟨i, hi, y, _, hp, hat⟩ => ⟨i, y, hi, hp, hat⟩,
      fun ⟨i, y, hi, hp, hat⟩ => ⟨i, hi, y, hat.lt_right hB hI0, hp, hat⟩⟩
  have hbdd : Set.Bounded lt (S : Set N) := ⟨s, fun p hp => by
    obtain ⟨i, y, -, rfl, hat⟩ := (hS_iff p).mp hp
    exact hat.pair_lt hB hI0⟩
  have hdomS : ∀ p ∈ S, ∃ i y : N, lt i r ∧ p = pair i y := fun p hp => by
    obtain ⟨i, y, hi, hp, -⟩ := (hS_iff p).mp hp
    exact ⟨i, y, hi, hp⟩
  have huniqS : ∀ i : N, lt i r → ∃! y : N, pair i y ∈ S := fun i hi => by
    obtain ⟨y, hy, hy_uniq⟩ := hs.existsUnique_seqAt hB hI0 (lt_of_lt_of_le hB hI0 hi hrl)
    refine ⟨y, (hS_iff _).mpr ⟨i, y, hi, rfl, hy⟩, fun y' hy' => ?_⟩
    obtain ⟨i', y'', -, heq, hat⟩ := (hS_iff _).mp hy'
    obtain ⟨rfl, rfl⟩ := (pair_inj hB hI0).mp heq
    exact hy_uniq _ hat
  obtain ⟨s', ⟨hs', hmem'⟩, -⟩ :=
    existsUnique_isSeqCode_of_bounded hB hI S hbdd hdomS huniqS
  have hpref : IsSeqPrefix s' s := (isSeqPrefix_def s' s).mpr ⟨r, l, hs', hs, hrl, fun i y hi => by
    rw [hmem' i y hi, hS_iff]
    refine ⟨?_, fun hat => ⟨i, y, hi, rfl, hat⟩⟩
    rintro ⟨i', y', -, heq, hat⟩
    obtain ⟨rfl, rfl⟩ := (pair_inj hB hI0).mp heq
    exact hat⟩
  refine ⟨s', ⟨hs', hpref⟩, fun s'' ⟨hs'', hpref''⟩ => ?_⟩
  obtain ⟨r₁, l₁, h1, h2, -, heq₁⟩ := (isSeqPrefix_def s' s).mp hpref
  obtain ⟨r₂, l₂, h3, h4, -, heq₂⟩ := (isSeqPrefix_def s'' s).mp hpref''
  obtain rfl := hs'.unique_length hB hI0 h1
  obtain rfl := hs.unique_length hB hI0 h2
  obtain rfl := hs''.unique_length hB hI0 h3
  obtain rfl := hs.unique_length hB hI0 h4
  exact hs''.ext hB hI0 hs' fun i y hi => (heq₂ i y hi).trans (heq₁ i y hi).symm

/-- Every coded sequence of length `l + 1` arises by extending a unique sequence of length `l`
by its last entry. -/
theorem exists_extendsSeq_of_isSeqCode_add_one (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {s l : N} (hs : IsSeqCode s (add l one)) :
    ∃ s₀ j : N, ExtendsSeq s₀ l j s := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨s₀, ⟨hs₀, hpref⟩, -⟩ :=
    existsUnique_prefix_of_isSeqCode hB hI hCA hs (le_of_lt (lt_add_one hB l))
  obtain ⟨j, hj, -⟩ := hs.existsUnique_seqAt hB hI0 (lt_add_one hB l)
  obtain ⟨l₁, l₂, h1, h2, -, heq⟩ := (isSeqPrefix_def s₀ s).mp hpref
  obtain rfl := hs₀.unique_length hB hI0 h1
  obtain rfl := hs.unique_length hB hI0 h2
  exact ⟨s₀, j, (extendsSeq_def s₀ l j s).mpr ⟨hs₀, hs, heq, hj⟩⟩

/-- Build the coded graph of the concatenation of two coded sequences `s₁` and `s₂`. -/
private theorem exists_concatGraph (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (s₁ l₁ s₂ l₂ : N) :
    ∃ S : CodedSet M, ∀ p : N, p ∈ S ↔
      (∃ i y : N, lt i l₁ ∧ p = pair i y ∧ SeqAt s₁ i y) ∨
      (∃ i y : N, lt i l₂ ∧ p = pair (add l₁ i) y ∧ SeqAt s₂ i y) := by
  let φ : BareFormula L2 5 0 :=
    exLtN (&1) (exLtN (&0) ((&4 =' pairTerm (&5) (&6)) ⊓ seqAtFormula (&0) (&5) (&6))) ⊔
    exLtN (&3) (exLtN (&2) ((&4 =' pairTerm (&1 + &5) (&6)) ⊓ seqAtFormula (&2) (&5) (&6)))
  obtain ⟨S, hS⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 4 0 φ (.of_isSigma00 (by simp [φ])))
      ![s₁, l₁, s₂, l₂] Fin.elim0
  refine ⟨S, fun p => ?_⟩
  simp only [φ, BareFormula.Realize, SecondOrder.BoundedFormula.realize_sup, realize_exLtN,
    SecondOrder.BoundedFormula.realize_inf, SecondOrder.BoundedFormula.realize_equal,
    realize_pairTerm, realize_seqAtFormula hB hI0, realize_add,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr] at hS
  rw [hS p]
  exact or_congr
    ⟨fun ⟨i, hi, y, _, hp, hat⟩ => ⟨i, y, hi, hp, hat⟩,
      fun ⟨i, y, hi, hp, hat⟩ => ⟨i, hi, y, hat.lt_right hB hI0, hp, hat⟩⟩
    ⟨fun ⟨i, hi, y, _, hp, hat⟩ => ⟨i, y, hi, hp, hat⟩,
      fun ⟨i, y, hi, hp, hat⟩ => ⟨i, hi, y, hat.lt_right hB hI0, hp, hat⟩⟩

/-- Functionality on `{i | i < l₁ + l₂}` for the concatenation graph `S`. -/
private theorem concatGraph_existsUnique (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {s₁ l₁ s₂ l₂ : N} (h₁ : IsSeqCode s₁ l₁) (h₂ : IsSeqCode s₂ l₂) {S : CodedSet M}
    (hS_iff : ∀ p : N, p ∈ S ↔
      (∃ i y : N, lt i l₁ ∧ p = pair i y ∧ SeqAt s₁ i y) ∨
      (∃ i y : N, lt i l₂ ∧ p = pair (add l₁ i) y ∧ SeqAt s₂ i y)) :
    ∀ i : N, lt i (add l₁ l₂) → ∃! y : N, pair i y ∈ S := by
  intro i hi
  rcases lt_trichotomy hB hI0 i l₁ with hlt | rfl | hgt
  · obtain ⟨y, hy, hy_uniq⟩ := h₁.existsUnique_seqAt hB hI0 hlt
    refine ⟨y, (hS_iff _).mpr (.inl ⟨i, y, hlt, rfl, hy⟩), fun y' hy' => ?_⟩
    rcases (hS_iff _).mp hy' with ⟨i', y'', -, heq, hat⟩ | ⟨i', _, -, heq, -⟩
    · obtain ⟨rfl, rfl⟩ := (pair_inj hB hI0).mp heq; exact hy_uniq _ hat
    · have hle : le l₁ i := ((pair_inj hB hI0).mp heq).1 ▸ le_add_right hB hI0 l₁ i'
      exact absurd (lt_of_lt_of_le hB hI0 hlt hle) (lt_irrefl hB hI0 i)
  · have hi' : lt (add i zero) (add i l₂) := by rwa [add_zero hB]
    have hl₂ : lt zero l₂ := (add_lt_add_iff_left hB hI0).mp hi'
    obtain ⟨y, hy, hy_uniq⟩ := h₂.existsUnique_seqAt hB hI0 hl₂
    refine ⟨y, (hS_iff _).mpr (.inr ⟨zero, y, hl₂, by rw [add_zero hB], hy⟩), fun y' hy' => ?_⟩
    rcases (hS_iff _).mp hy' with ⟨_, _, hi', heq, -⟩ | ⟨i', y'', -, heq, hat⟩
    · exact absurd (((pair_inj hB hI0).mp heq).1 ▸ hi') (lt_irrefl hB hI0 i)
    · obtain ⟨heqi, rfl⟩ := (pair_inj hB hI0).mp heq
      have heqi' : add i zero = add i i' := by rwa [add_zero hB]
      exact hy_uniq _ (add_left_cancel hB hI0 heqi' ▸ hat)
  · obtain ⟨k, rfl⟩ := (le_iff_exists_add hB hI0).mp (le_of_lt hgt)
    have hk : lt k l₂ := (add_lt_add_iff_left hB hI0).mp hi
    obtain ⟨y, hy, hy_uniq⟩ := h₂.existsUnique_seqAt hB hI0 hk
    refine ⟨y, (hS_iff _).mpr (.inr ⟨k, y, hk, rfl, hy⟩), fun y' hy' => ?_⟩
    rcases (hS_iff _).mp hy' with ⟨_, _, hi', heq, -⟩ | ⟨i', y'', -, heq, hat⟩
    · have heqi := ((pair_inj hB hI0).mp heq).1
      exact absurd (lt_of_lt_of_le hB hI0 (heqi ▸ hi') (le_add_right hB hI0 l₁ k))
        (lt_irrefl hB hI0 (add l₁ k))
    · obtain ⟨heqi, rfl⟩ := (pair_inj hB hI0).mp heq
      exact hy_uniq _ (add_left_cancel hB hI0 heqi ▸ hat)

/-- Concatenation of any two coded sequences exists and is unique. -/
theorem existsUnique_concatSeq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {s₁ l₁ s₂ l₂ : N} (h₁ : IsSeqCode s₁ l₁) (h₂ : IsSeqCode s₂ l₂) :
    ∃! t : N, ConcatSeq s₁ l₁ s₂ l₂ t := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨S, hS_iff⟩ := exists_concatGraph hB hI0 hCA s₁ l₁ s₂ l₂
  have hbdd : Set.Bounded lt (S : Set N) := ⟨pair (add l₁ l₂) (add s₁ s₂), fun p hp => by
    rcases (hS_iff p).mp hp with ⟨i, y, hi, rfl, hat⟩ | ⟨i, y, hi, rfl, hat⟩
    · exact pair_lt_pair_of_add_lt_add hB hI0 (add_lt_add hB hI0
        (lt_of_lt_of_le hB hI0 hi (le_add_right hB hI0 l₁ l₂))
        (lt_of_lt_of_le hB hI0 (hat.lt_right hB hI0) (le_add_right hB hI0 s₁ s₂)))
    · exact pair_lt_pair_of_add_lt_add hB hI0 (add_lt_add hB hI0
        ((add_lt_add_iff_left hB hI0).mpr hi)
        (lt_of_lt_of_le hB hI0 (hat.lt_right hB hI0) (le_add_left hB hI0 s₁ s₂)))⟩
  have hdomS : ∀ p ∈ S, ∃ i y : N, lt i (add l₁ l₂) ∧ p = pair i y := fun p hp => by
    rcases (hS_iff p).mp hp with ⟨i, y, hi, hp, -⟩ | ⟨i, y, hi, hp, -⟩
    · exact ⟨i, y, lt_of_lt_of_le hB hI0 hi (le_add_right hB hI0 l₁ l₂), hp⟩
    · exact ⟨add l₁ i, y, (add_lt_add_iff_left hB hI0).mpr hi, hp⟩
  have huniqS := concatGraph_existsUnique hB hI0 h₁ h₂ hS_iff
  obtain ⟨t, ⟨ht, hmem⟩, -⟩ := existsUnique_isSeqCode_of_bounded hB hI S hbdd hdomS huniqS
  have hcat : ConcatSeq s₁ l₁ s₂ l₂ t := (concatSeq_def s₁ l₁ s₂ l₂ t).mpr
    ⟨h₁, h₂, ht,
      fun i y hi => by
        rw [hmem i y (lt_of_lt_of_le hB hI0 hi (le_add_right hB hI0 l₁ l₂)), hS_iff]
        refine ⟨?_, fun hat => .inl ⟨i, y, hi, rfl, hat⟩⟩
        rintro (⟨i', y', -, heq, hat⟩ | ⟨i', _, -, heq, -⟩)
        · obtain ⟨rfl, rfl⟩ := (pair_inj hB hI0).mp heq; exact hat
        · have hle : le l₁ i := ((pair_inj hB hI0).mp heq).1 ▸ le_add_right hB hI0 l₁ i'
          exact absurd (lt_of_lt_of_le hB hI0 hi hle) (lt_irrefl hB hI0 i),
      fun i y hi => by
        rw [hmem (add l₁ i) y ((add_lt_add_iff_left hB hI0).mpr hi), hS_iff]
        refine ⟨?_, fun hat => .inr ⟨i, y, hi, rfl, hat⟩⟩
        rintro (⟨_, _, hi', heq, -⟩ | ⟨i', y', -, heq, hat⟩)
        · have heqi := ((pair_inj hB hI0).mp heq).1
          exact absurd (lt_of_lt_of_le hB hI0 (heqi ▸ hi') (le_add_right hB hI0 l₁ i))
            (lt_irrefl hB hI0 (add l₁ i))
        · obtain ⟨heqi, rfl⟩ := (pair_inj hB hI0).mp heq
          exact (add_left_cancel hB hI0 heqi) ▸ hat⟩
  exact ⟨t, hcat, fun t' ht' => ht'.unique hB hI0 hcat⟩

/-- Every coded function on `{i | i < l}` in a model of `basicAxioms`, `Σ⁰₁` induction, and
`Σ⁰₀` comprehension has a unique canonical Gödel `β`-sequence code of length `l` [S, II.2.6]. -/
theorem existsUnique_seqCode (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) (l : N) (f : CodedSet M)
    (hf : ∀ i : N, lt i l → ∃! j : N, pair i j ∈ f) :
    ∃! s : N, IsSeqCode s l ∧ ∀ i j : N, lt i l → (SeqAt s i j ↔ pair i j ∈ f) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 2 1 :=
    ∃ⁿ (leFormula (&1) (&0) ⟹
      isSeqCodeFormula (&2) (&1) ⊓
        allLtN (&1) (allLtN (&2) (seqAtFormula (&2) (&3) (&4) ⟹ .bdMem (pairTerm (&3) (&4)) 0)))
  have hφ : φ.IsSigma0 1 := .exN (.of_isSigma00 (by simp))
  have hreal : ∀ r : N, φ.Realize M (Fin.snoc ![l] r) ![f] ↔
      ∃ s : N, le r l → IsSeqCode s r ∧ ∀ i j : N, lt i r → SeqAt s i j → pair i j ∈ f := by
    intro r
    simp only [φ, BareFormula.Realize, SecondOrder.BoundedFormula.realize_exN,
      SecondOrder.BoundedFormula.realize_imp, SecondOrder.BoundedFormula.realize_inf,
      realize_leFormula, realize_isSeqCodeFormula hB hI0, realize_allLtN,
      realize_seqAtFormula hB hI0, SecondOrder.BoundedFormula.realize_bdMem, realize_pairTerm,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr]
    exact exists_congr fun s => imp_congr Iff.rfl (and_congr_right fun _ =>
      ⟨fun h i j hi hat => h i hi j (hat.lt_right hB hI0) hat, fun h i hi j _ hat => h i j hi hat⟩)
  have hbase : ∃ s : N, le zero l →
      IsSeqCode s zero ∧ ∀ i j : N, lt i zero → SeqAt s i j → pair i j ∈ f :=
    ⟨zero, fun _ => ⟨isSeqCode_zero_zero hB, fun i _ hi => absurd hi (not_lt_zero hB i)⟩⟩
  have hstep : ∀ r : N,
      (∃ s : N, le r l → IsSeqCode s r ∧ ∀ i j : N, lt i r → SeqAt s i j → pair i j ∈ f) →
      ∃ s : N, le (add r one) l →
        IsSeqCode s (add r one) ∧ ∀ i j : N, lt i (add r one) → SeqAt s i j → pair i j ∈ f := by
    rintro r ⟨s, hs⟩
    by_cases hr : le (add r one) l
    · have hrl : lt r l := (add_one_le_iff hB hI0).mp hr
      obtain ⟨hseq, hmem⟩ := hs (le_of_lt hrl)
      obtain ⟨y, hy, -⟩ := hf r hrl
      obtain ⟨s', hext, -⟩ := existsUnique_extendsSeq hB hI hCA hseq y
      have hext' := (extendsSeq_def s r y s').mp hext
      refine ⟨s', fun _ => ⟨hext'.2.1, fun i j hi hat => ?_⟩⟩
      rcases (le_def i r).mp ((lt_add_one_iff hB).mp hi) with hlt | rfl
      · exact hmem i j hlt ((hext'.2.2.1 i j hlt).mpr hat)
      · rwa [hext'.2.1.eq_of_seqAt hB hI0 hat hext'.2.2.2]
    · exact ⟨zero, fun h => absurd h hr⟩
  obtain ⟨s, hs⟩ := induction_of_models_sigma0kInd hI φ hφ ![l] ![f] hreal hbase hstep l
  obtain ⟨hseq, hmem⟩ := hs (le_refl l)
  have hiff : ∀ i j : N, lt i l → (SeqAt s i j ↔ pair i j ∈ f) := fun i j hi =>
    ⟨hmem i j hi, fun hij => by
      obtain ⟨j', hj', -⟩ := hseq.existsUnique_seqAt hB hI0 hi
      have heq := (hf i hi).unique (hmem i j' hi hj') hij
      rwa [heq] at hj'⟩
  exact ⟨s, ⟨hseq, hiff⟩, fun s' ⟨hs', hiff'⟩ =>
    hs'.ext hB hI0 hseq fun i j hi => (hiff' i j hi).trans (hiff i j hi).symm⟩

end Coding

end TauCeti.SecondOrderArithmetic.L2
