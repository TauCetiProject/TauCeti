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
* `L2.existsUnique_isSeqCode_of_isSigma00` and `L2.existsUnique_isSeqCode_of_isSigma00_fun`:
  every bounded `Σ⁰₀`-definable functional relation (in particular, any bounded function with a
  `Σ⁰₀`-definable graph) on `{i | i < l}` has a unique canonical sequence code.
* `L2.existsUnique_constSeqCode`, `L2.existsUnique_incSeq_id`, `L2.existsUnique_concatSeq`,
  `L2.existsUnique_extendsSeq`, `L2.existsUnique_seqCode`, `L2.existsUnique_prefix_of_isSeqCode`,
  and `L2.existsUnique_extendsSeq_of_isSeqCode_add_one`: constant sequences, identity sequences,
  concatenation, extension, general coding of coded functions on `{i | i < l}`, truncation, and
  deconstruction in models of `basicAxioms` and `Σ⁰₁` induction (without needing `Σ⁰₀`
  comprehension).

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

/-- Every bounded `Σ⁰₀`-definable graph of a total function on `{i | i < l}` in a model of
`basicAxioms` and `Σ⁰₁` induction has a unique canonical sequence code of length `l`. -/
theorem existsUnique_isSeqCode_of_isSigma00 (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma00)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) {l : N}
    {P : N → Prop} (hP : ∀ p : N, φ.Realize M (Fin.snoc xs p) Xs ↔ P p)
    (hbdd : Set.Bounded lt {p : N | P p})
    (hdom : ∀ p, P p → ∃ i j : N, lt i l ∧ p = pair i j)
    (huniq : ∀ i : N, lt i l → ∃! j : N, P (pair i j)) :
    ∃! c : N, IsSeqCode c l ∧ ∀ i j : N, lt i l → (SeqAt c i j ↔ P (pair i j)) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨c₀, hc₀⟩ := exists_representsFiniteSet_of_isSigma00 hB hI φ hφ xs Xs b
  have hset : {p : N | lt p b ∧ φ.Realize M (Fin.snoc xs p) Xs} = {p : N | P p} := by
    ext p; exact ⟨fun h => (hP p).mp h.2, fun h => ⟨hb p h, (hP p).mpr h⟩⟩
  rw [hset] at hc₀
  obtain ⟨c, hc, -⟩ := existsUnique_codesFiniteSet_of_representsFiniteSet hB hI0 hc₀
  obtain ⟨hseq, hmem⟩ := isSeqCode_of_codesFiniteSet hB hI0 hc hdom huniq
  refine ⟨c, ⟨hseq, fun i j _ => hmem i j⟩, fun c' ⟨hc', heq'⟩ => ?_⟩
  exact hc'.ext hB hI0 hseq fun i j hi => (heq' i j hi).trans (hmem i j).symm

/-- Every bounded function `g : N → N` on `{i | i < l}` whose graph is `Σ⁰₀`-definable in a model
of `basicAxioms` and `Σ⁰₁` induction has a unique canonical sequence code of length `l`. -/
theorem existsUnique_isSeqCode_of_isSigma00_fun (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma00)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) {l b : N} (g : N → N)
    (hP : ∀ p : N, φ.Realize M (Fin.snoc xs p) Xs ↔ ∃ i : N, lt i l ∧ p = pair i (g i))
    (hb : ∀ i : N, lt i l → lt (g i) b) :
    ∃! c : N, IsSeqCode c l ∧ ∀ i j : N, lt i l → (SeqAt c i j ↔ j = g i) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let P : N → Prop := fun p => ∃ i : N, lt i l ∧ p = pair i (g i)
  have hbdd : Set.Bounded lt {p : N | P p} :=
    ⟨pair l b, fun _ ⟨i, hi, hp⟩ => hp ▸ pair_lt_pair_of_lt hB hI0 hi (hb i hi)⟩
  have hpair : ∀ i j : N, lt i l → (P (pair i j) ↔ j = g i) := fun i j hi =>
    ⟨fun ⟨_, _, heq⟩ => by obtain ⟨rfl, rfl⟩ := (pair_inj hB hI0).mp heq; rfl,
     fun h => h ▸ ⟨i, hi, rfl⟩⟩
  have huniq : ∀ i : N, lt i l → ∃! j : N, P (pair i j) := fun i hi =>
    (existsUnique_congr fun j => (hpair i j hi).symm).mp existsUnique_eq
  refine (existsUnique_congr fun c => and_congr_right fun _ =>
    forall₂_congr fun i j => imp_congr_right fun hi => iff_congr Iff.rfl (hpair i j hi)).mp ?_
  exact existsUnique_isSeqCode_of_isSigma00 hB hI φ hφ xs Xs hP hbdd
    (fun _ ⟨i, hi, hp⟩ => ⟨i, g i, hi, hp⟩) huniq

/-- For any `c k : N`, there is a unique canonical code of the finite constant sequence of
length `k` whose entries are all equal to `c` in any model of `basicAxioms` and `Σ⁰₁` induction. -/
theorem existsUnique_constSeqCode (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) (c k : N) :
    ∃! s : N, IsSeqCode s k ∧ ∀ i j : N, lt i k → (SeqAt s i j ↔ j = c) :=
  let φ : BareFormula L2 3 0 := exLtN (&1) (&2 =' pairTerm (&3) (&0))
  existsUnique_isSeqCode_of_isSigma00_fun hB hI φ (by simp [φ]) ![c, k] Fin.elim0 (fun _ => c)
    (fun _ => by simp [φ]) (fun _ _ => lt_add_one hB c)

/-- For every length `l`, there exists a unique canonical strictly increasing identity sequence
`⟨0, 1, …, l - 1⟩` in any model of `basicAxioms` and `Σ⁰₁` induction. -/
theorem existsUnique_incSeq_id (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) (l : N) :
    ∃! s : N, IsIncSeq s l ∧ ∀ i j : N, lt i l → (SeqAt s i j ↔ i = j) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 2 0 := exLtN (&0) (&1 =' pairTerm (&2) (&2))
  refine (existsUnique_congr fun s => ?_).mp
    (existsUnique_isSeqCode_of_isSigma00_fun hB hI φ (by simp [φ]) ![l] Fin.elim0 (l := l) (b := l)
      id (fun _ => by simp [φ]) (fun _ hi => hi))
  refine ⟨fun ⟨hs, hmem⟩ => ?_, fun ⟨hinc, hiff⟩ =>
    ⟨((isIncSeq_def s l).mp hinc).1, fun i j hi => (hiff i j hi).trans eq_comm⟩⟩
  have hiff : ∀ i j : N, lt i l → (SeqAt s i j ↔ i = j) :=
    fun i j hi => (hmem i j hi).trans eq_comm
  refine ⟨(isIncSeq_def s l).mpr ⟨hs, fun i₁ i₂ y₁ y₂ h12 h2 hy₁ hy₂ => ?_⟩, hiff⟩
  rw [← (hiff i₁ y₁ (lt_trans hB hI0 h12 h2)).mp hy₁, ← (hiff i₂ y₂ h2).mp hy₂]
  exact h12

/-- Remove the redundant entry bound `lt y s` from a bounded graph existential for `SeqAt`. -/
private theorem exists_lt_seqAt_iff (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {s l p : N} (f : N → N) :
    (∃ i : N, lt i l ∧ ∃ y : N, lt y s ∧ p = pair (f i) y ∧ SeqAt s i y) ↔
      ∃ i y : N, lt i l ∧ p = pair (f i) y ∧ SeqAt s i y :=
  ⟨fun ⟨i, hi, y, _, hp, hat⟩ => ⟨i, y, hi, hp, hat⟩,
   fun ⟨i, y, hi, hp, hat⟩ => ⟨i, hi, y, hat.lt_right hB hI0, hp, hat⟩⟩

/-- Bounded `Σ⁰₀` formula defining the concatenation graph of `s₁` and `s₂`. -/
private def concatGraphFormula : BareFormula L2 5 0 :=
  exLtN (&1) (exLtN (&0) ((&4 =' pairTerm (&5) (&6)) ⊓ seqAtFormula (&0) (&5) (&6))) ⊔
  exLtN (&3) (exLtN (&2) ((&4 =' pairTerm (&1 + &5) (&6)) ⊓ seqAtFormula (&2) (&5) (&6)))

/-- Realization of `concatGraphFormula`. -/
private theorem realize_concatGraphFormula (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (s₁ l₁ s₂ l₂ p : N) :
    concatGraphFormula.Realize M (Fin.snoc ![s₁, l₁, s₂, l₂] p) Fin.elim0 ↔
      (∃ i y : N, lt i l₁ ∧ p = pair i y ∧ SeqAt s₁ i y) ∨
      (∃ i y : N, lt i l₂ ∧ p = pair (add l₁ i) y ∧ SeqAt s₂ i y) := by
  simp only [concatGraphFormula, BareFormula.Realize, SecondOrder.BoundedFormula.realize_sup,
    realize_exLtN, SecondOrder.BoundedFormula.realize_inf, SecondOrder.BoundedFormula.realize_equal,
    realize_pairTerm, realize_seqAtFormula hB hI0, realize_add,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, Matrix.cons_val]
  exact or_congr (exists_lt_seqAt_iff hB hI0 id) (exists_lt_seqAt_iff hB hI0 (add l₁))

/-- Concatenation of any two coded sequences exists and is unique. -/
theorem existsUnique_concatSeq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {s₁ l₁ s₂ l₂ : N} (h₁ : IsSeqCode s₁ l₁) (h₂ : IsSeqCode s₂ l₂) :
    ∃! t : N, ConcatSeq s₁ l₁ s₂ l₂ t := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let P : N → Prop := fun p =>
    (∃ i y : N, lt i l₁ ∧ p = pair i y ∧ SeqAt s₁ i y) ∨
    (∃ i y : N, lt i l₂ ∧ p = pair (add l₁ i) y ∧ SeqAt s₂ i y)
  have hbdd : Set.Bounded lt {p : N | P p} :=
    ⟨add s₁ (pair (add l₁ l₂) s₂), fun p hp => by
      rcases hp with ⟨i, y, -, rfl, hat⟩ | ⟨i, y, hi, rfl, hat⟩
      · exact lt_of_lt_of_le hB hI0 (hat.pair_lt hB hI0) (le_add_right hB hI0 _ _)
      · exact lt_of_lt_of_le hB hI0
          (pair_lt_pair_of_lt hB hI0 ((add_lt_add_iff_left hB hI0).mpr hi) (hat.lt_right hB hI0))
          (le_add_left hB hI0 _ _)⟩
  have hdom : ∀ p, P p → ∃ i y : N, lt i (add l₁ l₂) ∧ p = pair i y := fun p hp => by
    rcases hp with ⟨i, y, hi, rfl, _⟩ | ⟨i, y, hi, rfl, _⟩
    · exact ⟨i, y, lt_of_lt_of_le hB hI0 hi (le_add_right hB hI0 l₁ l₂), rfl⟩
    · exact ⟨add l₁ i, y, (add_lt_add_iff_left hB hI0).mpr hi, rfl⟩
  have hleft : ∀ i y : N, lt i l₁ → (P (pair i y) ↔ SeqAt s₁ i y) := fun i y hi =>
    ⟨fun h => h.elim
        (fun ⟨_, _, _, heq, hat⟩ => by obtain ⟨rfl, rfl⟩ := (pair_inj hB hI0).mp heq; exact hat)
        (fun ⟨i', _, _, heq, _⟩ => absurd (lt_of_lt_of_le hB hI0 hi
          (((pair_inj hB hI0).mp heq).1 ▸ le_add_right hB hI0 l₁ i')) (lt_irrefl hB hI0 i)),
     fun hat => .inl ⟨i, y, hi, rfl, hat⟩⟩
  have hright : ∀ k y : N, lt k l₂ → (P (pair (add l₁ k) y) ↔ SeqAt s₂ k y) := fun k y hk =>
    ⟨fun h => h.elim
        (fun ⟨_, _, hi', heq, _⟩ => absurd (lt_of_lt_of_le hB hI0
          (((pair_inj hB hI0).mp heq).1 ▸ hi') (le_add_right hB hI0 l₁ k)) (lt_irrefl hB hI0 _))
        (fun ⟨_, _, _, heq, hat⟩ => by
          obtain ⟨heqi, rfl⟩ := (pair_inj hB hI0).mp heq
          exact add_left_cancel hB hI0 heqi ▸ hat),
     fun hat => .inr ⟨k, y, hk, rfl, hat⟩⟩
  have huniq : ∀ i : N, lt i (add l₁ l₂) → ∃! y : N, P (pair i y) := fun i hi => by
    rcases lt_or_exists_add_of_lt_add hB hI0 hi with hlt | ⟨k, hk, rfl⟩
    · exact (existsUnique_congr fun y => (hleft i y hlt).symm).mp (h₁.existsUnique_seqAt hB hI0 hlt)
    · exact (existsUnique_congr fun y => (hright k y hk).symm).mp (h₂.existsUnique_seqAt hB hI0 hk)
  obtain ⟨t, ⟨ht, hmem⟩, -⟩ := existsUnique_isSeqCode_of_isSigma00 hB hI concatGraphFormula
    (by simp [concatGraphFormula]) ![s₁, l₁, s₂, l₂] Fin.elim0
    (realize_concatGraphFormula hB hI0 s₁ l₁ s₂ l₂) hbdd hdom huniq
  have hcat : ConcatSeq s₁ l₁ s₂ l₂ t := (concatSeq_def s₁ l₁ s₂ l₂ t).mpr
    ⟨h₁, h₂, ht,
      fun i y hi => (hmem i y (lt_of_lt_of_le hB hI0 hi (le_add_right hB hI0 l₁ l₂))).trans
        (hleft i y hi),
      fun k y hk => (hmem (add l₁ k) y ((add_lt_add_iff_left hB hI0).mpr hk)).trans
        (hright k y hk)⟩
  exact ⟨t, hcat, fun t' ht' => ht'.unique hB hI0 hcat⟩

/-- Extending a coded sequence `s` of length `l` by an element `j` yields a unique coded sequence
`s'` of length `l + 1`. -/
theorem existsUnique_extendsSeq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {s l : N} (hs : IsSeqCode s l) (j : N) :
    ∃! s' : N, ExtendsSeq s l j s' := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨t, ⟨ht, hmem⟩, -⟩ := existsUnique_constSeqCode hB hI j one
  have hj : SeqAt t zero j := (hmem zero j (zero_lt_one hB hI0)).mpr rfl
  exact (existsUnique_congr fun u => concatSeq_one_iff_extendsSeq hB hI0 ht hj).mp
    (existsUnique_concatSeq hB hI hs ht)

/-- Every coded function on `{i | i < l}` in a model of `basicAxioms` and `Σ⁰₁` induction has a
unique canonical Gödel `β`-sequence code of length `l` [S, II.2.6]. -/
theorem existsUnique_seqCode (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (l : N) (f : CodedSet M)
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
      obtain ⟨s', hext, -⟩ := existsUnique_extendsSeq hB hI hseq y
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

/-- Every coded sequence `s` of length `l` has a unique prefix of any length `r ≤ l`. -/
theorem existsUnique_prefix_of_isSeqCode (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {s l r : N} (hs : IsSeqCode s l) (hrl : le r l) :
    ∃! s' : N, IsSeqCode s' r ∧ IsSeqPrefix s' s := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 3 0 :=
    exLtN (&1) (exLtN (&0) ((&2 =' pairTerm (&3) (&4)) ⊓ seqAtFormula (&0) (&3) (&4)))
  let P : N → Prop := fun p => ∃ i y : N, lt i r ∧ p = pair i y ∧ SeqAt s i y
  have hP : ∀ p : N, φ.Realize M (Fin.snoc ![s, r] p) Fin.elim0 ↔ P p := fun p => by
    simp only [φ, P, BareFormula.Realize, realize_exLtN, SecondOrder.BoundedFormula.realize_inf,
      SecondOrder.BoundedFormula.realize_equal, realize_pairTerm, realize_seqAtFormula hB hI0,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, Matrix.cons_val]
    exact exists_lt_seqAt_iff hB hI0 id
  have hbdd : Set.Bounded lt {p : N | P p} :=
    ⟨s, fun _ ⟨_, _, _, hp, hat⟩ => hp ▸ hat.pair_lt hB hI0⟩
  have hpair : ∀ i y : N, lt i r → (P (pair i y) ↔ SeqAt s i y) := fun i y hi =>
    ⟨fun ⟨_, _, _, heq, hat⟩ => by
        obtain ⟨rfl, rfl⟩ := (pair_inj hB hI0).mp heq; exact hat,
     fun hat => ⟨i, y, hi, rfl, hat⟩⟩
  have huniq : ∀ i : N, lt i r → ∃! y : N, P (pair i y) := fun i hi =>
    (existsUnique_congr fun y => (hpair i y hi).symm).mp
      (hs.existsUnique_seqAt hB hI0 (lt_of_lt_of_le hB hI0 hi hrl))
  refine (existsUnique_congr fun s' => and_congr_right fun hs' => ?_).mp
    (existsUnique_isSeqCode_of_isSigma00 hB hI φ (by simp [φ])
      ![s, r] Fin.elim0 hP hbdd (fun _ ⟨i, y, hi, hp, _⟩ => ⟨i, y, hi, hp⟩) huniq)
  simp only [isSeqPrefix_iff_of_isSeqCode hB hI0 hs' hs, hrl, true_and]
  exact forall₂_congr fun i y => imp_congr_right fun hi => iff_congr Iff.rfl (hpair i y hi)

/-- Every coded sequence of length `l + 1` arises by extending a unique predecessor sequence of
length `l` by a unique last entry. -/
theorem existsUnique_extendsSeq_of_isSeqCode_add_one (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 1) {s l : N} (hs : IsSeqCode s (add l one)) :
    ∃! p : N × N, ExtendsSeq p.1 l p.2 s := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨s₀, ⟨hs₀, hpref⟩, -⟩ :=
    existsUnique_prefix_of_isSeqCode hB hI hs (le_of_lt (lt_add_one hB l))
  obtain ⟨j, hj, -⟩ := hs.existsUnique_seqAt hB hI0 (lt_add_one hB l)
  have hext : ExtendsSeq s₀ l j s := (extendsSeq_def s₀ l j s).mpr
    ⟨hs₀, hs, ((isSeqPrefix_iff_of_isSeqCode hB hI0 hs₀ hs).mp hpref).2, hj⟩
  refine ⟨(s₀, j), hext, fun ⟨s₁, j₁⟩ h₁ => ?_⟩
  obtain ⟨rfl, -, rfl⟩ := h₁.eq_of_extendsSeq hB hI0 hext
  rfl

end Coding

end TauCeti.SecondOrderArithmetic.L2
