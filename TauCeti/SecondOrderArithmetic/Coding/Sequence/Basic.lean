/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.FiniteSet

/-!
# Finite sequences in models of `RCA₀`: definitions and elementary properties

This file defines canonical Gödel `β`-coding of finite sequences in an `L₂`-structure `N` on top
of the finite-set encoding `L2.BetaMem` and `L2.IsCanonBeta` [S, II.2.6]:

* `L2.SeqAt s i j`: entry relation `s(i) = j` for a canonically `β`-coded sequence `s`.
* `L2.IsSeqCode s l`: canonical code of a finite sequence of length `l`.
* `L2.IsBinarySeqCode s l`: binary sequence codes (`2^{<N}`) [S, I.10.1].
* `L2.IsSeqPrefix s t`: initial segment relation `s ⊆ t`.
* `L2.ExtendsSeq s l j s'`: single-element extension `s' = s ⌢ ⟨j⟩`.
* `L2.ConcatSeq s₁ l₁ s₂ l₂ t`: sequence concatenation `t = s₁ ⌢ s₂`.
* `L2.IsIncSeq s n`: strictly increasing sequence codes.

In models of `basicAxioms` and `Σ⁰₀` induction, canonical sequence codes have bounded lengths and
entries, determine their length uniquely, satisfy extensionality (`L2.IsSeqCode.ext`), and enjoy
the basic laws of prefixes, extensions, concatenation, and strictly increasing sequences.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.2.6.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-! ### Semantic predicates for coded finite sequences -/

/-- Entry relation `s(i) = j` for a canonically `β`-coded sequence `s` [S, II.2.6]. -/
def SeqAt {N : Type w} [L2.Structure N] (s i j : N) : Prop :=
  ∃ k m n : N, IsCanonBeta s k m n ∧ BetaMem k m n (pair i j)

theorem seqAt_def {N : Type w} [L2.Structure N] (s i j : N) :
    SeqAt s i j ↔ ∃ k m n : N, IsCanonBeta s k m n ∧ BetaMem k m n (pair i j) :=
  (Iff.rfl)

/-- `s` is the canonical Gödel `β`-code of a finite sequence of length `l` [S, II.2.6]. -/
def IsSeqCode {N : Type w} [L2.Structure N] (s l : N) : Prop :=
  ∃ k m n : N, IsCanonBeta s k m n ∧
    (∀ p : N, BetaMem k m n p → ∃ i j : N, lt i l ∧ p = pair i j) ∧
    (∀ i : N, lt i l → ∃! j : N, BetaMem k m n (pair i j))

theorem isSeqCode_def {N : Type w} [L2.Structure N] (s l : N) :
    IsSeqCode s l ↔
      ∃ k m n : N, IsCanonBeta s k m n ∧
        (∀ p : N, BetaMem k m n p → ∃ i j : N, lt i l ∧ p = pair i j) ∧
        (∀ i : N, lt i l → ∃! j : N, BetaMem k m n (pair i j)) :=
  (Iff.rfl)

/-- `s` is the canonical code of a binary sequence of length `l` (all entries `0` or `1`)
[S, I.10.1]. -/
def IsBinarySeqCode {N : Type w} [L2.Structure N] (s l : N) : Prop :=
  IsSeqCode s l ∧ ∀ i j : N, lt i l → SeqAt s i j → j = zero ∨ j = one

theorem isBinarySeqCode_def {N : Type w} [L2.Structure N] (s l : N) :
    IsBinarySeqCode s l ↔
      IsSeqCode s l ∧ ∀ i j : N, lt i l → SeqAt s i j → j = zero ∨ j = one :=
  (Iff.rfl)

/-- `s` is an initial segment of `t` (`s ⊆ t`) as canonically coded finite sequences [S, II.2.6]. -/
def IsSeqPrefix {N : Type w} [L2.Structure N] (s t : N) : Prop :=
  ∃ l₁ l₂ : N, IsSeqCode s l₁ ∧ IsSeqCode t l₂ ∧ le l₁ l₂ ∧
    ∀ i j : N, lt i l₁ → (SeqAt s i j ↔ SeqAt t i j)

theorem isSeqPrefix_def {N : Type w} [L2.Structure N] (s t : N) :
    IsSeqPrefix s t ↔
      ∃ l₁ l₂ : N, IsSeqCode s l₁ ∧ IsSeqCode t l₂ ∧ le l₁ l₂ ∧
        ∀ i j : N, lt i l₁ → (SeqAt s i j ↔ SeqAt t i j) :=
  (Iff.rfl)

/-- `s'` extends the coded sequence `s` (of length `l`) by appending `j` [S, II.2.6]. -/
def ExtendsSeq {N : Type w} [L2.Structure N] (s l j s' : N) : Prop :=
  IsSeqCode s l ∧ IsSeqCode s' (add l one) ∧
    (∀ i y : N, lt i l → (SeqAt s i y ↔ SeqAt s' i y)) ∧ SeqAt s' l j

theorem extendsSeq_def {N : Type w} [L2.Structure N] (s l j s' : N) :
    ExtendsSeq s l j s' ↔
      IsSeqCode s l ∧ IsSeqCode s' (add l one) ∧
        (∀ i y : N, lt i l → (SeqAt s i y ↔ SeqAt s' i y)) ∧ SeqAt s' l j :=
  (Iff.rfl)

/-- `t` is the concatenation `s₁ ⌢ s₂` of coded sequences `s₁` (length `l₁`) and `s₂`
(length `l₂`) [S, II.2.6]. -/
def ConcatSeq {N : Type w} [L2.Structure N] (s₁ l₁ s₂ l₂ t : N) : Prop :=
  IsSeqCode s₁ l₁ ∧ IsSeqCode s₂ l₂ ∧ IsSeqCode t (add l₁ l₂) ∧
    (∀ i y : N, lt i l₁ → (SeqAt t i y ↔ SeqAt s₁ i y)) ∧
    (∀ i y : N, lt i l₂ → (SeqAt t (add l₁ i) y ↔ SeqAt s₂ i y))

theorem concatSeq_def {N : Type w} [L2.Structure N] (s₁ l₁ s₂ l₂ t : N) :
    ConcatSeq s₁ l₁ s₂ l₂ t ↔
      IsSeqCode s₁ l₁ ∧ IsSeqCode s₂ l₂ ∧ IsSeqCode t (add l₁ l₂) ∧
        (∀ i y : N, lt i l₁ → (SeqAt t i y ↔ SeqAt s₁ i y)) ∧
        (∀ i y : N, lt i l₂ → (SeqAt t (add l₁ i) y ↔ SeqAt s₂ i y)) :=
  (Iff.rfl)

/-- `s` codes a strictly increasing sequence of length `n`. -/
def IsIncSeq {N : Type w} [L2.Structure N] (s n : N) : Prop :=
  IsSeqCode s n ∧
    ∀ i₁ i₂ y₁ y₂ : N, lt i₁ i₂ → lt i₂ n → SeqAt s i₁ y₁ → SeqAt s i₂ y₂ → lt y₁ y₂

theorem isIncSeq_def {N : Type w} [L2.Structure N] (s n : N) :
    IsIncSeq s n ↔
      IsSeqCode s n ∧
        ∀ i₁ i₂ y₁ y₂ : N, lt i₁ i₂ → lt i₂ n → SeqAt s i₁ y₁ → SeqAt s i₂ y₂ → lt y₁ y₂ :=
  (Iff.rfl)

/-! ### Elementary properties -/

/-- A canonical finite-set code of the graph of a total function on `{i | i < l}` is a
canonical sequence code of length `l`. -/
theorem isSeqCode_of_codesFiniteSet {N : Type w} [L2.Structure N] {s l : N} {X : Set N}
    (hs : CodesFiniteSet s X)
    (hdom : ∀ p ∈ X, ∃ i j : N, lt i l ∧ p = pair i j)
    (hfun : ∀ i : N, lt i l → ∃! j : N, pair i j ∈ X) :
    IsSeqCode s l := by
  obtain ⟨k, m, n, hc, hmem⟩ := codesFiniteSet_iff_exists_isCanonBeta.mp hs
  exact ⟨k, m, n, hc,
    fun p hp => hdom p ((hmem p).mpr hp),
    fun i hi => (existsUnique_congr fun j => hmem (pair i j)).mp (hfun i hi)⟩

section Basic

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- `0` canonically codes the empty sequence of length `0` in any model of `basicAxioms`. -/
theorem isSeqCode_zero_zero (hB : M ⊨ basicAxioms) : IsSeqCode (zero : N) zero :=
  isSeqCode_of_codesFiniteSet (codesFiniteSet_zero_empty hB)
    (fun _ hp => absurd hp (Set.notMem_empty _))
    (fun i hi => absurd hi (not_lt_zero hB i))

/-- `0` canonically codes the empty binary sequence of length `0` in any model of `basicAxioms`. -/
theorem isBinarySeqCode_zero_zero (hB : M ⊨ basicAxioms) : IsBinarySeqCode (zero : N) zero :=
  ⟨isSeqCode_zero_zero hB, fun i _ hi => absurd hi (not_lt_zero hB i)⟩

/-- `0` canonically codes the empty strictly increasing sequence in any model of `basicAxioms`. -/
theorem isIncSeq_zero_zero (hB : M ⊨ basicAxioms) : IsIncSeq (zero : N) zero :=
  ⟨isSeqCode_zero_zero hB, fun _ i₂ _ _ _ hi₂ => absurd hi₂ (not_lt_zero hB i₂)⟩

end Basic

section Properties

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- Given a canonical decomposition `IsCanonBeta s k m n`, `SeqAt s i j` agrees with
`BetaMem k m n (pair i j)`. -/
theorem seqAt_iff_betaMem_of_isCanonBeta {s k m n i j : N} (hc : IsCanonBeta s k m n) :
    SeqAt s i j ↔ BetaMem k m n (pair i j) := by
  refine ⟨?_, fun h => ⟨k, m, n, hc, h⟩⟩
  rintro ⟨k', m', n', hc', hm⟩
  obtain ⟨rfl, rfl, rfl⟩ := hc.eq_of_isCanonBeta hB hI hc'
  exact hm

/-- If `SeqAt s i j`, then the coded pair satisfies `(i, j) < s`. -/
theorem SeqAt.pair_lt {s i j : N} (h : SeqAt s i j) : lt (pair i j) s := by
  obtain ⟨k, m, n, hc, hm⟩ := h
  have hlt : lt (pair i j) k := ((betaMem_def k m n (pair i j)).mp hm).1
  have hcs : s = pair k (pair m n) := ((isCanonBeta_def s k m n).mp hc).1
  exact lt_of_lt_of_le hB hI hlt (hcs ▸ left_le_pair hB hI k (pair m n))

/-- If `SeqAt s i j`, then the index satisfies `i < s`. -/
theorem SeqAt.lt_left {s i j : N} (h : SeqAt s i j) : lt i s :=
  lt_of_le_of_lt hB hI (left_le_pair hB hI i j) (h.pair_lt hB hI)

/-- If `SeqAt s i j`, then the entry satisfies `j < s`. -/
theorem SeqAt.lt_right {s i j : N} (h : SeqAt s i j) : lt j s :=
  lt_of_le_of_lt hB hI (right_le_pair hB hI i j) (h.pair_lt hB hI)

/-- The empty sequence `0` has no entries. -/
theorem not_seqAt_zero (i j : N) : ¬ SeqAt (zero : N) i j :=
  fun h => not_lt_zero hB (pair i j) (h.pair_lt hB hI)

/-- The length of a coded sequence is bounded by its code: `IsSeqCode s l → l ≤ s`. -/
theorem IsSeqCode.le_self {s l : N} (h : IsSeqCode s l) : le l s := by
  by_cases hl : l = zero
  · exact hl ▸ zero_le hB hI s
  · obtain ⟨l', -, rfl⟩ := exists_eq_add_one_of_ne_zero hB hI hl
    obtain ⟨k, m, n, hc, -, huniq⟩ := h
    obtain ⟨j, hj, -⟩ := huniq l' (lt_add_one hB l')
    exact (add_one_le_iff hB hI).mpr ((SeqAt.lt_left hB hI) ⟨k, m, n, hc, hj⟩)

/-- The length of a coded sequence satisfies `l < s + 1`. -/
theorem IsSeqCode.lt_add_one {s l : N} (h : IsSeqCode s l) : lt l (add s one) :=
  (lt_add_one_iff hB).mpr (h.le_self hB hI)

/-- Every entry index of a coded sequence of length `l` lies strictly below `l`. -/
theorem IsSeqCode.lt_of_seqAt {s l i j : N} (h : IsSeqCode s l) (hat : SeqAt s i j) :
    lt i l := by
  obtain ⟨k, m, n, hc, hdom, -⟩ := h
  obtain ⟨i', j', hi', heq⟩ := hdom _ ((seqAt_iff_betaMem_of_isCanonBeta hB hI hc).mp hat)
  obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp heq
  exact hi'

/-- Every index `i < l` of a coded sequence of length `l` has a unique entry. -/
theorem IsSeqCode.existsUnique_seqAt {s l i : N} (h : IsSeqCode s l) (hi : lt i l) :
    ∃! j : N, SeqAt s i j := by
  obtain ⟨k, m, n, hc, -, huniq⟩ := h
  simpa only [seqAt_iff_betaMem_of_isCanonBeta hB hI hc] using huniq i hi

/-- Functionality of `SeqAt` for a coded sequence. -/
theorem IsSeqCode.eq_of_seqAt {s l i j₁ j₂ : N} (h : IsSeqCode s l)
    (h₁ : SeqAt s i j₁) (h₂ : SeqAt s i j₂) : j₁ = j₂ :=
  (h.existsUnique_seqAt hB hI (h.lt_of_seqAt hB hI h₁)).unique h₁ h₂

/-- A canonical sequence code determines its length uniquely. -/
theorem IsSeqCode.unique_length {s l₁ l₂ : N} (h₁ : IsSeqCode s l₁) (h₂ : IsSeqCode s l₂) :
    l₁ = l₂ := by
  rcases lt_trichotomy hB hI l₁ l₂ with hlt | heq | hgt
  · obtain ⟨j, hj, -⟩ := h₂.existsUnique_seqAt hB hI hlt
    exact absurd (h₁.lt_of_seqAt hB hI hj) (lt_irrefl hB hI l₁)
  · exact heq
  · obtain ⟨j, hj, -⟩ := h₁.existsUnique_seqAt hB hI hgt
    exact absurd (h₂.lt_of_seqAt hB hI hj) (lt_irrefl hB hI l₂)

/-- If `s` is a canonical sequence code of length `k` and satisfies an entry predicate `P l i v`
at some code length `l`, then every decoded entry `(i, v)` of `s` satisfies `P k i v`. -/
theorem IsSeqCode.entry_of_exists {P : N → N → N → Prop} {s k i v : N}
    (hsk : IsSeqCode s k)
    (h : ∃ l : N, IsSeqCode s l ∧ ∀ i v : N, lt i l → SeqAt s i v → P l i v)
    (hat : SeqAt s i v) : P k i v := by
  obtain ⟨l, hl, he⟩ := h
  obtain rfl := hl.unique_length hB hI hsk
  exact he i v (hsk.lt_of_seqAt hB hI hat) hat

/-- Extensionality for canonical sequence codes of the same length. -/
theorem IsSeqCode.ext {s₁ s₂ l : N} (h₁ : IsSeqCode s₁ l) (h₂ : IsSeqCode s₂ l)
    (hagree : ∀ i j : N, lt i l → (SeqAt s₁ i j ↔ SeqAt s₂ i j)) : s₁ = s₂ := by
  obtain ⟨k₁, m₁, n₁, hc₁, hdom₁, -⟩ := h₁
  obtain ⟨k₂, m₂, n₂, hc₂, hdom₂, -⟩ := h₂
  have hcode₁ : CodesFiniteSet s₁ {p : N | BetaMem k₁ m₁ n₁ p} :=
    codesFiniteSet_iff_exists_isCanonBeta.mpr ⟨k₁, m₁, n₁, hc₁, fun _ => Iff.rfl⟩
  have hcode₂ : CodesFiniteSet s₂ {p : N | BetaMem k₁ m₁ n₁ p} := by
    refine codesFiniteSet_iff_exists_isCanonBeta.mpr ⟨k₂, m₂, n₂, hc₂, fun p => ⟨?_, ?_⟩⟩
    · intro hp
      obtain ⟨i, j, hi, rfl⟩ := hdom₁ p hp
      exact (seqAt_iff_betaMem_of_isCanonBeta hB hI hc₂).mp
        ((hagree i j hi).mp ((seqAt_iff_betaMem_of_isCanonBeta hB hI hc₁).mpr hp))
    · intro hp
      obtain ⟨i, j, hi, rfl⟩ := hdom₂ p hp
      exact (seqAt_iff_betaMem_of_isCanonBeta hB hI hc₁).mp
        ((hagree i j hi).mpr ((seqAt_iff_betaMem_of_isCanonBeta hB hI hc₂).mpr hp))
  exact CodesFiniteSet.unique hB hI hcode₁ hcode₂

/-- The only canonical sequence code of length `0` is `0`. -/
theorem IsSeqCode.eq_zero_of_isSeqCode_zero {s : N} (hs : IsSeqCode s zero) : s = zero :=
  hs.ext hB hI (isSeqCode_zero_zero hB) fun i _ hi => absurd hi (not_lt_zero hB i)

/-- For any canonical finite-set code `s` of `X`, `SeqAt s i j` holds iff `pair i j ∈ X`. -/
theorem CodesFiniteSet.seqAt_iff {s i j : N} {X : Set N} (hs : CodesFiniteSet s X) :
    SeqAt s i j ↔ pair i j ∈ X := by
  obtain ⟨k, m, n, hc, hmem⟩ := codesFiniteSet_iff_exists_isCanonBeta.mp hs
  exact (seqAt_iff_betaMem_of_isCanonBeta hB hI hc).trans (hmem (pair i j)).symm

/-- Every entry of a binary sequence is strictly below `2 = 1 + 1`. -/
theorem IsBinarySeqCode.lt_two_of_seqAt {s l i j : N} (hs : IsBinarySeqCode s l)
    (h : SeqAt s i j) : lt j (add one one) := by
  rcases hs.2 i j (hs.1.lt_of_seqAt hB hI h) h with rfl | rfl
  · exact lt_trans hB hI (zero_lt_one hB hI) (lt_add_one hB one)
  · exact lt_add_one hB one

/-- `IsBinarySeqCode` is equivalent to `IsSeqCode` with all entries strictly below `2 = 1 + 1`. -/
theorem isBinarySeqCode_iff_lt_two {s l : N} :
    IsBinarySeqCode s l ↔
      IsSeqCode s l ∧ ∀ i j : N, lt i l → SeqAt s i j → lt j (add one one) := by
  refine ⟨fun h => ⟨h.1, fun _ _ _ hj => h.lt_two_of_seqAt hB hI hj⟩,
    fun ⟨hs, hlt⟩ => ⟨hs, fun i j hi hj => ?_⟩⟩
  rcases (le_def j one).mp ((lt_add_one_iff hB).mp (hlt i j hi hj)) with h | rfl
  · exact .inl (le_antisymm hB hI
      ((lt_add_one_iff hB).mp (by rwa [zero_add hB hI])) (zero_le hB hI j))
  · exact .inr rfl

end Properties

section PureProperties

variable {N : Type w} [L2.Structure N]

/-- Every binary sequence code is a sequence code. -/
theorem IsBinarySeqCode.isSeqCode {s l : N} (h : IsBinarySeqCode s l) : IsSeqCode s l := h.1

/-- Reflexivity of `IsSeqPrefix` on coded sequences. -/
theorem IsSeqPrefix.refl {s l : N} (h : IsSeqCode s l) : IsSeqPrefix s s :=
  ⟨l, l, h, h, le_refl l, fun _ _ _ => Iff.rfl⟩

/-- A single-element extension has the original sequence as a prefix. -/
theorem ExtendsSeq.isSeqPrefix {s l j s' : N} {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (h : ExtendsSeq s l j s') : IsSeqPrefix s s' :=
  ⟨l, add l one, h.1, h.2.1, le_of_lt (lt_add_one hB l), h.2.2.1⟩

/-- Right identity law for concatenation with the empty sequence `0`. -/
theorem concatSeq_zero_right {s l : N} {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hs : IsSeqCode s l) :
    ConcatSeq s l (zero : N) zero s :=
  ⟨hs, isSeqCode_zero_zero hB, by rwa [add_zero hB],
    fun _ _ _ => Iff.rfl, fun i _ hi => absurd hi (not_lt_zero hB i)⟩

end PureProperties

section Properties2

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- Characterization of `IsSeqPrefix s t` when the lengths of `s` and `t` are known. -/
theorem isSeqPrefix_iff_of_isSeqCode {s l₁ t l₂ : N} (hs : IsSeqCode s l₁)
    (ht : IsSeqCode t l₂) :
    IsSeqPrefix s t ↔ le l₁ l₂ ∧ ∀ i j : N, lt i l₁ → (SeqAt s i j ↔ SeqAt t i j) := by
  refine ⟨?_, fun ⟨hle, hagree⟩ => ⟨l₁, l₂, hs, ht, hle, hagree⟩⟩
  rintro ⟨l₁', l₂', hs', ht', hle, hagree⟩
  obtain rfl := hs.unique_length hB hI hs'
  obtain rfl := ht.unique_length hB hI ht'
  exact ⟨hle, hagree⟩

/-- Transitivity of `IsSeqPrefix`. -/
theorem IsSeqPrefix.trans {s t u : N} (hst : IsSeqPrefix s t) (htu : IsSeqPrefix t u) :
    IsSeqPrefix s u := by
  obtain ⟨l₁, l₂, hs, ht, h12, hst_eq⟩ := hst
  obtain ⟨l₂', l₃, ht', hu, h23, htu_eq⟩ := htu
  obtain rfl := ht.unique_length hB hI ht'
  exact ⟨l₁, l₃, hs, hu, le_trans hB hI h12 h23, fun i j hi =>
    (hst_eq i j hi).trans (htu_eq i j (lt_of_lt_of_le hB hI hi h12))⟩

/-- Antisymmetry of `IsSeqPrefix`. -/
theorem IsSeqPrefix.antisymm {s t : N} (hst : IsSeqPrefix s t) (hts : IsSeqPrefix t s) :
    s = t := by
  obtain ⟨l₁, l₂, hs, ht, h12, hst_eq⟩ := hst
  have h21 := ((isSeqPrefix_iff_of_isSeqCode hB hI ht hs).mp hts).1
  obtain rfl := le_antisymm hB hI h12 h21
  exact hs.ext hB hI ht hst_eq

/-- Of two prefixes of the same coded sequence, the shorter is a prefix of the longer. -/
theorem IsSeqPrefix.isSeqPrefix_of_le {u s t lu ls : N} (hut : IsSeqPrefix u t)
    (hst : IsSeqPrefix s t) (hu : IsSeqCode u lu) (hs : IsSeqCode s ls) (hle : le lu ls) :
    IsSeqPrefix u s := by
  obtain ⟨lu', -, hu', -, -, hagu⟩ := hut
  obtain ⟨ls', -, hs', -, -, hags⟩ := hst
  obtain rfl := hu.unique_length hB hI hu'
  obtain rfl := hs.unique_length hB hI hs'
  exact (isSeqPrefix_iff_of_isSeqCode hB hI hu hs).mpr ⟨hle, fun i j hi =>
    (hagu i j hi).trans (hags i j (lt_of_lt_of_le hB hI hi hle)).symm⟩

/-- The empty sequence `0` is a prefix of every coded sequence. -/
theorem isSeqPrefix_zero_of_isSeqCode {t l : N} (ht : IsSeqCode t l) :
    IsSeqPrefix (zero : N) t :=
  ⟨zero, l, isSeqCode_zero_zero hB, ht, zero_le hB hI l, fun i _ hi => absurd hi (not_lt_zero hB i)⟩

/-- Any prefix of a binary sequence is a binary sequence of at most the same length. -/
theorem IsSeqPrefix.isBinarySeqCode {s t l₂ : N} (hp : IsSeqPrefix s t)
    (ht : IsBinarySeqCode t l₂) : ∃ l₁ : N, le l₁ l₂ ∧ IsBinarySeqCode s l₁ := by
  obtain ⟨l₁, l₂', hs, ht', h12, heq⟩ := hp
  obtain rfl := ht'.unique_length hB hI ht.1
  exact ⟨l₁, h12, hs, fun i j hi hat =>
    ht.2 i j (lt_of_lt_of_le hB hI hi h12) ((heq i j hi).mp hat)⟩

/-- A single-element extension of `s` by `j` is characterized entrywise. -/
theorem ExtendsSeq.seqAt_iff {s l j s' i y : N} (h : ExtendsSeq s l j s') :
    SeqAt s' i y ↔ (lt i l ∧ SeqAt s i y) ∨ (i = l ∧ y = j) := by
  obtain ⟨-, hs', hprev, hlast⟩ := h
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rcases (le_def i l).mp ((lt_add_one_iff hB).mp (hs'.lt_of_seqAt hB hI hy)) with hlt | rfl
    · exact .inl ⟨hlt, (hprev i y hlt).mpr hy⟩
    · exact .inr ⟨rfl, hs'.eq_of_seqAt hB hI hy hlast⟩
  · rcases hy with ⟨hlt, hy⟩ | ⟨rfl, rfl⟩
    · exact (hprev i y hlt).mp hy
    · exact hlast

/-- A single-element extension of a coded sequence is unique. -/
theorem ExtendsSeq.unique {s l j s₁ s₂ : N} (h₁ : ExtendsSeq s l j s₁) (h₂ : ExtendsSeq s l j s₂) :
    s₁ = s₂ := by
  refine h₁.2.1.ext hB hI h₂.2.1 fun i y hi => ?_
  rcases (le_def i l).mp ((lt_add_one_iff hB).mp hi) with hlt | rfl
  · exact (h₁.2.2.1 i y hlt).symm.trans (h₂.2.2.1 i y hlt)
  · exact ⟨fun h => by rw [h₁.2.1.eq_of_seqAt hB hI h h₁.2.2.2]; exact h₂.2.2.2,
      fun h => by rw [h₂.2.1.eq_of_seqAt hB hI h h₂.2.2.2]; exact h₁.2.2.2⟩

/-- A single-element extension uniquely determines its predecessor, length, and appended entry. -/
theorem ExtendsSeq.eq_of_extendsSeq {s₁ l₁ j₁ s₂ l₂ j₂ s' : N}
    (h₁ : ExtendsSeq s₁ l₁ j₁ s') (h₂ : ExtendsSeq s₂ l₂ j₂ s') :
    s₁ = s₂ ∧ l₁ = l₂ ∧ j₁ = j₂ := by
  have hl : l₁ = l₂ := add_one_injective hB (h₁.2.1.unique_length hB hI h₂.2.1)
  subst hl
  exact ⟨h₁.1.ext hB hI h₂.1 fun i y hi => (h₁.2.2.1 i y hi).trans (h₂.2.2.1 i y hi).symm,
    rfl, h₁.2.1.eq_of_seqAt hB hI h₁.2.2.2 h₂.2.2.2⟩

/-- If `s'` extends `s` (of length `l`) by `j`, then `s'` is a prefix of every extension `t` of
`s` whose entry at position `l` is `j`. -/
theorem ExtendsSeq.isSeqPrefix_of_seqAt {s l j s' t : N} (hext : ExtendsSeq s l j s')
    (hst : IsSeqPrefix s t) (ht : SeqAt t l j) : IsSeqPrefix s' t := by
  obtain ⟨l₁, l₂, hs, ht', -, hagree⟩ := hst
  obtain rfl := hs.unique_length hB hI hext.1
  refine ⟨add l₁ one, l₂, hext.2.1, ht', (add_one_le_iff hB hI).mpr (ht'.lt_of_seqAt hB hI ht),
    fun i y hi => ?_⟩
  rcases (le_def i l₁).mp ((lt_add_one_iff hB).mp hi) with hlt | rfl
  · exact (hext.2.2.1 i y hlt).symm.trans (hagree i y hlt)
  · exact ⟨fun h => hext.2.1.eq_of_seqAt hB hI h hext.2.2.2 ▸ ht,
      fun h => ht'.eq_of_seqAt hB hI h ht ▸ hext.2.2.2⟩

/-- Extending a binary sequence by `0` or `1` yields a binary sequence. -/
theorem ExtendsSeq.isBinarySeqCode {s l j s' : N} (hext : ExtendsSeq s l j s')
    (hbin : IsBinarySeqCode s l) (hj : j = zero ∨ j = one) :
    IsBinarySeqCode s' (add l one) := by
  refine ⟨hext.2.1, fun i y hi hat => ?_⟩
  rcases (le_def i l).mp ((lt_add_one_iff hB).mp hi) with hlt | rfl
  · exact hbin.2 i y hlt ((hext.2.2.1 i y hlt).mpr hat)
  · rwa [hext.2.1.eq_of_seqAt hB hI hat hext.2.2.2]

/-- The left factor of a concatenation is a prefix of the concatenation. -/
theorem ConcatSeq.isSeqPrefix_left {s₁ l₁ s₂ l₂ t : N} (h : ConcatSeq s₁ l₁ s₂ l₂ t) :
    IsSeqPrefix s₁ t :=
  ⟨l₁, add l₁ l₂, h.1, h.2.2.1, le_add_right hB hI l₁ l₂, fun i y hi => (h.2.2.2.1 i y hi).symm⟩

/-- Concatenation of coded sequences is characterized entrywise. -/
theorem ConcatSeq.seqAt_iff {s₁ l₁ s₂ l₂ t i y : N} (h : ConcatSeq s₁ l₁ s₂ l₂ t) :
    SeqAt t i y ↔
      (lt i l₁ ∧ SeqAt s₁ i y) ∨
        ∃ r : N, lt r l₂ ∧ i = add l₁ r ∧ SeqAt s₂ r y := by
  obtain ⟨-, -, ht, hleft, hright⟩ := h
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rcases lt_or_exists_add_of_lt_add hB hI (ht.lt_of_seqAt hB hI hy) with hlt | ⟨r, hr, rfl⟩
    · exact .inl ⟨hlt, (hleft i y hlt).mp hy⟩
    · exact .inr ⟨r, hr, rfl, (hright r y hr).mp hy⟩
  · rcases hy with ⟨hlt, hy⟩ | ⟨r, hr, rfl, hy⟩
    · exact (hleft i y hlt).mpr hy
    · exact (hright r y hr).mpr hy

/-- Concatenating `s` with a singleton sequence `t` of length `1` and entry `j` is equivalent
to extending `s` by `j`. -/
theorem concatSeq_one_iff_extendsSeq {s l t j u : N} (ht : IsSeqCode t one)
    (hj : SeqAt t zero j) :
    ConcatSeq s l t one u ↔ ExtendsSeq s l j u := by
  refine ⟨fun h => ⟨h.1, h.2.2.1, fun i y hi => (h.2.2.2.1 i y hi).symm, ?_⟩,
    fun h => ⟨h.1, ht, h.2.1, fun i y hi => (h.2.2.1 i y hi).symm, fun i y hi => ?_⟩⟩
  · have hz := (h.2.2.2.2 zero j (zero_lt_one hB hI)).mpr hj
    rwa [add_zero hB] at hz
  · have hi0 : i = zero := le_antisymm hB hI
      ((lt_add_one_iff hB).mp (by rwa [zero_add hB hI])) (zero_le hB hI i)
    subst hi0
    rw [add_zero hB]
    exact ⟨fun hy => h.2.1.eq_of_seqAt hB hI hy h.2.2.2 ▸ hj,
      fun hy => ht.eq_of_seqAt hB hI hy hj ▸ h.2.2.2⟩

/-- Concatenation of coded sequences is unique. -/
theorem ConcatSeq.unique {s₁ l₁ s₂ l₂ t₁ t₂ : N} (h₁ : ConcatSeq s₁ l₁ s₂ l₂ t₁)
    (h₂ : ConcatSeq s₁ l₁ s₂ l₂ t₂) : t₁ = t₂ := by
  refine h₁.2.2.1.ext hB hI h₂.2.2.1 fun i y hi => ?_
  rcases lt_or_exists_add_of_lt_add hB hI hi with hlt | ⟨k, hk, rfl⟩
  · exact (h₁.2.2.2.1 i y hlt).trans (h₂.2.2.2.1 i y hlt).symm
  · exact (h₁.2.2.2.2 k y hk).trans (h₂.2.2.2.2 k y hk).symm

/-- Associativity of sequence concatenation. -/
theorem ConcatSeq.assoc {s₁ l₁ s₂ l₂ s₃ l₃ s₁₂ s₂₃ t : N}
    (h₁₂ : ConcatSeq s₁ l₁ s₂ l₂ s₁₂) (h₁₂₃ : ConcatSeq s₁₂ (add l₁ l₂) s₃ l₃ t)
    (h₂₃ : ConcatSeq s₂ l₂ s₃ l₃ s₂₃) : ConcatSeq s₁ l₁ s₂₃ (add l₂ l₃) t := by
  have hcode : IsSeqCode t (add l₁ (add l₂ l₃)) := by
    rw [← add_assoc hB hI]; exact h₁₂₃.2.2.1
  refine ⟨h₁₂.1, h₂₃.2.2.1, hcode, fun i y hi => ?_, fun i y hi => ?_⟩
  · exact (h₁₂₃.2.2.2.1 i y (lt_of_lt_of_le hB hI hi (le_add_right hB hI l₁ l₂))).trans
      (h₁₂.2.2.2.1 i y hi)
  · rcases lt_or_exists_add_of_lt_add hB hI hi with hlt | ⟨r, hr, rfl⟩
    · exact (h₁₂₃.2.2.2.1 (add l₁ i) y ((add_lt_add_iff_left hB hI).mpr hlt)).trans
        ((h₁₂.2.2.2.2 i y hlt).trans (h₂₃.2.2.2.1 i y hlt).symm)
    · rw [← add_assoc hB hI]
      exact (h₁₂₃.2.2.2.2 r y hr).trans (h₂₃.2.2.2.2 r y hr).symm

/-- Concatenation of two binary sequences is binary. -/
theorem ConcatSeq.isBinarySeqCode {s₁ l₁ s₂ l₂ t : N} (hc : ConcatSeq s₁ l₁ s₂ l₂ t)
    (h₁ : IsBinarySeqCode s₁ l₁) (h₂ : IsBinarySeqCode s₂ l₂) :
    IsBinarySeqCode t (add l₁ l₂) := by
  refine ⟨hc.2.2.1, fun i y hi hat => ?_⟩
  rcases lt_or_exists_add_of_lt_add hB hI hi with hlt | ⟨k, hk, rfl⟩
  · exact h₁.2 i y hlt ((hc.2.2.2.1 i y hlt).mp hat)
  · exact h₂.2 k y hk ((hc.2.2.2.2 k y hk).mp hat)

/-- Left identity law for concatenation with the empty sequence `0`. -/
theorem concatSeq_zero_left {s l : N} (hs : IsSeqCode s l) :
    ConcatSeq (zero : N) zero s l s :=
  ⟨isSeqCode_zero_zero hB, hs, by rwa [zero_add hB hI],
    fun i _ hi => absurd hi (not_lt_zero hB i),
    fun i y _ => by rw [zero_add hB hI]⟩

/-- Any prefix of a strictly increasing sequence is strictly increasing of at most the same
length. -/
theorem IsIncSeq.of_isSeqPrefix {s t l₂ : N} (ht : IsIncSeq t l₂) (hst : IsSeqPrefix s t) :
    ∃ l₁ : N, le l₁ l₂ ∧ IsIncSeq s l₁ := by
  obtain ⟨l₁, l₂', hs, ht', hle, heq⟩ := hst
  obtain rfl := ht'.unique_length hB hI ht.1
  refine ⟨l₁, hle, hs, fun i₁ i₂ y₁ y₂ h12 h2 hy₁ hy₂ => ?_⟩
  exact ht.2 i₁ i₂ y₁ y₂ h12 (lt_of_lt_of_le hB hI h2 hle)
    ((heq i₁ y₁ (lt_trans hB hI h12 h2)).mp hy₁) ((heq i₂ y₂ h2).mp hy₂)

/-- Extending a strictly increasing sequence by a strictly larger element remains strictly
increasing. -/
theorem IsIncSeq.extendsSeq {s n y s' : N} (hinc : IsIncSeq s n) (hext : ExtendsSeq s n y s')
    (hlarge : ∀ i z : N, lt i n → SeqAt s i z → lt z y) : IsIncSeq s' (add n one) := by
  refine ⟨hext.2.1, fun i₁ i₂ y₁ y₂ h12 hi₂ h₁ h₂ => ?_⟩
  rcases (le_def i₂ n).mp ((lt_add_one_iff hB).mp hi₂) with hlt | rfl
  · exact hinc.2 i₁ i₂ y₁ y₂ h12 hlt ((hext.2.2.1 i₁ y₁ (lt_trans hB hI h12 hlt)).mpr h₁)
      ((hext.2.2.1 i₂ y₂ hlt).mpr h₂)
  · rw [hext.2.1.eq_of_seqAt hB hI h₂ hext.2.2.2]
    exact hlarge i₁ y₁ h12 ((hext.2.2.1 i₁ y₁ h12).mpr h₁)

end Properties2

end TauCeti.SecondOrderArithmetic.L2
