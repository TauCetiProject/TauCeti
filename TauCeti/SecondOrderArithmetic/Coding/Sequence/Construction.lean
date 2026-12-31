/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Formula
import TauCeti.SecondOrderArithmetic.Subsystems.BoundedComprehension

/-!
# Existence and uniqueness of finite sequence codes in models of `RCA₀`

This file proves the closure and coding theorems for canonical Gödel `β`-sequence codes using the
`Σ⁰₀` formulas of `Coding.Sequence.Formula` [S, II.2.6]:

* `L2.IsIncSeq.le_of_seqAt`: entries of a strictly increasing sequence dominate their index.
* `L2.existsUnique_isSeqCode_of_isSigma01`: every `Σ⁰₁`-definable relation that is total and
  functional on `{i | i < l}` has a unique canonical sequence code of length `l`.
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

/-- `Σ⁰₁` formula defining the bounded pair graph
`{p | ∃ i < l, ∃ j < k, p = pair i j ∧ φ(i, j)}` in context `(xs, l, k, p)`. -/
private def seqGraphFormula {n s : ℕ} (φ : BareFormula L2 (n + 2) s) :
    BareFormula L2 (n + 3) s :=
  let σ : Fin (n + 3) → L2.Term (Empty ⊕ Fin (n + 6)) :=
    Fin.snoc
      (Fin.snoc
        (Fin.snoc (fun i : Fin n => &(Fin.castAdd 6 i))
          (&(Fin.last (n + 4)).castSucc))
        (&(Fin.last (n + 5))))
      (&(Fin.last (n + 3)).castSucc.castSucc)
  ∃ⁿ (exLtN (&(Fin.last n).castSucc.castSucc.castSucc)
    (exLtN (&(Fin.last (n + 1)).castSucc.castSucc.castSucc)
      ((&(Fin.last (n + 2)).castSucc.castSucc.castSucc ='
          pairTerm (&(Fin.last (n + 4)).castSucc) (&(Fin.last (n + 5)))) ⊓
        φ.boundExN.substBoundN σ)))

private theorem isSigma01_seqGraphFormula {n s : ℕ} {φ : BareFormula L2 (n + 2) s}
    (hφ : φ.IsSigma0 1) : (seqGraphFormula φ).IsSigma0 1 :=
  .exN (.of_isSigma00 (by simp [hφ.isSigma00_boundExN.substBoundN]))

/-! ### Existence and uniqueness of sequence codes -/

section Coding

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

private theorem realize_seqGraphFormula (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {n s : ℕ} (φ : BareFormula L2 (n + 2) s)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (l k p : N) :
    (seqGraphFormula φ).Realize M (Fin.snoc (Fin.snoc (Fin.snoc xs l) k) p) Xs ↔
      ∃ i j : N, lt i l ∧ lt j k ∧ p = pair i j ∧
        φ.Realize M (Fin.snoc (Fin.snoc xs i) j) Xs := by
  simp only [seqGraphFormula, BareFormula.Realize, SecondOrder.BoundedFormula.realize_exN,
    realize_exLtN, SecondOrder.BoundedFormula.realize_inf,
    SecondOrder.BoundedFormula.realize_equal, realize_pairTerm,
    SecondOrder.BoundedFormula.realize_substBoundN_snoc,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc]
  have hxs : ∀ (w i j : N),
      (fun t : Fin (n + 2) =>
        ((Fin.snoc (Fin.snoc (fun a : Fin n => Term.var (Sum.inr (Fin.castAdd 6 a)))
            (Term.var (Sum.inr (Fin.last (n + 4)).castSucc)))
          (Term.var (Sum.inr (Fin.last (n + 5)))) :
            Fin (n + 2) → L2.Term (Empty ⊕ Fin (n + 6))) t).realize
          (Sum.elim Empty.elim
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs l) k) p) w) i) j))) =
        Fin.snoc (Fin.snoc xs i) j := fun w i j => by
    funext t
    refine Fin.lastCases ?_ (fun t => Fin.lastCases ?_ (fun a => ?_) t) t
    · simp
    · simp
    · simp only [Fin.snoc_castSucc, FirstOrder.Language.Term.realize_var,
        Sum.elim_inr, Fin.snoc_castAdd (m := 5), Fin.snoc_castAdd (m := 4),
        Fin.snoc_castAdd (m := 3), Fin.snoc_castAdd (m := 2), Fin.snoc_castAdd (m := 1),
        Fin.snoc_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, id_eq]
  constructor
  · rintro ⟨w, i, hi, j, hj, hp, hφw⟩
    rw [hxs w i j] at hφw
    exact ⟨i, j, hi, hj, hp,
      (SecondOrder.BoundedFormula.realize_iff_exists_boundExN hB hI0).mpr ⟨w, hφw⟩⟩
  · rintro ⟨i, j, hi, hj, hp, hφij⟩
    obtain ⟨w, hφw⟩ := (SecondOrder.BoundedFormula.realize_iff_exists_boundExN hB hI0).mp hφij
    exact ⟨w, i, hi, j, hj, hp, by rwa [hxs w i j]⟩

/-- Every `Σ⁰₁`-definable relation `R(i, j)` that is total and functional on `{i | i < l}` in a
model of `basicAxioms` and `Σ⁰₁` induction has a unique canonical sequence code of length `l`. -/
theorem existsUnique_isSeqCode_of_isSigma01 (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {n s : ℕ} (φ : BareFormula L2 (n + 2) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) {l : N}
    {R : N → N → Prop}
    (hR : ∀ i j : N, lt i l → (φ.Realize M (Fin.snoc (Fin.snoc xs i) j) Xs ↔ R i j))
    (huniq : ∀ i : N, lt i l → ∃! j : N, R i j) :
    ∃! c : N, IsSeqCode c l ∧ ∀ i j : N, lt i l → (SeqAt c i j ↔ R i j) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨k, hk⟩ := exists_witness_bound_sigma01 hB hI φ hφ xs Xs l
  have hbound : ∀ i j : N, lt i l → R i j → lt j k := fun i j hi hij => by
    obtain ⟨j', hj', hφj'⟩ := hk i hi ⟨j, (hR i j hi).mpr hij⟩
    have heq := (huniq i hi).unique ((hR i j' hi).mp hφj') hij
    exact heq ▸ hj'
  obtain ⟨c, hc, -⟩ := existsUnique_codesFiniteSet_bounded_sigma01 hB hI
    (seqGraphFormula φ) (isSigma01_seqGraphFormula hφ) (Fin.snoc (Fin.snoc xs l) k) Xs (pair l k)
  let S : Set N := {p : N | ∃ i j : N, lt i l ∧ p = pair i j ∧ R i j}
  have hset : {p : N | lt p (pair l k) ∧
      (seqGraphFormula φ).Realize M (Fin.snoc (Fin.snoc (Fin.snoc xs l) k) p) Xs} = S := by
    ext p
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, realize_seqGraphFormula hB hI0]
    refine ⟨fun ⟨_, i, j, hi, _, hp, hφij⟩ => ⟨i, j, hi, hp, (hR i j hi).mp hφij⟩,
      fun ⟨i, j, hi, hp, hij⟩ => ?_⟩
    have hjk : lt j k := hbound i j hi hij
    exact ⟨hp ▸ pair_lt_pair_of_lt hB hI0 hi hjk, i, j, hi, hjk, hp, (hR i j hi).mpr hij⟩
  rw [hset] at hc
  have hpair : ∀ i j : N, lt i l → (pair i j ∈ S ↔ R i j) := fun i j hi =>
    ⟨fun ⟨_, _, _, heq, h⟩ => by obtain ⟨rfl, rfl⟩ := (pair_inj hB hI0).mp heq; exact h,
     fun h => ⟨i, j, hi, rfl, h⟩⟩
  obtain ⟨hseq, hmem⟩ := isSeqCode_of_codesFiniteSet hB hI0 hc
    (fun _ ⟨i, j, hi, hp, _⟩ => ⟨i, j, hi, hp⟩)
    (fun i hi => (existsUnique_congr fun j => (hpair i j hi).symm).mp (huniq i hi))
  have hiff : ∀ i j : N, lt i l → (SeqAt c i j ↔ R i j) :=
    fun i j hi => (hmem i j).trans (hpair i j hi)
  exact ⟨c, ⟨hseq, hiff⟩, fun c' ⟨hc', heq'⟩ =>
    hc'.ext hB hI0 hseq fun i j hi => (heq' i j hi).trans (hiff i j hi).symm⟩

/-- For any `c k : N`, there is a unique canonical code of the finite constant sequence of
length `k` whose entries are all equal to `c` in any model of `basicAxioms` and `Σ⁰₁` induction. -/
theorem existsUnique_constSeqCode (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) (c k : N) :
    ∃! s : N, IsSeqCode s k ∧ ∀ i j : N, lt i k → (SeqAt s i j ↔ j = c) :=
  existsUnique_isSeqCode_of_isSigma01 hB hI (&2 =' &0) (.of_isSigma00 (by simp))
    ![c] Fin.elim0 (fun _ _ _ => by simp [BareFormula.Realize]) (fun _ _ => existsUnique_eq)

/-- For every length `l`, there exists a unique canonical strictly increasing identity sequence
`⟨0, 1, …, l - 1⟩` in any model of `basicAxioms` and `Σ⁰₁` induction. -/
theorem existsUnique_incSeq_id (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) (l : N) :
    ∃! s : N, IsIncSeq s l ∧ ∀ i j : N, lt i l → (SeqAt s i j ↔ i = j) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  refine (existsUnique_congr fun s => ?_).mp
    (existsUnique_isSeqCode_of_isSigma01 hB hI (&0 =' &1) (.of_isSigma00 (by simp))
      Fin.elim0 Fin.elim0 (l := l) (R := Eq)
      (fun i j _ => by
        simp only [BareFormula.Realize, SecondOrder.BoundedFormula.realize_equal,
          FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr]
        exact Iff.rfl)
      (fun _ _ => existsUnique_eq'))
  refine ⟨fun ⟨hs, hiff⟩ => ?_, fun ⟨hinc, hiff⟩ => ⟨((isIncSeq_def s l).mp hinc).1, hiff⟩⟩
  refine ⟨(isIncSeq_def s l).mpr ⟨hs, fun i₁ i₂ y₁ y₂ h12 h2 hy₁ hy₂ => ?_⟩, hiff⟩
  rw [← (hiff i₁ y₁ (lt_trans hB hI0 h12 h2)).mp hy₁, ← (hiff i₂ y₂ h2).mp hy₂]
  exact h12

/-- Concatenation of any two coded sequences exists and is unique. -/
theorem existsUnique_concatSeq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {s₁ l₁ s₂ l₂ : N} (h₁ : IsSeqCode s₁ l₁) (h₂ : IsSeqCode s₂ l₂) :
    ∃! t : N, ConcatSeq s₁ l₁ s₂ l₂ t := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 6 0 :=
    (ltFormula (&4) (&1) ⊓ seqAtFormula (&0) (&4) (&5)) ⊔
    exLtN (&3) ((&4 =' (&1 + &6)) ⊓ seqAtFormula (&2) (&6) (&5))
  let R : N → N → Prop := fun i y =>
    (lt i l₁ ∧ SeqAt s₁ i y) ∨ ∃ r : N, lt r l₂ ∧ i = add l₁ r ∧ SeqAt s₂ r y
  have hR : ∀ i y : N, lt i (add l₁ l₂) →
      (φ.Realize M (Fin.snoc (Fin.snoc ![s₁, l₁, s₂, l₂] i) y) Fin.elim0 ↔ R i y) := fun i y _ => by
    simp [φ, R, BareFormula.Realize, realize_seqAtFormula hB hI0]
  have hleft : ∀ i y : N, lt i l₁ → (R i y ↔ SeqAt s₁ i y) := fun i y hi =>
    ⟨fun h => h.elim (fun h => h.2)
        (fun ⟨r, _, heq, _⟩ => absurd (lt_of_lt_of_le hB hI0 hi
          (heq ▸ le_add_right hB hI0 l₁ r)) (lt_irrefl hB hI0 i)),
     fun hat => .inl ⟨hi, hat⟩⟩
  have hright : ∀ k y : N, lt k l₂ → (R (add l₁ k) y ↔ SeqAt s₂ k y) := fun k y hk =>
    ⟨fun h => h.elim
        (fun ⟨hi', _⟩ => absurd (lt_of_lt_of_le hB hI0 hi'
          (le_add_right hB hI0 l₁ k)) (lt_irrefl hB hI0 _))
        (fun ⟨_, _, heq, hat⟩ => add_left_cancel hB hI0 heq ▸ hat),
     fun hat => .inr ⟨k, hk, rfl, hat⟩⟩
  have huniq : ∀ i : N, lt i (add l₁ l₂) → ∃! y : N, R i y := fun i hi => by
    rcases lt_or_exists_add_of_lt_add hB hI0 hi with hlt | ⟨k, hk, rfl⟩
    · exact (existsUnique_congr fun y => (hleft i y hlt).symm).mp (h₁.existsUnique_seqAt hB hI0 hlt)
    · exact (existsUnique_congr fun y => (hright k y hk).symm).mp (h₂.existsUnique_seqAt hB hI0 hk)
  obtain ⟨t, ⟨ht, hmem⟩, -⟩ :=
    existsUnique_isSeqCode_of_isSigma01 hB hI φ (.of_isSigma00 (by simp [φ]))
      ![s₁, l₁, s₂, l₂] Fin.elim0 hR huniq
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
    ∃! s : N, IsSeqCode s l ∧ ∀ i j : N, lt i l → (SeqAt s i j ↔ pair i j ∈ f) :=
  existsUnique_isSeqCode_of_isSigma01 hB hI (.bdMem (pairTerm (&0) (&1)) 0)
    (.of_isSigma00 (by simp)) Fin.elim0 ![f]
    (fun _ _ _ => by
      simp only [BareFormula.Realize, SecondOrder.BoundedFormula.realize_bdMem, realize_pairTerm,
        FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
        Matrix.cons_val_zero]
      exact Iff.rfl) hf

/-- Every coded sequence `s` of length `l` has a unique prefix of any length `r ≤ l`. -/
theorem existsUnique_prefix_of_isSeqCode (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {s l r : N} (hs : IsSeqCode s l) (hrl : le r l) :
    ∃! s' : N, IsSeqCode s' r ∧ IsSeqPrefix s' s := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  refine (existsUnique_congr fun s' => and_congr_right fun hs' => ?_).mp
    (existsUnique_isSeqCode_of_isSigma01 hB hI (seqAtFormula (&0) (&1) (&2))
      (.of_isSigma00 (by simp)) ![s] Fin.elim0 (l := r)
      (fun _ _ _ => by simp [BareFormula.Realize, realize_seqAtFormula hB hI0])
      (fun i hi => hs.existsUnique_seqAt hB hI0 (lt_of_lt_of_le hB hI0 hi hrl)))
  simp [isSeqPrefix_iff_of_isSeqCode hB hI0 hs' hs, hrl]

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
