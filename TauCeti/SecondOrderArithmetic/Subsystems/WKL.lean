/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Tree
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Weak König's lemma and the formal system `WKL₀`

This file states weak König's lemma inside extensional `L₂`-models and as a single `L₂`-sentence,
defines the formal system `WKL₀ := RCA₀ ∪ {WKL}`, and proves that every model of `ACA₀` is a
model of `WKL₀` [S, I.10.1, I.10.2; DM, 5.6.13, 5.6.14(1)].

The semantic statement `SecondOrder.Model.ModelsWKL M` says that every coded infinite binary tree
`T ⊆ 2^{<N}` of `M` has a coded binary path. The sentence `WKL` expresses the same property using
the bounded `Σ⁰₀` sequence formulas of `Coding.Sequence.Formula`, and
`SecondOrder.Model.satisfies_WKL` identifies the two in every model of the basic axioms and `Σ⁰₀`
induction. Together with `models_WKL0_iff` this is the interface through which statements about
`WKL₀`, such as its `ω`-models and its separation from `RCA₀` and `ACA₀`, are reduced to coded
trees.

The proof that `ACA₀` proves `WKL` follows [S, I.10.2]: arithmetical comprehension yields the set
of nodes of `T` with extensions of every length, and then the set of nodes lying on the leftmost
path through it; the path is read off from these leftmost nodes, which are unique at each length.

## Main definitions

* `TauCeti.SecondOrder.Model.ModelsWKL`: weak König's lemma in an extensional `L₂`-model.
* `TauCeti.SecondOrderArithmetic.WKL`: weak König's lemma as an `L₂`-sentence.
* `TauCeti.SecondOrderArithmetic.WKL0`: the formal system `WKL₀ := RCA₀ ∪ {WKL}`.

## Main results

* `TauCeti.SecondOrder.Model.satisfies_WKL`: `M ⊨ WKL ↔ M.ModelsWKL`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff`: `M ⊨ WKL₀ ↔ M ⊨ RCA₀ ∧ M.ModelsWKL`.
* `TauCeti.SecondOrder.Model.modelsWKL_of_models_ACA0` and
  `TauCeti.SecondOrderArithmetic.models_WKL0_of_models_ACA0`: every model of `ACA₀` satisfies
  weak König's lemma, hence `WKL₀` [S, I.10.2; DM, 5.6.14(1)].
* `TauCeti.SecondOrderArithmetic.ACA0_entailsTheory_WKL0` and `WKL0_entailsTheory_RCA0`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.10.1–I.10.2.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Def. 5.6.13, Thm. 5.6.14.
-/

public section

universe w

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N]

/-- Weak König's lemma in `M`: every coded infinite binary tree has a coded binary path
[S, I.10.1; DM, 5.6.13]. -/
def ModelsWKL (M : Model N) : Prop :=
  ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ f : CodedSet M, f.IsPath T

theorem modelsWKL_def (M : Model N) :
    M.ModelsWKL ↔ ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ f : CodedSet M, f.IsPath T :=
  (Iff.rfl)

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- Weak König's lemma as an `L₂`-sentence: for every set `T`, if `T` is an infinite binary tree
then some set `f` codes a binary path through `T` [S, I.10.1; DM, 5.6.13]. -/
def WKL : Sentence L2 :=
  -- `T` (set variable `0`) is an infinite binary tree.
  let tree : BareFormula L2 0 1 :=
    (∀ⁿ (.bdMem (&0) 0 ⟹ ∃ⁿ L2.isBinarySeqCodeFormula (&0) (&1))) ⊓
    (∀ⁿ ∀ⁿ (.bdMem (&1) 0 ⟹ L2.isSeqPrefixFormula (&0) (&1) ⟹ .bdMem (&0) 0)) ⊓
    (∀ⁿ ∃ⁿ (.bdMem (&1) 0 ⊓ L2.isBinarySeqCodeFormula (&1) (&0)))
  -- `f` (set variable `1`) codes a binary path through `T` (set variable `0`).
  let path : BareFormula L2 0 2 :=
    (∀ⁿ (.bdMem (&0) 1 ⟹ ∃ⁿ ∃ⁿ (&0 =' L2.pairTerm (&1) (&2)))) ⊓
    (∀ⁿ ∃ⁿ (.bdMem (L2.pairTerm (&0) (&1)) 1 ⊓
      ∀ⁿ (.bdMem (L2.pairTerm (&0) (&2)) 1 ⟹ (&2 =' &1)))) ⊓
    (∀ⁿ ∃ⁿ (.bdMem (&1) 0 ⊓ L2.isSeqCodeFormula (&1) (&0) ⊓
      ∀ⁿ ∀ⁿ (L2.ltFormula (&2) (&0) ⟹
        (.bdMem (L2.pairTerm (&2) (&3)) 1 ⇔ L2.seqAtFormula (&1) (&2) (&3))))) ⊓
    (∀ⁿ ∀ⁿ (.bdMem (L2.pairTerm (&0) (&1)) 1 ⟹ ((&1 =' 0) ⊔ (&1 =' 1))))
  ∀ˢ (tree ⟹ ∃ˢ path)

/-- The formal system `WKL₀ := RCA₀ ∪ {WKL}` [S, I.10.1]. -/
def WKL0 : Theory L2 :=
  RCA0 ∪ {WKL}

theorem WKL0_def : WKL0 = RCA0 ∪ {WKL} :=
  (rfl)

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

/-- The sentence `WKL` holds in a model of the basic axioms and `Σ⁰₀` induction exactly when weak
König's lemma holds for its coded sets. -/
theorem satisfies_WKL {N : Type w} [L2.Structure N] {M : Model N} (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) : M ⊨ WKL ↔ M.ModelsWKL := by
  simp only [WKL, Sentence.realize_allS, BareFormula.Realize, BoundedFormula.realize_imp,
    BoundedFormula.realize_exS, BoundedFormula.realize_inf, BoundedFormula.realize_allN,
    BoundedFormula.realize_exN, BoundedFormula.realize_bdMem, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, BoundedFormula.realize_equal,
    L2.realize_isBinarySeqCodeFormula hB hI, L2.realize_isSeqPrefixFormula hB hI,
    L2.realize_isSeqCodeFormula hB hI, L2.realize_seqAtFormula hB hI, L2.realize_ltFormula,
    L2.realize_pairTerm, L2.realize_zero, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr]
  simp [Fin.snoc, Model.ModelsWKL, CodedSet.isInfiniteBinaryTree_def, CodedSet.isBinaryTree_def,
    CodedSet.isPath_def, CodedSet.isNatPath_def, CodedSet.isNatSeq_def, ExistsUnique, and_assoc]

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- A model satisfies `WKL₀` iff it satisfies `RCA₀` and weak König's lemma. -/
theorem models_WKL0_iff : M ⊨ WKL0 ↔ M ⊨ RCA0 ∧ M.ModelsWKL := by
  rw [WKL0_def, Theory.model_union_iff, Theory.model_singleton_iff]
  exact and_congr_right fun hM =>
    Model.satisfies_WKL (models_RCA0_iff.mp hM).1 (models_sigma0kInd_zero_of_models_RCA0 hM)

/-- Every model of `WKL₀` is a model of `RCA₀`. -/
theorem models_RCA0_of_models_WKL0 (hM : M ⊨ WKL0) : M ⊨ RCA0 :=
  (models_WKL0_iff.mp hM).1

/-- `WKL₀` semantically entails `RCA₀`. -/
theorem WKL0_entailsTheory_RCA0 : WKL0.EntailsTheory RCA0 :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM => models_RCA0_of_models_WKL0 hM

section ACA0

/-- A node `s` is extendible in `T` when it has extensions in `T` of arbitrarily large length. -/
private def Extendible (T : CodedSet M) (s : N) : Prop :=
  ∀ k : N, ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.IsSeqCode t l ∧ L2.le k l

private theorem Extendible.mem {T : CodedSet M} (hT : T.IsBinaryTree) {s : N}
    (hs : Extendible T s) : s ∈ T := by
  obtain ⟨t, ht, hst, -⟩ := hs L2.zero
  exact hT.isNatTree.mem_of_isSeqPrefix ht hst

private theorem Extendible.of_isSeqPrefix (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T : CodedSet M} {s t : N} (ht : Extendible T t) (hst : L2.IsSeqPrefix s t) :
    Extendible T s := fun k => by
  obtain ⟨u, hu, htu, hl⟩ := ht k
  exact ⟨u, hu, hst.trans hB hI htu, hl⟩

private theorem extendible_zero (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T : CodedSet M} (hT : T.IsInfiniteBinaryTree) : Extendible T L2.zero := fun k => by
  obtain ⟨t, ht, hbin⟩ := ((CodedSet.isInfiniteBinaryTree_def T).mp hT).2 k
  exact ⟨t, ht, L2.isSeqPrefix_zero_of_isSeqCode hB hI hbin.isSeqCode, k, hbin.isSeqCode,
    L2.le_refl k⟩

/-- An extendible node of a binary tree has an extendible immediate successor. -/
private theorem Extendible.exists_extendsSeq (hM : M ⊨ RCA0) {T : CodedSet M}
    (hT : T.IsBinaryTree) {s l : N} (hs : Extendible T s) (hsl : L2.IsSeqCode s l) :
    ∃ j s' : N, (j = L2.zero ∨ j = L2.one) ∧ L2.ExtendsSeq s l j s' ∧ Extendible T s' := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨s₀, h₀, -⟩ := L2.existsUnique_extendsSeq hB hI hCA0 hsl L2.zero
  obtain ⟨s₁, h₁, -⟩ := L2.existsUnique_extendsSeq hB hI hCA0 hsl L2.one
  by_contra hcon
  have hn₀ : ¬ Extendible T s₀ := fun h => hcon ⟨_, _, .inl rfl, h₀, h⟩
  have hn₁ : ¬ Extendible T s₁ := fun h => hcon ⟨_, _, .inr rfl, h₁, h⟩
  simp only [Extendible, not_forall, not_exists, not_and] at hn₀ hn₁
  obtain ⟨k₀, hk₀⟩ := hn₀
  obtain ⟨k₁, hk₁⟩ := hn₁
  -- An extension of `s` of length at least `k₀ + k₁ + (l + 1)` passes through `s₀` or `s₁`.
  obtain ⟨t, ht, hst, L, htL, hle⟩ := hs (L2.add (L2.add k₀ k₁) (L2.add l L2.one))
  have hlL : L2.lt l L := L2.lt_of_lt_of_le hB hI0
    (L2.lt_of_lt_of_le hB hI0 (L2.lt_add_one hB l) (L2.le_add_left hB hI0 _ _)) hle
  obtain ⟨j, hj, -⟩ := htL.existsUnique_seqAt hB hI0 hlL
  obtain ⟨L', hL'⟩ := hT.exists_isBinarySeqCode ht
  obtain rfl := hL'.isSeqCode.unique_length hB hI0 htL
  have hkL : L2.le (L2.add k₀ k₁) L' :=
    L2.le_trans hB hI0 (L2.le_add_right hB hI0 _ _) hle
  rcases ((L2.isBinarySeqCode_def t L').mp hL').2 l j hlL hj with rfl | rfl
  · exact hk₀ t ht (h₀.isSeqPrefix_of_seqAt hB hI0 hst hj) L' htL
      (L2.le_trans hB hI0 (L2.le_add_right hB hI0 _ _) hkL)
  · exact hk₁ t ht (h₁.isSeqPrefix_of_seqAt hB hI0 hst hj) L' htL
      (L2.le_trans hB hI0 (L2.le_add_left hB hI0 _ _) hkL)

/-- The extendible nodes of `T` form a coded set in any model of `ACA₀`. -/
private theorem exists_extendibleSet (hA : M ⊨ arithCA) (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (T : CodedSet M) :
    ∃ E : CodedSet M, ∀ s : N, s ∈ E ↔ Extendible T s := by
  let φ : BareFormula L2 1 1 :=
    ∀ⁿ ∃ⁿ (.bdMem (&2) 0 ⊓ L2.isSeqPrefixFormula (&0) (&2) ⊓
      ∃ⁿ (L2.isSeqCodeFormula (&2) (&3) ⊓ L2.leFormula (&1) (&3)))
  have hφ : φ.IsArithmetical := by simp [φ, BoundedFormula.IsSigma00.isSetQF]
  obtain ⟨E, hE⟩ := (M.satisfies_caInstance φ).mp (models_arithCA_iff.mp hA 0 1 φ hφ)
    Fin.elim0 ![T]
  refine ⟨E, fun s => (hE s).trans ?_⟩
  simp [φ, Extendible, L2.realize_isSeqPrefixFormula hB hI, L2.realize_isSeqCodeFormula hB hI,
    Fin.snoc, and_assoc]

/-- A node `s` lies on the leftmost path through the nodes in `E`: `s ∈ E`, and wherever `s`
turns right, turning left instead leaves `E`. -/
private def IsLeftmost (E : CodedSet M) (s : N) : Prop :=
  s ∈ E ∧ ∀ i u v : N, L2.SeqAt s i L2.one → L2.IsSeqPrefix u s → L2.IsSeqCode u i →
    L2.ExtendsSeq u i L2.zero v → v ∉ E

/-- The leftmost nodes of `E` form a coded set in any model of `ACA₀`. -/
private theorem exists_leftmostSet (hA : M ⊨ arithCA) (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (E : CodedSet M) :
    ∃ L : CodedSet M, ∀ s : N, s ∈ L ↔ IsLeftmost E s := by
  let φ : BareFormula L2 1 1 :=
    .bdMem (&0) 0 ⊓ ∀ⁿ ∀ⁿ ∀ⁿ (L2.seqAtFormula (&0) (&1) 1 ⟹ L2.isSeqPrefixFormula (&2) (&0) ⟹
      L2.isSeqCodeFormula (&2) (&1) ⟹ L2.extendsSeqFormula (&2) (&1) 0 (&3) ⟹ ∼(.bdMem (&3) 0))
  have hφ : φ.IsArithmetical := by simp [φ, BoundedFormula.IsSigma00.isSetQF]
  obtain ⟨L, hL⟩ := (M.satisfies_caInstance φ).mp (models_arithCA_iff.mp hA 0 1 φ hφ)
    Fin.elim0 ![E]
  refine ⟨L, fun s => (hL s).trans ?_⟩
  simp [φ, IsLeftmost, L2.realize_seqAtFormula hB hI, L2.realize_isSeqPrefixFormula hB hI,
    L2.realize_isSeqCodeFormula hB hI, L2.realize_extendsSeqFormula hB hI, Fin.snoc]

private theorem isLeftmost_zero (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T E : CodedSet M} (hE : ∀ s : N, s ∈ E ↔ Extendible T s) (hT : T.IsInfiniteBinaryTree) :
    IsLeftmost E L2.zero :=
  ⟨(hE _).mpr (extendible_zero hB hI hT), fun i _ _ hi => absurd hi (L2.not_seqAt_zero hB hI i _)⟩

/-- Every prefix of a leftmost node is leftmost. -/
private theorem IsLeftmost.of_isSeqPrefix (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T E : CodedSet M} (hE : ∀ s : N, s ∈ E ↔ Extendible T s) {s u : N} (hs : IsLeftmost E s)
    (hus : L2.IsSeqPrefix u s) : IsLeftmost E u := by
  refine ⟨(hE u).mpr (((hE s).mp hs.1).of_isSeqPrefix hB hI hus),
    fun i u' v hi hu' hu'i huv => hs.2 i u' v ?_ (hu'.trans hB hI hus) hu'i huv⟩
  obtain ⟨_, _, hu, -, -, hagree⟩ := (L2.isSeqPrefix_def u s).mp hus
  exact (hagree i L2.one (hu.lt_of_seqAt hB hI hi)).mp hi

/-- A successor `s'` in `E` of a leftmost node `s` is leftmost once the leftmost condition holds
at its last position. -/
private theorem IsLeftmost.of_extendsSeq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {E : CodedSet M} {s l j s' : N} (hs : IsLeftmost E s) (hext : L2.ExtendsSeq s l j s')
    (hs'E : s' ∈ E) (hlast : ∀ u v : N, L2.SeqAt s' l L2.one → L2.IsSeqPrefix u s' →
      L2.IsSeqCode u l → L2.ExtendsSeq u l L2.zero v → v ∉ E) : IsLeftmost E s' := by
  obtain ⟨hsl, hs'l, hagree, -⟩ := (L2.extendsSeq_def s l j s').mp hext
  refine ⟨hs'E, fun i u v hi hu hui huv => ?_⟩
  rcases (L2.le_def i l).mp ((L2.lt_add_one_iff hB).mp (hs'l.lt_of_seqAt hB hI hi)) with hil | rfl
  · exact hs.2 i u v ((hagree i L2.one hil).mpr hi)
      (hu.isSeqPrefix_of_le hB hI (hext.isSeqPrefix hB) hui hsl (L2.le_of_lt hil)) hui huv
  · exact hlast u v hi hu hui huv

/-- Every leftmost node has a leftmost immediate successor. -/
private theorem IsLeftmost.exists_extendsSeq (hM : M ⊨ RCA0) {T E : CodedSet M}
    (hE : ∀ s : N, s ∈ E ↔ Extendible T s) (hT : T.IsBinaryTree) {s l : N}
    (hs : IsLeftmost E s) (hsl : L2.IsSeqCode s l) :
    ∃ s' : N, L2.IsSeqCode s' (L2.add l L2.one) ∧ IsLeftmost E s' := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨s₀, h₀, -⟩ := L2.existsUnique_extendsSeq hB hI hCA0 hsl L2.zero
  have h₀' := (L2.extendsSeq_def _ _ _ _).mp h₀
  by_cases hs₀ : s₀ ∈ E
  · -- Turning left stays in `E`, so `s₀` does not turn right at its last position.
    refine ⟨s₀, h₀'.2.1, hs.of_extendsSeq hB hI0 h₀ hs₀ fun _ _ hi _ _ _ => ?_⟩
    exact absurd (h₀'.2.1.eq_of_seqAt hB hI0 hi h₀'.2.2.2) (L2.one_ne_zero hB)
  · -- Otherwise the extendible successor of `s` turns right, and turning left leaves `E`.
    obtain ⟨j, s', hj, h', hs'⟩ := ((hE s).mp hs.1).exists_extendsSeq hM hT hsl
    rcases hj with rfl | rfl
    · exact absurd ((hE s₀).mpr (h₀.unique hB hI0 h' ▸ hs')) hs₀
    refine ⟨s', ((L2.extendsSeq_def _ _ _ _).mp h').2.1,
      hs.of_extendsSeq hB hI0 h' ((hE s').mpr hs') fun u v _ hu hul huv => ?_⟩
    have hsu := (h'.isSeqPrefix hB).isSeqPrefix_of_le hB hI0 hu hsl hul (L2.le_refl l)
    obtain rfl : u = s :=
      (hu.isSeqPrefix_of_le hB hI0 (h'.isSeqPrefix hB) hul hsl (L2.le_refl l)).antisymm hB hI0 hsu
    rwa [huv.unique hB hI0 h₀]

/-- Leftmost nodes of the same length coincide. -/
private theorem IsLeftmost.eq (hM : M ⊨ RCA0) {T E L : CodedSet M}
    (hE : ∀ s : N, s ∈ E ↔ Extendible T s) (hL : ∀ s : N, s ∈ L ↔ IsLeftmost E s)
    (hT : T.IsBinaryTree) :
    ∀ l s s' : N, IsLeftmost E s → IsLeftmost E s' → L2.IsSeqCode s l → L2.IsSeqCode s' l →
      s = s' := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  let φ : BareFormula L2 1 1 :=
    ∀ⁿ ∀ⁿ (.bdMem (&1) 0 ⟹ .bdMem (&2) 0 ⟹ L2.isSeqCodeFormula (&1) (&0) ⟹
      L2.isSeqCodeFormula (&2) (&0) ⟹ (&1 =' &2))
  refine induction_of_models_pi0kInd (models_pi01Ind hM) φ
    (.allN (.allN (.of_isSigma00 (by simp)))) Fin.elim0 ![L]
    (P := fun l => ∀ s s' : N, IsLeftmost E s → IsLeftmost E s' → L2.IsSeqCode s l →
      L2.IsSeqCode s' l → s = s') (fun l => ?_) ?_ ?_
  · simp [φ, hL, L2.realize_isSeqCodeFormula hB hI0, Fin.snoc]
  · -- Both nodes of length `0` are the empty sequence.
    have hzero : ∀ t : N, L2.IsSeqCode t L2.zero → t = L2.zero := fun t ht =>
      ht.ext hB hI0 (L2.isSeqCode_zero_zero hB) fun i _ hi => absurd hi (L2.not_lt_zero hB i)
    exact fun s s' _ _ hs hs' => (hzero s hs).trans (hzero s' hs').symm
  · intro l ih s s' hs hs' hsl hs'l
    obtain ⟨⟨p, a⟩, hp, -⟩ := L2.existsUnique_extendsSeq_of_isSeqCode_add_one hB hI hCA0 hsl
    obtain ⟨⟨p', b⟩, hp', -⟩ := L2.existsUnique_extendsSeq_of_isSeqCode_add_one hB hI hCA0 hs'l
    obtain rfl : p = p' := ih p p' (hs.of_isSeqPrefix hB hI0 hE (hp.isSeqPrefix hB))
      (hs'.of_isSeqPrefix hB hI0 hE (hp'.isSeqPrefix hB)) ((L2.extendsSeq_def _ _ _ _).mp hp).1
      ((L2.extendsSeq_def _ _ _ _).mp hp').1
    -- The last entries are binary, and a right turn beside a left turn contradicts leftmostness.
    have hbin : ∀ {t c : N}, IsLeftmost E t → L2.ExtendsSeq p l c t → c = L2.zero ∨ c = L2.one :=
      fun {t c} ht hext => by
        obtain ⟨l', hl'⟩ := hT.exists_isBinarySeqCode (((hE _).mp ht.1).mem hT)
        have hext' := (L2.extendsSeq_def _ _ _ _).mp hext
        obtain rfl := hl'.isSeqCode.unique_length hB hI0 hext'.2.1
        exact ((L2.isBinarySeqCode_def _ _).mp hl').2 l c (L2.lt_add_one hB l) hext'.2.2.2
    have hturn : ∀ {t t' : N}, IsLeftmost E t → IsLeftmost E t' → L2.ExtendsSeq p l L2.one t →
        L2.ExtendsSeq p l L2.zero t' → False := fun ht ht' hext hext' =>
      ht.2 l p _ ((L2.extendsSeq_def _ _ _ _).mp hext).2.2.2 (hext.isSeqPrefix hB)
        ((L2.extendsSeq_def _ _ _ _).mp hext).1 hext' ht'.1
    rcases hbin hs hp with rfl | rfl <;> rcases hbin hs' hp' with rfl | rfl
    · exact hp.unique hB hI0 hp'
    · exact (hturn hs' hs hp' hp).elim
    · exact (hturn hs hs' hp hp').elim
    · exact hp.unique hB hI0 hp'

/-- An infinite binary tree has a leftmost node of every length. -/
private theorem exists_isLeftmost (hM : M ⊨ RCA0) {T E L : CodedSet M}
    (hE : ∀ s : N, s ∈ E ↔ Extendible T s) (hL : ∀ s : N, s ∈ L ↔ IsLeftmost E s)
    (hT : T.IsInfiniteBinaryTree) (l : N) : ∃ s : N, IsLeftmost E s ∧ L2.IsSeqCode s l := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  let φ : BareFormula L2 1 1 := ∃ⁿ (.bdMem (&1) 0 ⊓ L2.isSeqCodeFormula (&1) (&0))
  refine induction_of_models_sigma0kInd (models_RCA0_iff.mp hM).2.1 φ
    (.exN (.of_isSigma00 (by simp))) Fin.elim0 ![L]
    (P := fun l => ∃ s : N, IsLeftmost E s ∧ L2.IsSeqCode s l) (fun l => ?_)
    ⟨_, isLeftmost_zero hB hI0 hE hT, L2.isSeqCode_zero_zero hB⟩ (fun l ⟨s, hs, hsl⟩ => ?_) l
  · simp [φ, hL, L2.realize_isSeqCodeFormula hB hI0, Fin.snoc]
  · obtain ⟨s', hs'l, hs'⟩ := hs.exists_extendsSeq hM hE hT.isBinaryTree hsl
    exact ⟨s', hs', hs'l⟩

/-- The candidate path: a coded set of pairs with `f(i) = j` exactly when the leftmost node of
length `i + 1` ends in `j`. -/
private theorem exists_pathSet (hA : M ⊨ arithCA) (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (L : CodedSet M) :
    ∃ f : CodedSet M, (∀ x ∈ f, ∃ i j : N, x = L2.pair i j) ∧ ∀ i j : N, L2.pair i j ∈ f ↔
      ∃ s ∈ L, L2.IsSeqCode s (L2.add i L2.one) ∧ L2.SeqAt s i j := by
  let φ : BareFormula L2 1 1 :=
    ∃ⁿ ∃ⁿ ∃ⁿ ((&0 =' L2.pairTerm (&1) (&2)) ⊓ .bdMem (&3) 0 ⊓
      L2.isSeqCodeFormula (&3) (&1 + 1) ⊓ L2.seqAtFormula (&3) (&1) (&2))
  have hφ : φ.IsArithmetical := by simp [φ, BoundedFormula.IsSigma00.isSetQF]
  obtain ⟨f, hf⟩ := (M.satisfies_caInstance φ).mp (models_arithCA_iff.mp hA 0 1 φ hφ)
    Fin.elim0 ![L]
  have hf' : ∀ x : N, x ∈ f ↔ ∃ i j : N, x = L2.pair i j ∧
      ∃ s ∈ L, L2.IsSeqCode s (L2.add i L2.one) ∧ L2.SeqAt s i j := fun x => by
    rw [hf x]
    simp [φ, L2.realize_isSeqCodeFormula hB hI, L2.realize_seqAtFormula hB hI, Fin.snoc,
      and_assoc]
  refine ⟨f, fun x hx => ?_, fun i j => (hf' _).trans ⟨fun ⟨i', j', heq, h⟩ => ?_,
    fun h => ⟨i, j, rfl, h⟩⟩⟩
  · obtain ⟨i, j, rfl, -⟩ := (hf' x).mp hx
    exact ⟨i, j, rfl⟩
  · obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp heq
    exact h

/-- Below the length of a leftmost node `s`, the candidate path agrees with `s`. -/
private theorem IsLeftmost.pair_mem_iff (hM : M ⊨ RCA0) {T E L f : CodedSet M}
    (hE : ∀ s : N, s ∈ E ↔ Extendible T s) (hL : ∀ s : N, s ∈ L ↔ IsLeftmost E s)
    (hT : T.IsBinaryTree) (hf : ∀ i j : N, L2.pair i j ∈ f ↔
      ∃ s ∈ L, L2.IsSeqCode s (L2.add i L2.one) ∧ L2.SeqAt s i j)
    {s k : N} (hs : IsLeftmost E s) (hsk : L2.IsSeqCode s k) {i : N} (hik : L2.lt i k) (j : N) :
    L2.pair i j ∈ f ↔ L2.SeqAt s i j := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  -- Compare with the prefix of `s` of length `i + 1`, the unique leftmost node of that length.
  obtain ⟨p, ⟨hp, hps⟩, -⟩ := L2.existsUnique_prefix_of_isSeqCode hB (models_RCA0_iff.mp hM).2.1
    (models_sigma0kCA_zero_of_models_RCA0 hM) hsk ((L2.add_one_le_iff hB hI0).mpr hik)
  have hpL := hs.of_isSeqPrefix hB hI0 hE hps
  rw [hf, ← ((L2.isSeqPrefix_iff_of_isSeqCode hB hI0 hp hsk).mp hps).2 i j (L2.lt_add_one hB i)]
  refine ⟨fun ⟨s', hs', hs'i, hat⟩ => ?_, fun hat => ⟨p, (hL p).mpr hpL, hp, hat⟩⟩
  rwa [IsLeftmost.eq hM hE hL hT _ p s' hpL ((hL s').mp hs') hp hs'i]

end ACA0

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Every model of `ACA₀` satisfies weak König's lemma: the leftmost path through the extendible
nodes of an infinite binary tree exists by arithmetical comprehension [S, I.10.2;
DM, 5.6.14(1)]. -/
theorem modelsWKL_of_models_ACA0 (hM : M ⊨ ACA0) : M.ModelsWKL := by
  intro T hT
  obtain ⟨hB, -, hA⟩ := models_ACA0_iff.mp hM
  have hR := models_RCA0_of_models_ACA0 hM
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hR
  have hTb := hT.isBinaryTree
  obtain ⟨E, hE⟩ := exists_extendibleSet hA hB hI0 T
  obtain ⟨L, hL⟩ := exists_leftmostSet hA hB hI0 E
  obtain ⟨f, hfdom, hf⟩ := exists_pathSet hA hB hI0 L
  -- `f` is total and single-valued: `f(i)` is the last entry of the leftmost node of length
  -- `i + 1`, and the leftmost node of length `k` is in `T` and agrees with `f` below `k`.
  have hseq : f.IsNatSeq := by
    refine (CodedSet.isNatSeq_def f).mpr ⟨hfdom, fun i => ?_⟩
    obtain ⟨s, hs, hsi⟩ := exists_isLeftmost hR hE hL hT (L2.add i L2.one)
    obtain ⟨j, hj, -⟩ := hsi.existsUnique_seqAt hB hI0 (L2.lt_add_one hB i)
    have h := hs.pair_mem_iff hR hE hL hTb hf hsi (L2.lt_add_one hB i)
    exact ⟨j, (h j).mpr hj, fun j' hj' => hsi.eq_of_seqAt hB hI0 ((h j').mp hj') hj⟩
  refine ⟨f, CodedSet.IsNatPath.isPath hB hI0 hTb ((CodedSet.isNatPath_def f T).mpr
    ⟨hseq, fun k => ?_⟩)⟩
  obtain ⟨s, hs, hsk⟩ := exists_isLeftmost hR hE hL hT k
  exact ⟨s, ((hE s).mp hs.1).mem hTb, hsk, fun i j hik => hs.pair_mem_iff hR hE hL hTb hf hsk hik j⟩

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Every model of `ACA₀` is a model of `WKL₀` [S, I.10.2; DM, 5.6.14(1)]. -/
theorem models_WKL0_of_models_ACA0 (hM : M ⊨ ACA0) : M ⊨ WKL0 :=
  models_WKL0_iff.mpr ⟨models_RCA0_of_models_ACA0 hM, M.modelsWKL_of_models_ACA0 hM⟩

/-- `ACA₀` semantically entails `WKL₀`. -/
theorem ACA0_entailsTheory_WKL0 : ACA0.EntailsTheory WKL0 :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM => models_WKL0_of_models_ACA0 hM

end TauCeti.SecondOrderArithmetic
