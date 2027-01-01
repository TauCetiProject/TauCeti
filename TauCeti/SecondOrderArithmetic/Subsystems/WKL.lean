/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Tree
import TauCeti.SecondOrderArithmetic.Coding.Function.PrimRec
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

The proof that `ACA₀` proves `WKL` follows [S, I.10.2, III.7.2] and works for every infinite
finitely branching tree `T`: arithmetical comprehension yields the set of nodes of `T` with
extensions of every length, and then the set of nodes lying on the leftmost path through it; the
path is read off from these leftmost nodes, which are unique at each length. An extendible node
has an extendible successor by `Σ⁰₁` bounding over its finitely many successors, and the leftmost
one is found by `Σ⁰₁` minimization.

For binary trees, `CodedSet.IsInfiniteBinaryTree.exists_leftmost_isPath` also compares the
chosen path to every competing path. It follows the coded choice of children by primitive
recursion, internalizing `leftmostPrefix` and `leftmostPath` from
`TauCeti.SecondOrderArithmetic.OmegaModels.Tree`.

## Main definitions

* `TauCeti.SecondOrder.Model.ModelsWKL`: weak König's lemma in an extensional `L₂`-model.
* `TauCeti.SecondOrderArithmetic.WKL`: weak König's lemma as an `L₂`-sentence.
* `TauCeti.SecondOrderArithmetic.WKL0`: the formal system `WKL₀ := RCA₀ ∪ {WKL}`.

## Main results

* `TauCeti.SecondOrder.Model.satisfies_WKL`: `M ⊨ WKL ↔ M.ModelsWKL`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff`: `M ⊨ WKL₀ ↔ M ⊨ RCA₀ ∧ M.ModelsWKL`.
* `TauCeti.SecondOrderArithmetic.exists_isNatPath_of_models_ACA0`: in every model of `ACA₀`,
  every infinite finitely branching coded tree has a coded path [S, III.7.2].
* `TauCeti.SecondOrder.Model.modelsWKL_of_models_ACA0` and
  `TauCeti.SecondOrderArithmetic.models_WKL0_of_models_ACA0`: every model of `ACA₀` satisfies
  weak König's lemma, hence `WKL₀` [S, I.10.2; DM, 5.6.14(1)].
* `TauCeti.SecondOrderArithmetic.ACA0_entailsTheory_WKL0` and `WKL0_entailsTheory_RCA0`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.10.1–I.10.2, III.7.2.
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

/-- The pairs `(s, k)` such that `s` has an extension in `T` of length at least `k` form a coded
set in any model of `ACA₀`. -/
private theorem exists_extensionSet (hA : M ⊨ arithCA) (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (T : CodedSet M) :
    ∃ F : CodedSet M, ∀ s k : N, L2.pair s k ∈ F ↔
      ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.IsSeqCode t l ∧ L2.le k l := by
  let φ : BareFormula L2 1 1 :=
    ∃ⁿ ∃ⁿ ((&0 =' L2.pairTerm (&1) (&2)) ⊓ ∃ⁿ (.bdMem (&3) 0 ⊓ L2.isSeqPrefixFormula (&1) (&3) ⊓
      ∃ⁿ (L2.isSeqCodeFormula (&3) (&4) ⊓ L2.leFormula (&2) (&4))))
  have hφ : φ.IsArithmetical := by simp [φ, BoundedFormula.IsSigma00.isSetQF]
  obtain ⟨F, hF⟩ := (M.satisfies_caInstance φ).mp (models_arithCA_iff.mp hA 0 1 φ hφ)
    Fin.elim0 ![T]
  refine ⟨F, fun s k => (hF _).trans ?_⟩
  simp [φ, L2.realize_isSeqPrefixFormula hB hI, L2.realize_isSeqCodeFormula hB hI, Fin.snoc,
    L2.pair_inj hB hI, and_assoc]

/-- An extendible node of a finitely branching tree has an extendible immediate successor: by
`Σ⁰₁` bounding, the lengths beyond which its finitely many successors have no extensions have a
common bound. -/
private theorem exists_extendsSeq_of_isExtendable (hM : M ⊨ RCA0) {T F : CodedSet M}
    (hT : T.IsFinitelyBranchingTree) (hF : ∀ s k : N, L2.pair s k ∈ F ↔
      ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.IsSeqCode t l ∧ L2.le k l)
    {s l : N} (hs : T.IsExtendable s) (hsl : L2.IsSeqCode s l) :
    ∃ j s' : N, L2.ExtendsSeq s l j s' ∧ T.IsExtendable s' := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  obtain ⟨hTn, hfb⟩ := (CodedSet.isFinitelyBranchingTree_def T).mp hT
  obtain ⟨b, hb⟩ := hfb s (hs.mem hTn) l hsl
  by_contra hcon
  -- Each successor `s ⌢ ⟨j⟩` with `j < b` has no extension in `T` of some length `k`.
  let ψ : BareFormula L2 4 1 :=
    ∃ⁿ (L2.extendsSeqFormula (&0) (&1) (&2) (&4) ⊓ ∼(.bdMem (L2.pairTerm (&4) (&3)) 0))
  have hψ : ∀ j k : N, ψ.Realize M (Fin.snoc (Fin.snoc ![s, l] j) k) ![F] ↔
      ∃ v : N, L2.ExtendsSeq s l j v ∧ L2.pair v k ∉ F := fun j k => by
    simp [ψ, L2.realize_extendsSeqFormula hB hI0]
  obtain ⟨w, hw⟩ := bounding_of_models_sigma0kBound (models_sigma01Bound hM)
    (ψ := ψ) (.exN (.of_isSigma00 (by simp))) (v := Empty.elim) (V := Empty.elim) (xs := ![s, l])
    (Xs := ![F]) b fun j _ => by
      obtain ⟨v, hv, -⟩ := L2.existsUnique_extendsSeq hB hI hsl j
      have hnv : ¬ T.IsExtendable v := fun h => hcon ⟨j, v, hv, h⟩
      simp only [CodedSet.isExtendable_iff, not_forall] at hnv
      obtain ⟨k, hk⟩ := hnv
      exact ⟨k, (hψ j k).mpr ⟨v, hv, fun h => hk ((hF v k).mp h)⟩⟩
  -- An extension `t` of `s` of length at least `w + (l + 1)` passes through some successor.
  obtain ⟨t, ht, hst, L, htL, hle⟩ :=
    (CodedSet.isExtendable_iff T s).mp hs (L2.add w (L2.add l L2.one))
  have hlL : L2.lt l L := L2.lt_of_lt_of_le hB hI0
    (L2.lt_of_lt_of_le hB hI0 (L2.lt_add_one hB l) (L2.le_add_left hB hI0 _ _)) hle
  obtain ⟨j, hj, -⟩ := htL.existsUnique_seqAt hB hI0 hlL
  obtain ⟨v, hv, -⟩ := L2.existsUnique_extendsSeq hB hI hsl j
  have hvt := hv.isSeqPrefix_of_seqAt hB hI0 hst hj
  obtain ⟨k, hkw, hk⟩ := hw j (hb j v (hTn.mem_of_isSeqPrefix ht hvt) hv)
  obtain ⟨v', hv', hk'⟩ := (hψ j k).mp hk
  obtain rfl := hv.unique hB hI0 hv'
  exact hk' ((hF v k).mpr ⟨t, ht, hvt, L, htL, L2.le_trans hB hI0 (L2.le_of_lt hkw)
    (L2.le_trans hB hI0 (L2.le_add_right hB hI0 _ _) hle)⟩)

/-- The extendible nodes of `T` form a coded set in any model of `ACA₀`. -/
private theorem exists_extendibleSet (hA : M ⊨ arithCA) (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (T : CodedSet M) :
    ∃ E : CodedSet M, ∀ s : N, s ∈ E ↔ T.IsExtendable s := by
  let φ : BareFormula L2 1 1 :=
    ∀ⁿ ∃ⁿ (.bdMem (&2) 0 ⊓ L2.isSeqPrefixFormula (&0) (&2) ⊓
      ∃ⁿ (L2.isSeqCodeFormula (&2) (&3) ⊓ L2.leFormula (&1) (&3)))
  have hφ : φ.IsArithmetical := by simp [φ, BoundedFormula.IsSigma00.isSetQF]
  obtain ⟨E, hE⟩ := (M.satisfies_caInstance φ).mp (models_arithCA_iff.mp hA 0 1 φ hφ)
    Fin.elim0 ![T]
  refine ⟨E, fun s => (hE s).trans ?_⟩
  simp [φ, CodedSet.isExtendable_iff, L2.realize_isSeqPrefixFormula hB hI,
    L2.realize_isSeqCodeFormula hB hI,
    Fin.snoc, and_assoc]

/-- A node `s` lies on the leftmost path through the nodes in `E`: `s ∈ E`, and wherever `s` has
an entry `j`, replacing it by a smaller entry after the same prefix leaves `E`. -/
private def IsLeftmost (E : CodedSet M) (s : N) : Prop :=
  s ∈ E ∧ ∀ i j j' u v : N, L2.SeqAt s i j → L2.lt j' j → L2.IsSeqPrefix u s →
    L2.IsSeqCode u i → L2.ExtendsSeq u i j' v → v ∉ E

/-- The leftmost nodes of `E` form a coded set in any model of `ACA₀`. -/
private theorem exists_leftmostSet (hA : M ⊨ arithCA) (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (E : CodedSet M) :
    ∃ L : CodedSet M, ∀ s : N, s ∈ L ↔ IsLeftmost E s := by
  let φ : BareFormula L2 1 1 :=
    .bdMem (&0) 0 ⊓ ∀ⁿ ∀ⁿ ∀ⁿ ∀ⁿ ∀ⁿ (L2.seqAtFormula (&0) (&1) (&2) ⟹ L2.ltFormula (&3) (&2) ⟹
      L2.isSeqPrefixFormula (&4) (&0) ⟹ L2.isSeqCodeFormula (&4) (&1) ⟹
      L2.extendsSeqFormula (&4) (&1) (&3) (&5) ⟹ ∼(.bdMem (&5) 0))
  have hφ : φ.IsArithmetical := by simp [φ, BoundedFormula.IsSigma00.isSetQF]
  obtain ⟨L, hL⟩ := (M.satisfies_caInstance φ).mp (models_arithCA_iff.mp hA 0 1 φ hφ)
    Fin.elim0 ![E]
  refine ⟨L, fun s => (hL s).trans ?_⟩
  simp [φ, IsLeftmost, L2.realize_seqAtFormula hB hI, L2.realize_ltFormula,
    L2.realize_isSeqPrefixFormula hB hI, L2.realize_isSeqCodeFormula hB hI,
    L2.realize_extendsSeqFormula hB hI, Fin.snoc]

private theorem isLeftmost_zero (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T E : CodedSet M} (hE : ∀ s : N, s ∈ E ↔ T.IsExtendable s) (hT : T.IsInfiniteNatTree) :
    IsLeftmost E L2.zero :=
  ⟨(hE _).mpr (hT.isExtendable_zero hB hI),
    fun i j _ _ _ hi => absurd hi (L2.not_seqAt_zero hB hI i j)⟩

/-- Every prefix of a leftmost node is leftmost. -/
private theorem IsLeftmost.of_isSeqPrefix (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {T E : CodedSet M} (hE : ∀ s : N, s ∈ E ↔ T.IsExtendable s) {s u : N} (hs : IsLeftmost E s)
    (hus : L2.IsSeqPrefix u s) : IsLeftmost E u := by
  refine ⟨(hE u).mpr (((hE s).mp hs.1).of_isSeqPrefix hB hI hus),
    fun i j j' u' v hi hj' hu' hu'i huv => hs.2 i j j' u' v ?_ hj' (hu'.trans hB hI hus) hu'i huv⟩
  obtain ⟨_, _, hu, -, -, hagree⟩ := (L2.isSeqPrefix_def u s).mp hus
  exact (hagree i j (hu.lt_of_seqAt hB hI hi)).mp hi

/-- A successor `s'` in `E` of a leftmost node `s` is leftmost once no smaller successor of `s` is
in `E`. -/
private theorem IsLeftmost.of_extendsSeq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {E : CodedSet M} {s l j s' : N} (hs : IsLeftmost E s) (hext : L2.ExtendsSeq s l j s')
    (hs'E : s' ∈ E) (hleft : ∀ j' v : N, L2.lt j' j → L2.ExtendsSeq s l j' v → v ∉ E) :
    IsLeftmost E s' := by
  obtain ⟨hsl, hs'l, hagree, hlast⟩ := (L2.extendsSeq_def s l j s').mp hext
  refine ⟨hs'E, fun i j₁ j' u v hi hj' hu hui huv => ?_⟩
  rcases (L2.le_def i l).mp ((L2.lt_add_one_iff hB).mp (hs'l.lt_of_seqAt hB hI hi)) with hil | rfl
  · exact hs.2 i j₁ j' u v ((hagree i j₁ hil).mpr hi) hj'
      (hu.isSeqPrefix_of_le hB hI (hext.isSeqPrefix hB) hui hsl (L2.le_of_lt hil)) hui huv
  · -- At the last position the prefix `u` is `s` and the entry is `j`.
    obtain rfl := hs'l.eq_of_seqAt hB hI hi hlast
    obtain rfl := (hu.isSeqPrefix_of_le hB hI (hext.isSeqPrefix hB) hui hsl (L2.le_refl _)).antisymm
      hB hI ((hext.isSeqPrefix hB).isSeqPrefix_of_le hB hI hu hsl hui (L2.le_refl _))
    exact hleft j' v hj' huv

/-- Every leftmost node of a finitely branching tree has a leftmost immediate successor: the least
successor in `E`. -/
private theorem IsLeftmost.exists_extendsSeq (hM : M ⊨ RCA0) {T E F : CodedSet M}
    (hE : ∀ s : N, s ∈ E ↔ T.IsExtendable s) (hT : T.IsFinitelyBranchingTree)
    (hF : ∀ s k : N, L2.pair s k ∈ F ↔
      ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.IsSeqCode t l ∧ L2.le k l)
    {s l : N} (hs : IsLeftmost E s) (hsl : L2.IsSeqCode s l) :
    ∃ s' : N, L2.IsSeqCode s' (L2.add l L2.one) ∧ IsLeftmost E s' := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  let φ : BareFormula L2 3 1 := ∃ⁿ (L2.extendsSeqFormula (&0) (&1) (&2) (&3) ⊓ .bdMem (&3) 0)
  have hφ : ∀ j : N, φ.Realize M (Fin.snoc ![s, l] j) ![E] ↔
      ∃ v : N, L2.ExtendsSeq s l j v ∧ v ∈ E := fun j => by
    simp [φ, L2.realize_extendsSeqFormula hB hI0]
  obtain ⟨j, s', h', hs'⟩ := exists_extendsSeq_of_isExtendable hM hT hF ((hE s).mp hs.1) hsl
  obtain ⟨j₀, hj₀, hmin⟩ := exists_least_sigma01 hM φ (.exN (.of_isSigma00 (by simp))) ![s, l]
    ![E] ⟨j, (hφ j).mpr ⟨s', h', (hE s').mpr hs'⟩⟩
  obtain ⟨s₀, h₀, hs₀⟩ := (hφ j₀).mp hj₀
  exact ⟨s₀, ((L2.extendsSeq_def _ _ _ _).mp h₀).2.1, hs.of_extendsSeq hB hI0 h₀ hs₀
    fun j' v hj' hv hvE => hmin j' hj' ((hφ j').mpr ⟨v, hv, hvE⟩)⟩

/-- Leftmost nodes of the same length coincide. -/
private theorem IsLeftmost.eq (hM : M ⊨ RCA0) {T E L : CodedSet M}
    (hE : ∀ s : N, s ∈ E ↔ T.IsExtendable s) (hL : ∀ s : N, s ∈ L ↔ IsLeftmost E s) :
    ∀ l s s' : N, IsLeftmost E s → IsLeftmost E s' → L2.IsSeqCode s l → L2.IsSeqCode s' l →
      s = s' := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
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
    obtain ⟨⟨p, a⟩, hp, -⟩ := L2.existsUnique_extendsSeq_of_isSeqCode_add_one hB hI hsl
    obtain ⟨⟨p', b⟩, hp', -⟩ := L2.existsUnique_extendsSeq_of_isSeqCode_add_one hB hI hs'l
    obtain rfl : p = p' := ih p p' (hs.of_isSeqPrefix hB hI0 hE (hp.isSeqPrefix hB))
      (hs'.of_isSeqPrefix hB hI0 hE (hp'.isSeqPrefix hB)) ((L2.extendsSeq_def _ _ _ _).mp hp).1
      ((L2.extendsSeq_def _ _ _ _).mp hp').1
    -- A leftmost successor of `p` cannot have a smaller sibling in `E`.
    have hturn : ∀ {t t' c c' : N}, IsLeftmost E t → IsLeftmost E t' → L2.ExtendsSeq p l c t →
        L2.ExtendsSeq p l c' t' → ¬ L2.lt c' c := fun ht ht' hext hext' hlt =>
      ht.2 l _ _ p _ ((L2.extendsSeq_def _ _ _ _).mp hext).2.2.2 hlt (hext.isSeqPrefix hB)
        ((L2.extendsSeq_def _ _ _ _).mp hext).1 hext' ht'.1
    rcases L2.lt_trichotomy hB hI0 a b with hab | rfl | hab
    · exact (hturn hs' hs hp' hp hab).elim
    · exact hp.unique hB hI0 hp'
    · exact (hturn hs hs' hp hp' hab).elim

/-- An infinite finitely branching tree has a leftmost node of every length. -/
private theorem exists_isLeftmost (hM : M ⊨ RCA0) {T E F L : CodedSet M}
    (hE : ∀ s : N, s ∈ E ↔ T.IsExtendable s)
    (hF : ∀ s k : N, L2.pair s k ∈ F ↔
      ∃ t ∈ T, L2.IsSeqPrefix s t ∧ ∃ l : N, L2.IsSeqCode t l ∧ L2.le k l)
    (hL : ∀ s : N, s ∈ L ↔ IsLeftmost E s) (hT : T.IsInfiniteNatTree)
    (hfb : T.IsFinitelyBranchingTree) (l : N) : ∃ s : N, IsLeftmost E s ∧ L2.IsSeqCode s l := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  let φ : BareFormula L2 1 1 := ∃ⁿ (.bdMem (&1) 0 ⊓ L2.isSeqCodeFormula (&1) (&0))
  refine induction_of_models_sigma0kInd (models_RCA0_iff.mp hM).2.1 φ
    (.exN (.of_isSigma00 (by simp))) Fin.elim0 ![L]
    (P := fun l => ∃ s : N, IsLeftmost E s ∧ L2.IsSeqCode s l) (fun l => ?_)
    ⟨_, isLeftmost_zero hB hI0 hE hT, L2.isSeqCode_zero_zero hB⟩ (fun l ⟨s, hs, hsl⟩ => ?_) l
  · simp [φ, hL, L2.realize_isSeqCodeFormula hB hI0, Fin.snoc]
  · obtain ⟨s', hs'l, hs'⟩ := hs.exists_extendsSeq hM hE hfb hF hsl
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
    (hE : ∀ s : N, s ∈ E ↔ T.IsExtendable s) (hL : ∀ s : N, s ∈ L ↔ IsLeftmost E s)
    (hf : ∀ i j : N, L2.pair i j ∈ f ↔
      ∃ s ∈ L, L2.IsSeqCode s (L2.add i L2.one) ∧ L2.SeqAt s i j)
    {s k : N} (hs : IsLeftmost E s) (hsk : L2.IsSeqCode s k) {i : N} (hik : L2.lt i k) (j : N) :
    L2.pair i j ∈ f ↔ L2.SeqAt s i j := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  -- Compare with the prefix of `s` of length `i + 1`, the unique leftmost node of that length.
  obtain ⟨p, ⟨hp, hps⟩, -⟩ := L2.existsUnique_prefix_of_isSeqCode hB (models_RCA0_iff.mp hM).2.1
    hsk ((L2.add_one_le_iff hB hI0).mpr hik)
  have hpL := hs.of_isSeqPrefix hB hI0 hE hps
  rw [hf, ← ((L2.isSeqPrefix_iff_of_isSeqCode hB hI0 hp hsk).mp hps).2 i j (L2.lt_add_one hB i)]
  refine ⟨fun ⟨s', hs', hs'i, hat⟩ => ?_, fun hat => ⟨p, (hL p).mpr hpL, hp, hat⟩⟩
  rwa [IsLeftmost.eq hM hE hL _ p s' hpL ((hL s').mp hs') hp hs'i]

end ACA0

/-- König's lemma in `ACA₀`: in every model of `ACA₀`, every coded infinite finitely branching
tree has a coded path [S, III.7.2]. -/
theorem exists_isNatPath_of_models_ACA0 (hM : M ⊨ ACA0) {T : CodedSet M}
    (hT : T.IsInfiniteNatTree) (hfb : T.IsFinitelyBranchingTree) :
    ∃ f : CodedSet M, f.IsNatPath T := by
  obtain ⟨hB, -, hA⟩ := models_ACA0_iff.mp hM
  have hR := models_RCA0_of_models_ACA0 hM
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hR
  obtain ⟨E, hE⟩ := exists_extendibleSet hA hB hI0 T
  obtain ⟨F, hF⟩ := exists_extensionSet hA hB hI0 T
  obtain ⟨L, hL⟩ := exists_leftmostSet hA hB hI0 E
  obtain ⟨f, hfdom, hf⟩ := exists_pathSet hA hB hI0 L
  -- `f` is total and single-valued: `f(i)` is the last entry of the leftmost node of length
  -- `i + 1`, and the leftmost node of length `k` is in `T` and agrees with `f` below `k`.
  have hseq : f.IsNatSeq := by
    refine (CodedSet.isNatSeq_def f).mpr ⟨hfdom, fun i => ?_⟩
    obtain ⟨s, hs, hsi⟩ := exists_isLeftmost hR hE hF hL hT hfb (L2.add i L2.one)
    obtain ⟨j, hj, -⟩ := hsi.existsUnique_seqAt hB hI0 (L2.lt_add_one hB i)
    have h := hs.pair_mem_iff hR hE hL hf hsi (L2.lt_add_one hB i)
    exact ⟨j, (h j).mpr hj, fun j' hj' => hsi.eq_of_seqAt hB hI0 ((h j').mp hj') hj⟩
  refine ⟨f, (CodedSet.isNatPath_def f T).mpr ⟨hseq, fun k => ?_⟩⟩
  obtain ⟨s, hs, hsk⟩ := exists_isLeftmost hR hE hF hL hT hfb k
  exact ⟨s, ((hE s).mp hs.1).mem hT.isNatTree, hsk,
    fun i j hik => hs.pair_mem_iff hR hE hL hf hsk hik j⟩

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Every model of `ACA₀` satisfies weak König's lemma, the binary case of
`TauCeti.SecondOrderArithmetic.exists_isNatPath_of_models_ACA0` [S, I.10.2; DM, 5.6.14(1)]. -/
theorem modelsWKL_of_models_ACA0 (hM : M ⊨ ACA0) : M.ModelsWKL := fun T hT => by
  have hB := (models_ACA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 (models_RCA0_of_models_ACA0 hM)
  obtain ⟨f, hf⟩ := exists_isNatPath_of_models_ACA0 hM hT.isInfiniteNatTree
    (hT.isBinaryTree.isFinitelyBranchingTree hB hI0)
  exact ⟨f, hf.isPath hB hI0 hT.isBinaryTree⟩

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

namespace TauCeti.SecondOrder.CodedSet

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

open Classical in
/-- The direction chosen at a node, with `L` recording where to go left. -/
private noncomputable def branchBit (L : CodedSet M) (s : N) : N :=
  if s ∈ L then L2.zero else L2.one

/-- Code the extendable nodes and a choice of successors that stays among them,
preferring the left child whenever possible. -/
private theorem exists_leftmost_choice (hM : M ⊨ ACA0) {T : CodedSet M} (hT : T.IsBinaryTree) :
    ∃ E L : CodedSet M, (∀ s, s ∈ E ↔ T.IsExtendable s) ∧
      (∀ s, s ∈ L ↔ ∃ n, ∃ t ∈ E, L2.ExtendsSeq s n L2.zero t) ∧
      ∀ s ∈ E, ∀ n t, L2.ExtendsSeq s n (branchBit L s) t → t ∈ E := by
  obtain ⟨hB, _, hCA⟩ := models_ACA0_iff.mp hM
  have hR := models_RCA0_of_models_ACA0 hM
  have hI := models_sigma0kInd_zero_of_models_RCA0 hR
  obtain ⟨E, hE⟩ := exists_extendibleSet hCA hB hI T
  let ψ : BareFormula L2 1 1 :=
    ∃ⁿ ∃ⁿ (.bdMem (&2) 0 ⊓ L2.extendsSeqFormula (&0) (&1) 0 (&2))
  have hψ : ψ.IsArithmetical := .exN (.exN (BoundedFormula.IsSigma00.isSetQF (by simp)))
  obtain ⟨L, hL'⟩ := (M.satisfies_caInstance ψ).mp
    (models_arithCA_iff.mp hCA 0 1 ψ hψ) Fin.elim0 ![E]
  have hL (s) : s ∈ L ↔ ∃ n, ∃ t ∈ E, L2.ExtendsSeq s n L2.zero t := by
    rw [hL']
    simp [ψ, Fin.snoc, L2.realize_extendsSeqFormula hB hI]
  refine ⟨E, L, hE, hL, fun s hs n t ht => ?_⟩
  have hn := ((L2.extendsSeq_def _ _ _ _).mp ht).1
  by_cases h : s ∈ L
  · rw [branchBit, ite_eq_left h] at ht
    obtain ⟨m, u, hu, he⟩ := (hL s).mp h
    obtain rfl := hn.unique_length hB hI ((L2.extendsSeq_def _ _ _ _).mp he).1
    rwa [ht.unique hB hI he]
  · rw [branchBit, ite_eq_right h] at ht
    obtain ⟨u, hu, -⟩ := L2.existsUnique_extendsSeq hB (models_RCA0_iff.mp hR).2.1 hn L2.zero
    exact (hE t).mpr ((hT.isExtendable_or hB hI ((hE s).mp hs) hu ht).resolve_left
      fun he => h ((hL s).mpr ⟨n, u, (hE u).mpr he, hu⟩))

/-- Follow a coded choice of directions by primitive recursion. The step function returns
zero on inputs that do not encode a sequence of the given length. -/
private theorem exists_branchPrefixes (hR : M ⊨ RCA0) (L : CodedSet M) :
    ∃ p : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hR)) p ∧
      p L2.zero = L2.zero ∧ ∀ n, L2.IsSeqCode (p n) n →
        L2.ExtendsSeq (p n) n (branchBit L (p n)) (p (L2.add n L2.one)) := by
  have hB := (models_RCA0_iff.mp hR).1
  have hI := (models_RCA0_iff.mp hR).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hR
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hR
  have step : ∀ s n : N, ∃ g : N,
      (L2.IsSeqCode s n → L2.ExtendsSeq s n (branchBit L s) g) ∧
      (¬ L2.IsSeqCode s n → g = L2.zero) := by
    intro s n
    by_cases hs : L2.IsSeqCode s n
    · obtain ⟨t, ht, -⟩ := L2.existsUnique_extendsSeq hB hI hs (branchBit L s)
      exact ⟨t, fun _ => ht, fun h => absurd hs h⟩
    · exact ⟨L2.zero, fun h => absurd h hs, fun _ => rfl⟩
  choose g hg using step
  let φ : BareFormula L2 3 1 :=
    (L2.isSeqCodeFormula (&0) (&1) ⟹
      ((.bdMem (&0) 0 ⟹ L2.extendsSeqFormula (&0) (&1) 0 (&2)) ⊓
        (∼(.bdMem (&0) 0) ⟹ L2.extendsSeqFormula (&0) (&1) 1 (&2)))) ⊓
    (∼(L2.isSeqCodeFormula (&0) (&1)) ⟹ (&2 =' 0))
  have hstep : M.IsCodedFun2 (codedUniv hCA) (codedUniv hCA) g := by
    refine Model.isCodedFun2_of_sigma00_graph hB hI0 hCA φ (by simp [φ]) Fin.elim0 ![L] ?_
    intro s _ n _ t
    by_cases hs : L2.IsSeqCode s n
    · have hiff : L2.ExtendsSeq s n (branchBit L s) t ↔ t = g s n :=
        ⟨fun h => h.unique hB hI0 ((hg s n).1 hs), fun h => h ▸ (hg s n).1 hs⟩
      rw [← hiff]
      by_cases h : s ∈ L <;>
        simp [φ, Fin.snoc, L2.realize_isSeqCodeFormula hB hI0,
          L2.realize_extendsSeqFormula hB hI0, hs, branchBit, h]
    · rw [(hg s n).2 hs]
      simp [φ, Fin.snoc, L2.realize_isSeqCodeFormula hB hI0, hs]
  obtain ⟨p, hp, h0, hrec⟩ :=
    exists_primrec_unary hR _ (mem_codedUniv hCA) L2.zero g hstep
  exact ⟨p, hp, h0, fun n hn => (hrec n).symm ▸ (hg (p n) n).1 hn⟩

/-- For a fixed coordinate and value, agreement is a `Σ⁰₁` invariant. The sole unbounded
witness is the current node, read from the graph of the recursion. -/
private theorem branchPrefix_spec (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {E P f : CodedSet M} {p : N → N}
    (hP : ∀ n s, L2.pair n s ∈ P ↔ s = p n)
    (h0 : p L2.zero ∈ E) (hz : L2.IsSeqCode (p L2.zero) L2.zero)
    (hs : ∀ n, p n ∈ E → L2.IsSeqCode (p n) n →
      p (L2.add n L2.one) ∈ E ∧
        ∃ k, (∀ j, L2.pair n j ∈ f ↔ j = k) ∧ L2.ExtendsSeq (p n) n k (p (L2.add n L2.one)))
    (i j : N) :
    ∀ n, p n ∈ E ∧ L2.IsSeqCode (p n) n ∧
      (L2.lt i n → (L2.pair i j ∈ f ↔ L2.SeqAt (p n) i j)) := by
  have hI0 := hI.mono (sigma0kInd_mono (k := 0) zero_le_one)
  let φ : BareFormula L2 3 3 :=
    ∃ⁿ (.bdMem (L2.pairTerm (&2) (&3)) 0 ⊓ (.bdMem (&3) 1 ⊓
      (L2.isSeqCodeFormula (&3) (&2) ⊓ (L2.ltFormula (&0) (&2) ⟹
        (.bdMem (L2.pairTerm (&0) (&1)) 2 ⇔ L2.seqAtFormula (&3) (&0) (&1))))))
  refine induction_of_models_sigma0kInd hI φ (.exN (.of_isSigma00 (by simp)))
    ![i, j] ![P, E, f] ?_ ⟨h0, hz, fun hi => absurd hi (L2.not_lt_zero hB i)⟩ ?_
  · intro n
    simp [φ, hP, L2.realize_isSeqCodeFormula hB hI0, L2.realize_seqAtFormula hB hI0]
  · rintro n ⟨hn, hlen, ih⟩
    obtain ⟨ht, k, hk, he⟩ := hs n hn hlen
    obtain ⟨_, hlen', ha, hat⟩ := (L2.extendsSeq_def _ _ _ _).mp he
    refine ⟨ht, hlen', fun hi => ?_⟩
    rcases (L2.le_def _ _).mp ((L2.lt_add_one_iff hB).mp hi) with hlt | rfl
    · exact (ih hlt).trans (ha i j hlt)
    · rw [hk]
      exact ⟨fun h => h.symm ▸ hat, fun h => hlen'.eq_of_seqAt hB hI0 h hat⟩

/-- A coded choice of children that preserves `E` gives a coded branch through `E`.
At each prefix the branch goes left exactly when that prefix belongs to `L`. -/
private theorem exists_branch_of_closed (hR : M ⊨ RCA0) {E L : CodedSet M}
    (h0 : L2.zero ∈ E)
    (hclosed : ∀ s ∈ E, ∀ n t, L2.ExtendsSeq s n (branchBit L s) t → t ∈ E) :
    ∃ f : CodedSet M, (∀ x ∈ f, ∃ i j, x = L2.pair i j) ∧
      ∀ n, ∃ s ∈ E, L2.IsSeqCode s n ∧
        (∀ i j, L2.lt i n → (L2.pair i j ∈ f ↔ L2.SeqAt s i j)) ∧
        (L2.pair n L2.zero ∈ f ↔ s ∈ L) := by
  have hB := (models_RCA0_iff.mp hR).1
  have hI := (models_RCA0_iff.mp hR).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hR
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hR
  obtain ⟨p, hp, hz, hs⟩ := exists_branchPrefixes hR L
  have hb : M.IsCodedFun (codedUniv hCA) (branchBit L) := by
    let φ : BareFormula L2 2 1 :=
      (.bdMem (&0) 0 ⟹ (&1 =' 0)) ⊓ (∼(.bdMem (&0) 0) ⟹ (&1 =' 1))
    refine Model.isCodedFun_of_sigma00_graph hB hI0 hCA φ (by simp [φ]) Fin.elim0 ![L] ?_
    intro s _ j
    by_cases h : s ∈ L <;> simp [φ, Fin.snoc, branchBit, h]
  have hf := hp.comp hB hI0 (models_RCA0_iff.mp hR).2.2 hb (fun _ _ => mem_codedUniv hCA _)
  have hpair : ∀ i j, L2.pair i j ∈ hf.graph ↔ j = branchBit L (p i) :=
    fun i _ => hf.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA i)
  have spec := branchPrefix_spec (p := p) (P := hp.graph) (f := hf.graph) (E := E) hB hI
    (fun n _ => hp.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA n))
    (hz.symm ▸ h0) (hz.symm ▸ L2.isSeqCode_zero_zero hB)
    (fun n hn hlen => ⟨hclosed _ hn n _ (hs n hlen), _, hpair n, hs n hlen⟩)
  refine ⟨hf.graph, fun x hx => ?_, fun n => ?_⟩
  · obtain ⟨i, _, hi⟩ := hf.mem_graph.mp hx
    exact ⟨i, _, hi⟩
  · obtain ⟨hn, hlen, _⟩ := spec L2.zero L2.zero n
    refine ⟨p n, hn, hlen, fun i j => (spec i j n).2.2, ?_⟩
    rw [hpair]
    by_cases h : p n ∈ L <;> simp [branchBit, h, (L2.one_ne_zero hB).symm]

/-- In `ACA₀` every infinite binary tree has a leftmost coded path. If another path agrees
below `n` and takes the left turn at `n`, so does this path. -/
theorem IsInfiniteBinaryTree.exists_leftmost_isPath (hM : M ⊨ ACA0)
    {T : CodedSet M} (hT : T.IsInfiniteBinaryTree) :
    ∃ f : CodedSet M, f.IsPath T ∧ ∀ g : CodedSet M, g.IsNatPath T → ∀ n,
      (∀ i j, L2.lt i n → (L2.pair i j ∈ f ↔ L2.pair i j ∈ g)) →
      L2.pair n L2.zero ∈ g → L2.pair n L2.zero ∈ f := by
  have hR := models_RCA0_of_models_ACA0 hM
  have hB := (models_ACA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hR
  obtain ⟨E, L, hE, hL, hclosed⟩ := exists_leftmost_choice hM hT.isBinaryTree
  have h0 := (hE _).mpr (hT.isInfiniteNatTree.isExtendable_zero hB hI0)
  obtain ⟨f, hp, hf⟩ := exists_branch_of_closed hR h0 hclosed
  refine ⟨f, IsNatPath.isPath hB hI0 hT.isBinaryTree ?_, ?_⟩
  · refine (isNatPath_iff_pair_and_prefixes hB hI0).mpr ⟨hp, fun n => ?_⟩
    obtain ⟨s, hs, hn, ha, _⟩ := hf n
    exact ⟨s, ((hE s).mp hs).mem hT.isBinaryTree.isNatTree, hn, ha⟩
  · intro g hg n heq hg0
    obtain ⟨s, _, hn, ha, hleft⟩ := hf n
    obtain ⟨t, ⟨_, htlen, hb⟩, -⟩ := hg.existsUnique_prefix_mem hB hI0 (L2.add n L2.one)
    refine hleft.mpr ((hL s).mpr ⟨n, t, (hE t).mpr (hg.isExtendable hB hI0 htlen hb), ?_⟩)
    refine (L2.extendsSeq_def _ _ _ _).mpr ⟨hn, htlen, fun i j hi => ?_,
      (hb n _ (L2.lt_add_one hB n)).mp hg0⟩
    exact (ha i j hi).symm.trans ((heq i j hi).trans
      (hb i j ((L2.lt_add_one_iff hB).mpr (L2.le_of_lt hi))))

end TauCeti.SecondOrder.CodedSet
