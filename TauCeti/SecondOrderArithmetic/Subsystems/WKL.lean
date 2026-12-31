/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Tree
import TauCeti.SecondOrderArithmetic.Coding.Function.PrimRec

/-!
# Weak König's lemma in second-order arithmetic

`WKL` is a single sentence about coded binary trees. It asks for a set of pairs agreeing
with nodes at every length. Agreement at length `i + 1` forces a unique binary value at
`i`, so no separate totality or functionality clause is needed. The pair guard matters
because the quadratic pairing function need not be surjective. As in the realization
lemmas for the bounded sequence formulas, we assume the basic axioms and bounded induction
to interpret these tests. Both follow from `RCA0`.

`WKL0` adds this sentence to `RCA0`. In a model of `ACA0`, arithmetical comprehension
codes the extendable nodes and the nodes with an extendable left child. Primitive recursion
then follows the leftmost extendable child. Induction on the graph of this recursion
identifies its nodes with the prefixes of a coded path, including at nonstandard lengths.
This internalizes the construction of `leftmostPrefix` and `leftmostPath` in
`TauCeti.SecondOrderArithmetic.OmegaModels.Tree`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University
  Press, 2009, §§I.10.1–I.10.2, III.7.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Definition 5.6.13 and Theorem 5.6.14.
-/

public section

universe w

namespace TauCeti

open SecondOrder SecondOrderArithmetic
open scoped FirstOrder SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

namespace SecondOrder.Model

/-- Weak König's lemma for the internal trees and paths of an arithmetic model. -/
def ModelsWKL (M : Model N) : Prop :=
  ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ f : CodedSet M, f.IsPath T

theorem modelsWKL_iff (M : Model N) :
    M.ModelsWKL ↔ ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ f : CodedSet M, f.IsPath T :=
  (Iff.rfl)

end SecondOrder.Model

namespace SecondOrderArithmetic

/-- Weak König's lemma. Set variable `0` is the tree, and set variable `1` codes the path. -/
def WKL : Sentence L2 :=
  let tree : BareFormula L2 0 1 :=
    ((∀ⁿ (.bdMem (&0) 0 ⟹ ∃ⁿ L2.isBinarySeqCodeFormula (&0) (&1))) ⊓
      (∀ⁿ ∀ⁿ (.bdMem (&1) 0 ⟹ L2.isSeqPrefixFormula (&0) (&1) ⟹ .bdMem (&0) 0))) ⊓
    (∀ⁿ ∃ⁿ (.bdMem (&1) 0 ⊓ L2.isBinarySeqCodeFormula (&1) (&0)))
  let path : BareFormula L2 0 2 :=
    (∀ⁿ (.bdMem (&0) 1 ⟹ ∃ⁿ ∃ⁿ (&0 =' L2.pairTerm (&1) (&2)))) ⊓
    (∀ⁿ ∃ⁿ (.bdMem (&1) 0 ⊓ (L2.isSeqCodeFormula (&1) (&0) ⊓
      ∀ⁿ ∀ⁿ (L2.ltFormula (&2) (&0) ⟹
        (.bdMem (L2.pairTerm (&2) (&3)) 1 ⇔ L2.seqAtFormula (&1) (&2) (&3))))))
  ∀ˢ (tree ⟹ ∃ˢ path)

/-- Recursive comprehension with weak König's lemma. -/
def WKL0 : Theory L2 := RCA0 ∪ {WKL}

theorem WKL0_def : WKL0 = RCA0 ∪ {WKL} := (rfl)

end SecondOrderArithmetic

/-- The bounded sequence tests in `WKL` express weak König's lemma over the basic axioms
and bounded induction. -/
@[simp] theorem SecondOrder.Model.satisfies_WKL (M : Model N) (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) : M ⊨ WKL ↔ M.ModelsWKL := by
  rw [Model.modelsWKL_iff, WKL, Sentence.realize_allS]
  simp only [BareFormula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_exS]
  refine forall_congr' fun T => imp_congr_ctx ?_ fun hT => exists_congr fun f => ?_
  · simp [CodedSet.isInfiniteBinaryTree_def, CodedSet.isBinaryTree_def, Fin.snoc,
      L2.realize_isBinarySeqCodeFormula hB hI, L2.realize_isSeqPrefixFormula hB hI]
  · refine Iff.trans (b := f.IsNatPath T) ?_
      ⟨fun hf => hf.isPath hB hI hT.isBinaryTree, fun hf => hf.isNatPath⟩
    rw [CodedSet.isNatPath_iff_pair_and_prefixes hB hI]
    simp [Fin.snoc, L2.realize_isSeqCodeFormula hB hI, L2.realize_seqAtFormula hB hI]

namespace SecondOrderArithmetic

/-- A model of `WKL₀` is exactly a model of `RCA₀` with paths through all its infinite
binary trees. -/
theorem models_WKL0_iff : M ⊨ WKL0 ↔ M ⊨ RCA0 ∧ M.ModelsWKL := by
  rw [WKL0_def, Theory.model_union_iff, Theory.model_singleton_iff]
  exact and_congr_right fun h =>
    M.satisfies_WKL (models_RCA0_iff.mp h).1 (models_sigma0kInd_zero_of_models_RCA0 h)

end SecondOrderArithmetic

namespace SecondOrder.CodedSet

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
  let φ : BareFormula L2 1 1 :=
    ∀ⁿ ∃ⁿ (.bdMem (&2) 0 ⊓
      ∃ⁿ (L2.ltFormula (&1) (&3) ⊓
        (L2.isSeqCodeFormula (&2) (&3) ⊓ L2.isSeqPrefixFormula (&0) (&2))))
  have hφ : φ.IsArithmetical :=
    .allN (.exN (.inf (by simp) (.exN (BoundedFormula.IsSigma00.isSetQF (by simp)))))
  obtain ⟨E, hE'⟩ := (M.satisfies_caInstance φ).mp
    (models_arithCA_iff.mp hCA 0 1 φ hφ) Fin.elim0 ![T]
  have hE (s) : s ∈ E ↔ T.IsExtendable s := by
    rw [hE', isExtendable_iff]
    simp [φ, Fin.snoc, L2.realize_isSeqCodeFormula hB hI, L2.realize_isSeqPrefixFormula hB hI]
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
    obtain ⟨u, hu, -⟩ := L2.existsUnique_extendsSeq hB (models_RCA0_iff.mp hR).2.1
      (models_sigma0kCA_zero_of_models_RCA0 hR) hn L2.zero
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
    · obtain ⟨t, ht, -⟩ := L2.existsUnique_extendsSeq hB hI hCA hs (branchBit L s)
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

end SecondOrder.CodedSet

namespace SecondOrderArithmetic

/-- Every model of `ACA₀` satisfies `WKL₀`. -/
theorem models_WKL0_of_models_ACA0 (hM : M ⊨ ACA0) : M ⊨ WKL0 := by
  rw [models_WKL0_iff, Model.modelsWKL_iff]
  refine ⟨models_RCA0_of_models_ACA0 hM, fun _ hT => ?_⟩
  obtain ⟨f, hf, _⟩ := hT.exists_leftmost_isPath hM
  exact ⟨f, hf⟩

/-- `ACA₀` semantically entails `WKL₀` (Simpson, I.10.2). -/
theorem ACA0_entailsTheory_WKL0 : ACA0.EntailsTheory WKL0 :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM => models_WKL0_of_models_ACA0 hM

end SecondOrderArithmetic

end TauCeti
