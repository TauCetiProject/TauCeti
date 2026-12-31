/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Tree
import TauCeti.SecondOrderArithmetic.Coding.Function.PrimRec

/-!
# The formal system `WKL₀`

This file defines Weak König's Lemma as a semantic predicate on extensional `L₂`-models
(`TauCeti.SecondOrder.Model.ModelsWKL`) and as a single closed `L₂`-sentence
(`TauCeti.SecondOrderArithmetic.WKL`), together with the theory `WKL0 := RCA0 ∪ {WKL}`
[S, I.10.1; DM, §5.6.13].

It proves the semantic characterization `TauCeti.SecondOrder.Model.satisfies_WKL` in any model of
`basicAxioms` and `Σ⁰₀` induction, the resulting equivalence
`TauCeti.SecondOrderArithmetic.models_WKL0_iff_modelsWKL`, and the implication `ACA₀ ⊨ WKL₀`
(`TauCeti.SecondOrderArithmetic.modelsWKL_of_models_ACA0`,
`models_WKL0_of_models_ACA0`, and `ACA0_entailsTheory_WKL0`) by forming the leftmost extendible
path using arithmetical comprehension and primitive recursion [S, I.10.2; DM, §5.6.14(1)].

## Main definitions

* `TauCeti.SecondOrder.Model.ModelsWKL`: every coded infinite binary tree has a coded infinite
  binary path.
* `TauCeti.SecondOrderArithmetic.WKL`: the closed `L₂`-sentence expressing Weak König's Lemma
  using the `Σ⁰₀` sequence predicates from `Coding.Sequence.Formula`.
* `TauCeti.SecondOrderArithmetic.WKL0`: the formal system `RCA0 ∪ {WKL}`.

## Main results

* `TauCeti.SecondOrder.Model.satisfies_WKL`: `M ⊨ WKL ↔ M.ModelsWKL` over `basicAxioms` and
  `Σ⁰₀` induction.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff_modelsWKL`: `M ⊨ WKL0 ↔ M ⊨ RCA0 ∧ M.ModelsWKL`.
* `TauCeti.SecondOrderArithmetic.modelsWKL_of_models_ACA0`,
  `TauCeti.SecondOrderArithmetic.models_WKL0_of_models_ACA0`, and
  `TauCeti.SecondOrderArithmetic.ACA0_entailsTheory_WKL0`: every model of `ACA₀` satisfies `WKL₀`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.10.1–I.10.2.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§5.6.13–5.6.14.
-/

public section

universe w

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

/-- Weak König's Lemma in an extensional `L₂`-model `M`: every coded infinite binary tree has a
coded infinite binary path [S, I.10.1; DM, §5.6.13]. -/
def ModelsWKL {N : Type w} [L2.Structure N] (M : Model N) : Prop :=
  ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ f : CodedSet M, f.IsPath T

theorem modelsWKL_def {N : Type w} [L2.Structure N] (M : Model N) :
    M.ModelsWKL ↔ ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ f : CodedSet M, f.IsPath T :=
  (Iff.rfl)

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- The closed `L₂`-sentence expressing Weak König's Lemma: every coded infinite binary tree
`T ⊆ 2^{<N}` admits a coded infinite binary path `f : N → {0, 1}` [S, I.10.1]. -/
def WKL : Sentence L2 :=
  let tree : BareFormula L2 0 1 :=
    (∀ⁿ (.bdMem (&(Fin.last 0)) (Fin.last 0) ⟹
        ∃ⁿ (L2.isBinarySeqCodeFormula (&((Fin.last 0).castSucc)) (&(Fin.last 1))))) ⊓
    (∀ⁿ (∀ⁿ (.bdMem (&(Fin.last 1)) (Fin.last 0) ⟹
      L2.isSeqPrefixFormula (&((Fin.last 0).castSucc)) (&(Fin.last 1)) ⟹
      .bdMem (&((Fin.last 0).castSucc)) (Fin.last 0)))) ⊓
    (∀ⁿ (∃ⁿ (.bdMem (&(Fin.last 1)) (Fin.last 0) ⊓
      L2.isBinarySeqCodeFormula (&(Fin.last 1)) (&((Fin.last 0).castSucc)))))
  let path : BareFormula L2 0 2 :=
    (∀ⁿ (.bdMem (&(Fin.last 0)) (Fin.last 1) ⟹
      ∃ⁿ (∃ⁿ (&((Fin.last 0).castSucc.castSucc) ='
        L2.pairTerm (&((Fin.last 1).castSucc)) (&(Fin.last 2)))))) ⊓
    (∀ⁿ (∃ⁿ (.bdMem (L2.pairTerm (&((Fin.last 0).castSucc)) (&(Fin.last 1))) (Fin.last 1) ⊓
      ∀ⁿ (.bdMem (L2.pairTerm (&((Fin.last 0).castSucc.castSucc)) (&(Fin.last 2))) (Fin.last 1) ⟹
        (&(Fin.last 2) =' (&((Fin.last 1).castSucc))))))) ⊓
    (∀ⁿ (∀ⁿ (.bdMem (L2.pairTerm (&((Fin.last 0).castSucc)) (&(Fin.last 1))) (Fin.last 1) ⟹
      ((&(Fin.last 1) =' 0) ⊔ (&(Fin.last 1) =' 1))))) ⊓
    (∀ⁿ (∃ⁿ (.bdMem (&(Fin.last 1)) (Fin.last 0).castSucc ⊓
      L2.isSeqCodeFormula (&(Fin.last 1)) (&((Fin.last 0).castSucc)) ⊓
      L2.allLtN (&((Fin.last 0).castSucc))
        (∀ⁿ (.bdMem (L2.pairTerm (&((Fin.last 2).castSucc)) (&(Fin.last 3))) (Fin.last 1) ⇔
          L2.seqAtFormula (&((Fin.last 1).castSucc.castSucc))
            (&((Fin.last 2).castSucc)) (&(Fin.last 3)))))))
  ∀ˢ (tree ⟹ ∃ˢ path)

/-- The formal system `WKL₀ := RCA₀ ∪ {WKL}` [S, I.10.1]. -/
def WKL0 : Theory L2 :=
  RCA0 ∪ {WKL}

theorem WKL0_def : WKL0 = RCA0 ∪ {WKL} :=
  (rfl)

theorem RCA0_subset_WKL0 : RCA0 ⊆ WKL0 :=
  Set.subset_union_left

theorem WKL_mem_WKL0 : WKL ∈ WKL0 :=
  Set.mem_union_right _ (Set.mem_singleton WKL)

/-- Membership characterization of the theory `WKL₀`. -/
@[simp] theorem mem_WKL0_iff {σ : Sentence L2} : σ ∈ WKL0 ↔ σ ∈ RCA0 ∨ σ = WKL := by
  simp [WKL0_def, or_comm]

/-- A model satisfies `WKL₀` iff it satisfies `RCA₀` and `WKL`. -/
theorem models_WKL0_iff {N : Type w} [L2.Structure N] {M : SecondOrder.Model N} :
    M ⊨ WKL0 ↔ M ⊨ RCA0 ∧ M ⊨ WKL := by
  rw [WKL0_def, Theory.model_union_iff, Theory.model_singleton_iff]

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

/-- Semantic characterization of the syntactic sentence `WKL` in any model of `basicAxioms` and
`Σ⁰₀` induction [S, I.10.1]. -/
@[simp] theorem satisfies_WKL {N : Type w} [L2.Structure N] (M : Model N)
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    M ⊨ WKL ↔ M.ModelsWKL := by
  simp only [WKL, Sentence.realize_allS, BareFormula.Realize, BoundedFormula.realize_imp,
    BoundedFormula.realize_exS, BoundedFormula.realize_inf, BoundedFormula.realize_allN,
    BoundedFormula.realize_exN, BoundedFormula.realize_bdMem, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, BoundedFormula.realize_equal,
    L2.realize_isBinarySeqCodeFormula hB hI, L2.realize_isSeqPrefixFormula hB hI,
    L2.realize_isSeqCodeFormula hB hI, L2.realize_allLtN, L2.realize_seqAtFormula hB hI,
    L2.realize_pairTerm, L2.realize_zero, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, and_assoc,
    modelsWKL_def, CodedSet.isInfiniteBinaryTree_def, CodedSet.isBinaryTree_def,
    CodedSet.isPath_def, CodedSet.isNatPath_def, CodedSet.isNatSeq_def]
  refine forall_congr' fun T => imp_congr_right fun _ => exists_congr fun f => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine ⟨fun ⟨hbin, hpath⟩ => ⟨fun k => ?_, hbin⟩, fun ⟨hpath, hbin⟩ => ⟨hbin, fun k => ?_⟩⟩
  · obtain ⟨s, hs, hlen, hseq⟩ := hpath k
    exact ⟨s, hs, hlen, fun i j hlt => hseq i hlt j⟩
  · obtain ⟨s, hs, hlen, hseq⟩ := hpath k
    exact ⟨s, hs, hlen, fun i hlt j => hseq i j hlt⟩

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section WKL0Basics

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- A model satisfies `WKL₀` iff it satisfies `RCA₀` and `ModelsWKL`. -/
theorem models_WKL0_iff_modelsWKL : M ⊨ WKL0 ↔ M ⊨ RCA0 ∧ M.ModelsWKL := by
  rw [models_WKL0_iff]
  exact and_congr_right fun hM =>
    M.satisfies_WKL (models_RCA0_iff.mp hM).1 (models_sigma0kInd_zero_of_models_RCA0 hM)

/-- Every model of `WKL₀` is a model of `RCA₀`. -/
theorem models_RCA0_of_models_WKL0 (hM : M ⊨ WKL0) : M ⊨ RCA0 :=
  (models_WKL0_iff.mp hM).1

/-- Every model of `WKL₀` satisfies `ModelsWKL`. -/
theorem modelsWKL_of_models_WKL0 (hM : M ⊨ WKL0) : M.ModelsWKL :=
  (models_WKL0_iff_modelsWKL.mp hM).2

end WKL0Basics

/-! ### `ACA₀ ⊨ WKL₀` via the leftmost extendible path -/

section ACA0EntailsWKL0

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Functional step relation selecting the leftmost extendible bit extension of `s` of length `m`,
defaulting to `0` when neither bit extends inside `E`. -/
private def LeftmostStepRel (E : CodedSet M) (s m y : N) : Prop :=
  (L2.ExtendsSeq s m L2.zero y ∧ y ∈ E) ∨
  ((¬ ∃ s₀ : N, L2.ExtendsSeq s m L2.zero s₀ ∧ s₀ ∈ E) ∧ L2.ExtendsSeq s m L2.one y ∧ y ∈ E) ∨
  ((¬ ∃ s₀ : N, L2.ExtendsSeq s m L2.zero s₀ ∧ s₀ ∈ E) ∧
    (¬ ∃ s₁ : N, L2.ExtendsSeq s m L2.one s₁ ∧ s₁ ∈ E) ∧ y = L2.zero)

/-- Arithmetical formula defining the graph of `LeftmostStepRel E` on pairs `((s, m), y)`. -/
private def leftmostStepGraphFormula : BareFormula L2 1 1 :=
  let s : L2.Term (Empty ⊕ Fin 5) := &(Fin.last 3).castSucc
  let m : L2.Term (Empty ⊕ Fin 5) := &(Fin.last 4)
  let y : L2.Term (Empty ⊕ Fin 5) := &(Fin.last 2).castSucc.castSucc
  let extBit (b : L2.Term (Empty ⊕ Fin 5)) : BareFormula L2 5 1 :=
    L2.extendsSeqFormula s m b y ⊓ .bdMem y 0
  let hasBit (b : L2.Term (Empty ⊕ Fin 6)) : BareFormula L2 5 1 :=
    ∃ⁿ (L2.extendsSeqFormula (&(Fin.last 3).castSucc.castSucc)
      (&(Fin.last 4).castSucc) b (&(Fin.last 5)) ⊓ .bdMem (&(Fin.last 5)) 0)
  L2.exPairFormula (&(Fin.last 0))
    (L2.exPairFormula (&(Fin.last 1).castSucc)
      (extBit 0 ⊔ ((∼(hasBit 0) ⊓ extBit 1) ⊔
        (∼(hasBit 0) ⊓ (∼(hasBit 1) ⊓ (y =' 0))))))

private theorem leftmostStepRel_existsUnique (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (E : CodedSet M) (s m : N) : ∃! y : N, LeftmostStepRel E s m y := by
  by_cases h0 : ∃ s₀ : N, L2.ExtendsSeq s m L2.zero s₀ ∧ s₀ ∈ E
  · obtain ⟨s₀, hs₀, hE₀⟩ := h0
    refine ⟨s₀, .inl ⟨hs₀, hE₀⟩, fun y hy => ?_⟩
    rcases hy with ⟨hy₀, -⟩ | ⟨hn0, -, -⟩ | ⟨hn0, -, -⟩
    · exact hy₀.unique hB hI0 hs₀
    · exact absurd ⟨s₀, hs₀, hE₀⟩ hn0
    · exact absurd ⟨s₀, hs₀, hE₀⟩ hn0
  · by_cases h1 : ∃ s₁ : N, L2.ExtendsSeq s m L2.one s₁ ∧ s₁ ∈ E
    · obtain ⟨s₁, hs₁, hE₁⟩ := h1
      refine ⟨s₁, .inr (.inl ⟨h0, hs₁, hE₁⟩), fun y hy => ?_⟩
      rcases hy with ⟨hy₀, hEy⟩ | ⟨-, hy₁, -⟩ | ⟨-, hn1, -⟩
      · exact absurd ⟨y, hy₀, hEy⟩ h0
      · exact hy₁.unique hB hI0 hs₁
      · exact absurd ⟨s₁, hs₁, hE₁⟩ hn1
    · refine ⟨L2.zero, .inr (.inr ⟨h0, h1, rfl⟩), fun y hy => ?_⟩
      rcases hy with ⟨hy₀, hEy⟩ | ⟨-, hy₁, hEy⟩ | ⟨-, -, rfl⟩
      · exact absurd ⟨y, hy₀, hEy⟩ h0
      · exact absurd ⟨y, hy₁, hEy⟩ h1
      · rfl

private theorem exists_leftmost_stepFun (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ arithCA) (U E : CodedSet M) (hU : ∀ x : N, x ∈ U) :
    ∃ step : N → N → N, M.IsCodedFun2 U U step ∧ ∀ s m : N, LeftmostStepRel E s m (step s m) := by
  have huniq := leftmostStepRel_existsUnique hB hI0 E
  let step : N → N → N := fun s m => Classical.choose (huniq s m).exists
  have hstep : ∀ s m : N, LeftmostStepRel E s m (step s m) :=
    fun s m => Classical.choose_spec (huniq s m).exists
  have hφ : leftmostStepGraphFormula.IsArithmetical := by
    simp [leftmostStepGraphFormula, L2.exPairFormula_def,
      (L2.isSigma00_extendsSeqFormula _ _ _ _).isSetQF]
  obtain ⟨G, hG⟩ :=
    (M.satisfies_caInstance leftmostStepGraphFormula).mp
      (models_arithCA_iff.mp hCA 0 1 leftmostStepGraphFormula hφ) Fin.elim0 ![E]
  have heq : (G : Set N) =
      Set.image2 (fun s m => L2.pair (L2.pair s m) (step s m)) (U : Set N) (U : Set N) := by
    ext p
    rw [SetLike.mem_coe, hG p, Set.mem_image2]
    simp only [leftmostStepGraphFormula, BareFormula.Realize,
      L2.realize_exPairFormula hB hI0, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      BoundedFormula.realize_not, BoundedFormula.realize_exN, BoundedFormula.realize_equal,
      BoundedFormula.realize_bdMem, L2.realize_extendsSeqFormula hB hI0,
      L2.realize_zero, L2.realize_one,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
    constructor
    · rintro ⟨sm, y, rfl, s, m, rfl, hrel⟩
      have hyeq : y = step s m := (huniq s m).unique hrel (hstep s m)
      exact ⟨s, hU s, m, hU m, by rw [hyeq]⟩
    · rintro ⟨s, -, m, -, rfl⟩
      exact ⟨L2.pair s m, step s m, rfl, s, m, rfl, hstep s m⟩
  exact ⟨step, (Model.isCodedFun2_def U U step).mpr (heq ▸ G.coe_mem_sets), hstep⟩

/-- Arithmetical induction formula asserting that `seqCode k` lies in `E`, codes a sequence of
length `k`, and agrees with `seqCode (i + 1)` at every index `i < k`. -/
private def leftmostSpecFormula : BareFormula L2 1 2 :=
  ∃ⁿ (.bdMem (L2.pairTerm (&(Fin.last 0).castSucc) (&(Fin.last 1))) 1 ⊓
    .bdMem (&(Fin.last 1)) 0 ⊓
    L2.isSeqCodeFormula (&(Fin.last 1)) (&(Fin.last 0).castSucc) ⊓
    L2.allLtN (&(Fin.last 0).castSucc)
      (∀ⁿ (.bdMem (L2.pairTerm (&(Fin.last 2).castSucc + 1) (&(Fin.last 3))) 1 ⟹
        ∀ⁿ (L2.seqAtFormula (&(Fin.last 3).castSucc)
              (&(Fin.last 2).castSucc.castSucc) (&(Fin.last 4)) ⇔
            L2.seqAtFormula (&(Fin.last 1).castSucc.castSucc.castSucc)
              (&(Fin.last 2).castSucc.castSucc) (&(Fin.last 4))))))

private theorem realize_leftmostSpecFormula (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {E U : CodedSet M} (hU : ∀ x : N, x ∈ U) {seqCode : N → N} (hseqCoded : M.IsCodedFun U seqCode)
    (k : N) :
    leftmostSpecFormula.Realize M (Fin.snoc Fin.elim0 k) ![E, hseqCoded.graph] ↔
      (seqCode k ∈ E ∧ L2.IsSeqCode (seqCode k) k ∧
        ∀ i : N, L2.lt i k → ∀ j : N, L2.SeqAt (seqCode (L2.add i L2.one)) i j ↔
          L2.SeqAt (seqCode k) i j) := by
  simp only [leftmostSpecFormula, BareFormula.Realize, BoundedFormula.realize_exN,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdMem, BoundedFormula.realize_allN,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, L2.realize_allLtN,
    L2.realize_isSeqCodeFormula hB hI0, L2.realize_seqAtFormula hB hI0, L2.realize_pairTerm,
    L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var, Function.comp_apply,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
    hseqCoded.pair_mem_graph_iff hB hI0 (hU _), exists_eq_left, forall_eq, and_assoc]

private theorem leftmost_seqCode_spec (hM : M ⊨ ACA0) {T E U : CodedSet M}
    (hT : T.IsInfiniteBinaryTree) (hE : ∀ s : N, s ∈ E ↔ T.IsExtendible s)
    (hU : ∀ x : N, x ∈ U) {step : N → N → N}
    (hstep : ∀ s m : N, LeftmostStepRel E s m (step s m))
    {seqCode : N → N} (hseqCoded : M.IsCodedFun U seqCode)
    (hseq0 : seqCode L2.zero = L2.zero)
    (hseqSucc : ∀ m : N, seqCode (L2.add m L2.one) = step (seqCode m) m) :
    ∀ k : N, seqCode k ∈ E ∧ L2.IsSeqCode (seqCode k) k ∧
      ∀ i : N, L2.lt i k → ∀ j : N, L2.SeqAt (seqCode (L2.add i L2.one)) i j ↔
        L2.SeqAt (seqCode k) i j := by
  have hB := (models_ACA0_iff.mp hM).1
  have hInd := (models_ACA0_iff.mp hM).2.1
  have hCA := (models_ACA0_iff.mp hM).2.2
  have hI := (models_RCA0_iff.mp (models_RCA0_of_models_ACA0 hM)).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 (models_RCA0_of_models_ACA0 hM)
  have hφ : leftmostSpecFormula.IsArithmetical := by
    simp [leftmostSpecFormula, (L2.isSigma00_isSeqCodeFormula _ _).isSetQF,
      (L2.isSigma00_seqAtFormula _ _ _).isSetQF]
  have hind := (M.satisfies_indInstance leftmostSpecFormula).mp
    (satisfies_indInstance_of_satisfies_caInstance hInd
      (models_arithCA_iff.mp hCA 0 2 leftmostSpecFormula hφ)) Fin.elim0 ![E, hseqCoded.graph]
  have hreal := realize_leftmostSpecFormula hB hI0 (E := E) hU hseqCoded
  refine fun k => (hreal k).mp (hind ?_ ?_ k)
  · exact (hreal L2.zero).mpr (by
      rw [hseq0]
      exact ⟨(hE _).mpr (hT.isInfiniteNatTree.isExtendible_zero hB hI0), L2.isSeqCode_zero_zero hB,
        fun i hi => absurd hi (L2.not_lt_zero hB i)⟩)
  · intro m hm
    obtain ⟨hEm, hcode, hagree⟩ := (hreal m).mp hm
    obtain ⟨b, s', hb, hext, hEs'⟩ :=
      hT.isBinaryTree.exists_isExtendible_child hB hI ((hE _).mp hEm) hcode
    have hsucc : ∃ b' : N, L2.ExtendsSeq (seqCode m) m b' (seqCode (L2.add m L2.one)) ∧
        seqCode (L2.add m L2.one) ∈ E := by
      rw [hseqSucc m]
      rcases hstep (seqCode m) m with ⟨hx, hEx⟩ | ⟨-, hx, hEx⟩ | ⟨hn0, hn1, -⟩
      · exact ⟨L2.zero, hx, hEx⟩
      · exact ⟨L2.one, hx, hEx⟩
      · rcases hb with rfl | rfl
        · exact absurd ⟨s', hext, (hE _).mpr hEs'⟩ hn0
        · exact absurd ⟨s', hext, (hE _).mpr hEs'⟩ hn1
    obtain ⟨b', hext', hEm1⟩ := hsucc
    obtain ⟨-, hcode', hagree', -⟩ := (L2.extendsSeq_def _ _ _ _).mp hext'
    refine (hreal (L2.add m L2.one)).mpr ⟨hEm1, hcode', fun i hi j => ?_⟩
    rcases (L2.le_def i m).mp ((L2.lt_add_one_iff hB).mp hi) with him | rfl
    · exact (hagree i him j).trans (hagree' i j him)
    · exact Iff.rfl

/-- Every model of `ACA₀` satisfies Weak König's Lemma [S, I.10.2; DM, §5.6.14(1)]. -/
theorem modelsWKL_of_models_ACA0 (hM : M ⊨ ACA0) : M.ModelsWKL := by
  have hRCA := models_RCA0_of_models_ACA0 hM
  have hB := (models_ACA0_iff.mp hM).1
  have hCA := (models_ACA0_iff.mp hM).2.2
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hRCA
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hRCA
  let U := codedUniv hCA0
  have hU : ∀ x : N, x ∈ U := mem_codedUniv hCA0
  intro T hT
  obtain ⟨E, hE⟩ := T.exists_isExtendible hB hI0 (hCA.mono (sigma0kCA_subset_arithCA 2))
  obtain ⟨step, hstepCoded, hstep⟩ := exists_leftmost_stepFun hB hI0 hCA U E hU
  obtain ⟨seqCode, hseqCoded, hseq0, hseqSucc⟩ :=
    exists_primrec_unary hRCA U hU L2.zero step hstepCoded
  have hspec := leftmost_seqCode_spec hM hT hE hU hstep hseqCoded hseq0 hseqSucc
  have hseqNat : hseqCoded.graph.IsNatSeq :=
    (CodedSet.isNatSeq_def _).mpr
      ⟨fun p hp => by obtain ⟨k, -, hp'⟩ := hseqCoded.mem_graph.mp hp; exact ⟨k, seqCode k, hp'⟩,
       fun k => (existsUnique_congr fun s =>
          (hseqCoded.pair_mem_graph_iff hB hI0 (hU k)).symm).mp existsUnique_eq⟩
  obtain ⟨f, hf, -⟩ := hseqNat.exists_isNatPath hB hI0 (models_RCA0_iff.mp hRCA).2.2
    (fun k s hks => by
      obtain rfl := (hseqCoded.pair_mem_graph_iff hB hI0 (hU k)).mp hks
      exact ⟨((hE _).mp (hspec k).1).mem, (hspec k).2.1⟩)
    (fun k s i s' j hi hks his' => by
      obtain rfl := (hseqCoded.pair_mem_graph_iff hB hI0 (hU k)).mp hks
      obtain rfl := (hseqCoded.pair_mem_graph_iff hB hI0 (hU _)).mp his'
      exact (hspec k).2.2 i hi j)
  exact ⟨f, hf.isPath hB hI0 hT.isBinaryTree⟩

/-- Every model of `ACA₀` is a model of `WKL₀` [S, I.10.2; DM, §5.6.14(1)]. -/
theorem models_WKL0_of_models_ACA0 (hM : M ⊨ ACA0) : M ⊨ WKL0 :=
  models_WKL0_iff_modelsWKL.mpr ⟨models_RCA0_of_models_ACA0 hM, modelsWKL_of_models_ACA0 hM⟩

/-- `ACA₀` semantically entails `WKL₀` [S, I.10.2; DM, §5.6.14(1)]. -/
theorem ACA0_entailsTheory_WKL0 : ACA0.EntailsTheory WKL0 :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM => models_WKL0_of_models_ACA0 hM

end ACA0EntailsWKL0

end TauCeti.SecondOrderArithmetic
