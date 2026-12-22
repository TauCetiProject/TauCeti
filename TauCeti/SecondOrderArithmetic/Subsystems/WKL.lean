/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Basic
public import TauCeti.SecondOrderArithmetic.Subsystems.Basic

/-!
# The formal system `WKL₀`

This file defines Weak König's Lemma as a single closed `L₂`-sentence `WKL` using the `Σ⁰₀`
sequence and binary-tree coding formulas of `TauCeti.SecondOrderArithmetic.Coding.Basic`, defines
the formal system `WKL0 := RCA0 ∪ {WKL}`, and gives its semantic characterization in terms of
`TauCeti.SecondOrder.Model.ModelsWKL` and `TauCeti.SecondOrder.CodedSet`.

## Main definitions and results

* `TauCeti.SecondOrder.Model.ModelsWKL`: every coded infinite binary tree in `M` has a coded
  infinite binary path in `M` [S, I.10.1; DM, Def. 5.6.13].
* `TauCeti.SecondOrderArithmetic.WKL`: the syntactic `L₂`-sentence expressing Weak König's Lemma.
* `TauCeti.SecondOrderArithmetic.WKL0`: the theory `RCA0 ∪ {WKL}` [S, I.10.1].
* `TauCeti.SecondOrder.Model.satisfies_WKL`: `M ⊨ WKL ↔ M.ModelsWKL`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff`: `M ⊨ WKL0 ↔ M ⊨ RCA0 ∧ M.ModelsWKL`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §I.10.1.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §5.6.13.
-/

public section

universe w

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped TauCeti.SecondOrder

/-- Weak König's Lemma in an `L₂`-model `M`: every coded infinite binary tree in `M` has a coded
infinite binary path in `M` [S, I.10.1; DM, 5.6.13]. -/
def ModelsWKL {N : Type w} [L2.Structure N] (M : Model N) : Prop :=
  ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ f : CodedSet M, f.IsPath T

theorem modelsWKL_iff {N : Type w} [L2.Structure N] (M : Model N) :
    M.ModelsWKL ↔ ∀ T : CodedSet M, T.IsInfiniteBinaryTree → ∃ f : CodedSet M, f.IsPath T :=
  (Iff.rfl)

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- Syntactic Weak König's Lemma axiom `WKL` in `L₂`: every coded infinite binary tree in
`2^{<N}` has a coded infinite binary path [S, I.10.1]. -/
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

theorem WKL_mem_WKL0 : WKL ∈ WKL0 :=
  Set.mem_union_right _ (Set.mem_singleton _)

theorem RCA0_subset_WKL0 : RCA0 ⊆ WKL0 :=
  Set.subset_union_left

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

/-- Semantic characterization of the syntactic sentence `WKL` in an `L₂`-model `M`. -/
@[simp] theorem satisfies_WKL {N : Type w} [L2.Structure N] (M : Model N) :
    M ⊨ WKL ↔ M.ModelsWKL := by
  simp only [WKL, Sentence.realize_allS, BareFormula.Realize, BoundedFormula.realize_imp,
    BoundedFormula.realize_exS, BoundedFormula.realize_inf, BoundedFormula.realize_allN,
    BoundedFormula.realize_exN, BoundedFormula.realize_bdMem, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, BoundedFormula.realize_equal, L2.realize_isBinarySeqCodeFormula,
    L2.realize_isSeqPrefixFormula, L2.realize_isSeqCodeFormula, L2.realize_allLtN,
    L2.realize_seqAtFormula, L2.realize_pairTerm, L2.realize_zero, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc, and_assoc, modelsWKL_iff, CodedSet.isInfiniteBinaryTree_iff,
    CodedSet.isBinaryTree_iff, CodedSet.isPath_iff, CodedSet.isNatPath_iff, CodedSet.isNatSeq_iff]
  refine forall_congr' fun T => imp_congr_right fun _ => exists_congr fun f => ?_
  refine and_congr_right fun _ => and_congr (forall_congr' fun _ => Iff.rfl) ?_
  refine ⟨fun ⟨hbin, hpath⟩ => ⟨fun k => ?_, hbin⟩, fun ⟨hpath, hbin⟩ => ⟨hbin, fun k => ?_⟩⟩
  · obtain ⟨s, hs, hlen, hseq⟩ := hpath k
    exact ⟨s, hs, hlen, fun i j hlt => hseq i hlt j⟩
  · obtain ⟨s, hs, hlen, hseq⟩ := hpath k
    exact ⟨s, hs, hlen, fun i hlt j => hseq i j hlt⟩

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- A model satisfies `WKL₀` iff it satisfies `RCA₀` and `ModelsWKL`. -/
theorem models_WKL0_iff : M ⊨ WKL0 ↔ M ⊨ RCA0 ∧ M.ModelsWKL := by
  rw [WKL0_def, Theory.model_union_iff, Theory.model_singleton_iff, M.satisfies_WKL]

/-- Every model of `WKL₀` satisfies `RCA₀`. -/
theorem models_RCA0_of_models_WKL0 (hM : M ⊨ WKL0) : M ⊨ RCA0 :=
  (models_WKL0_iff.mp hM).1

/-- Every model of `WKL₀` satisfies the sentence `WKL`. -/
theorem models_WKL_of_models_WKL0 (hM : M ⊨ WKL0) : M ⊨ WKL :=
  M.satisfies_WKL.mpr (models_WKL0_iff.mp hM).2

/-- Every model of `WKL₀` satisfies `ModelsWKL`. -/
theorem modelsWKL_of_models_WKL0 (hM : M ⊨ WKL0) : M.ModelsWKL :=
  (models_WKL0_iff.mp hM).2

end TauCeti.SecondOrderArithmetic
