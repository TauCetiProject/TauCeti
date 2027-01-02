/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Function.Basic
public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Basic
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Coding.Function.PrimRec
import TauCeti.SecondOrderArithmetic.Coding.Sequence.Construction
import TauCeti.SecondOrderArithmetic.Subsystems.Bounding
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Coded upper bounds on binary sequence codes in models of `RCA₀`

This file constructs, inside any model `M ⊨ RCA₀`, a coded total function `B : N → N` strictly
bounding all canonical binary sequence codes of each internal length `k`
(`exists_isBinarySeqCode_bound`) [S, §IV.4].

The one-step bound `step b k` is obtained by `Σ⁰₁` bounding over all binary sequence codes
`s < b` of length `k`, taking the least bound by `Σ⁰₀` minimization so that `step` is coded by
`Σ⁰₀` comprehension. Primitive recursion then iterates `step` starting from `B 0 = 1`.

## Main results

* `TauCeti.SecondOrderArithmetic.exists_isBinarySeqCode_bound`: in any model of `RCA₀`, a coded
  function bounds all canonical binary sequence codes of each length.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §IV.4, Lemma IV.4.4.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

private def binStepFormula : BareFormula L2 3 0 :=
  L2.allLtN (&0) (L2.isBinarySeqCodeFormula (&3) (&1) ⟹
    L2.exLtN (&2) (L2.extendsSeqFormula (&3) (&1) 0 (&4)) ⊓
    L2.exLtN (&2) (L2.extendsSeqFormula (&3) (&1) 1 (&4)))

private theorem isSigma00_binStepFormula : binStepFormula.IsSigma00 := by
  simp [binStepFormula]

section Structure

variable {N : Type w} [L2.Structure N]

private def BinStepBound (b k w : N) : Prop :=
  ∀ s : N, L2.lt s b → L2.IsBinarySeqCode s k →
    (∃ t : N, L2.lt t w ∧ L2.ExtendsSeq s k L2.zero t) ∧
    (∃ t : N, L2.lt t w ∧ L2.ExtendsSeq s k L2.one t)

section Model

variable {M : SecondOrder.Model N}

private theorem realize_binStepFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (b k w : N) :
    binStepFormula.Realize M ![b, k, w] Fin.elim0 ↔ BinStepBound b k w := by
  simp [binStepFormula, BinStepBound, L2.realize_isBinarySeqCodeFormula hB hI,
    L2.realize_extendsSeqFormula hB hI]

private theorem exists_binStepBound (hM : M ⊨ RCA0) (b k : N) :
    ∃ w : N, BinStepBound b k w := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI1 := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  let ψ : BareFormula L2 3 0 :=
    ∼(L2.isBinarySeqCodeFormula (&1) (&0)) ⊔
      (L2.exLtN (&2) (L2.extendsSeqFormula (&1) (&0) 0 (&3)) ⊓
       L2.exLtN (&2) (L2.extendsSeqFormula (&1) (&0) 1 (&3)))
  have hψ : ∀ s p : N, ψ.Realize M (Fin.snoc (Fin.snoc ![k] s) p) Fin.elim0 ↔
      L2.IsBinarySeqCode s k →
        (∃ t : N, L2.lt t p ∧ L2.ExtendsSeq s k L2.zero t) ∧
        (∃ t : N, L2.lt t p ∧ L2.ExtendsSeq s k L2.one t) := fun s p => by
    simp [ψ, L2.realize_isBinarySeqCodeFormula hB hI0, L2.realize_extendsSeqFormula hB hI0,
      imp_iff_not_or]
  obtain ⟨w, hw⟩ := bounding_of_models_sigma0kBound (models_sigma01Bound hM)
    (ψ := ψ) (.of_isSigma00 (by simp [ψ])) (v := Empty.elim) (V := Empty.elim)
    (xs := ![k]) (Xs := Fin.elim0) b fun s _ => by
      by_cases hs : L2.IsBinarySeqCode s k
      · obtain ⟨t₀, ht₀, -⟩ := L2.existsUnique_extendsSeq hB hI1 hs.isSeqCode L2.zero
        obtain ⟨t₁, ht₁, -⟩ := L2.existsUnique_extendsSeq hB hI1 hs.isSeqCode L2.one
        refine ⟨L2.add (L2.add t₀ t₁) L2.one, (hψ s _).mpr fun _ => ?_⟩
        exact ⟨⟨t₀, (L2.lt_add_one_iff hB).mpr (L2.le_add_right hB hI0 t₀ t₁), ht₀⟩,
          ⟨t₁, (L2.lt_add_one_iff hB).mpr (L2.le_add_left hB hI0 t₀ t₁), ht₁⟩⟩
      · exact ⟨L2.zero, (hψ s _).mpr fun h => absurd h hs⟩
  refine ⟨w, fun s hsb hs => ?_⟩
  obtain ⟨p, hpw, hp⟩ := hw s hsb
  obtain ⟨⟨t₀, ht₀p, ht₀⟩, ⟨t₁, ht₁p, ht₁⟩⟩ := (hψ s p).mp hp hs
  exact ⟨⟨t₀, L2.lt_trans hB hI0 ht₀p hpw, ht₀⟩, ⟨t₁, L2.lt_trans hB hI0 ht₁p hpw, ht₁⟩⟩

private theorem exists_coded_binStepBound (hM : M ⊨ RCA0) :
    let U := codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)
    ∃ step : N → N → N, M.IsCodedFun2 U U step ∧ ∀ b k : N, BinStepBound b k (step b k) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  have hex : ∀ b k : N, ∃ w : N, BinStepBound b k w ∧
      ∀ w' : N, L2.lt w' w → ¬ BinStepBound b k w' := fun b k =>
    exists_least_of_models_sigma0kInd hB hI0 binStepFormula (.of_isSigma00 isSigma00_binStepFormula)
      ![b, k] Fin.elim0 (fun w => by
        simpa [Matrix.Fin.snoc_vecCons] using realize_binStepFormula hB hI0 b k w)
      (exists_binStepBound hM b k)
  choose step hstep using hex
  let := L2.linearOrder hB hI0
  have hmin (b k : N) : Minimal (BinStepBound b k) (step b k) :=
    minimal_iff_forall_lt.mpr (hstep b k)
  refine ⟨step, ?_, fun b k => (hstep b k).1⟩
  refine Model.isCodedFun2_of_sigma00_graph hB hI0 hCA binStepFormula.leastWitness
    isSigma00_binStepFormula.leastWitness Fin.elim0 Fin.elim0 fun b _ k _ w => ?_
  have heq : Minimal (BinStepBound b k) w ↔ w = step b k :=
    minimal_iff_eq (hstep b k).1 fun _ hw => (hmin b k).le hw
  rw [← heq, minimal_iff_forall_lt]
  have hreal (u : N) :
      binStepFormula.Realize M ![b, k, u] Fin.elim0 ↔ BinStepBound b k u :=
    realize_binStepFormula hB hI0 b k u
  simp only [BareFormula.Realize, BoundedFormula.realize_leastWitness, Fin.init_snoc, Fin.snoc_last]
  simp only [Matrix.empty_eq Fin.elim0, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons]
  exact and_congr (hreal w) (forall_congr' fun u => imp_congr_right fun _ => not_congr (hreal u))

/-- In every model of `RCA₀`, there is a coded total function `B : N → N` strictly bounding all
canonical binary sequence codes of each internal length `k`. -/
theorem exists_isBinarySeqCode_bound (hM : M ⊨ RCA0) :
    ∃ B : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) B ∧
      ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI1 := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨step, hstep_coded, hstep_bound⟩ := exists_coded_binStepBound hM
  obtain ⟨B, hB_coded, hB0, hBsucc⟩ :=
    exists_primrec_unary hM (codedUniv hCA) (mem_codedUniv hCA) L2.one step hstep_coded
  refine ⟨B, hB_coded, ?_⟩
  let indF : BareFormula L2 1 1 :=
    ∀ⁿ ∀ⁿ (.bdMem (L2.pairTerm (&0) (&1)) 0 ⟹ L2.isBinarySeqCodeFormula (&2) (&0) ⟹
      L2.ltFormula (&2) (&1))
  refine induction_of_models_pi0kInd (models_pi01Ind hM) indF
    (.allN (.allN (.of_isSigma00 (by simp)))) Fin.elim0 ![hB_coded.graph]
    (P := fun k => ∀ s : N, L2.IsBinarySeqCode s k → L2.lt s (B k)) (fun k => ?_) ?_ ?_
  · simp [indF, hB_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA k),
      L2.realize_isBinarySeqCodeFormula hB hI0, Fin.snoc]
  · intro s hs
    rw [hs.isSeqCode.eq_zero_of_isSeqCode_zero hB hI0, hB0]
    exact L2.zero_lt_one hB hI0
  · intro k ih s hs
    obtain ⟨⟨s₀, j⟩, hext, -⟩ :=
      L2.existsUnique_extendsSeq_of_isSeqCode_add_one hB hI1 hs.isSeqCode
    obtain ⟨l₀, -, hs₀_bin⟩ := (hext.isSeqPrefix hB).isBinarySeqCode hB hI0 hs
    have hl₀ : l₀ = k :=
      hs₀_bin.isSeqCode.unique_length hB hI0 ((L2.extendsSeq_def _ _ _ _).mp hext).1
    have hs₀_bin' : L2.IsBinarySeqCode s₀ k := hl₀ ▸ hs₀_bin
    have hbd := hstep_bound (B k) k s₀ (ih s₀ hs₀_bin') hs₀_bin'
    rw [hBsucc]
    rcases ((L2.isBinarySeqCode_def _ _).mp hs).2 k j (L2.lt_add_one hB k)
        ((L2.extendsSeq_def _ _ _ _).mp hext).2.2.2 with rfl | rfl
    · obtain ⟨t, htw, ht⟩ := hbd.1
      rwa [hext.unique hB hI0 ht]
    · obtain ⟨t, htw, ht⟩ := hbd.2
      rwa [hext.unique hB hI0 ht]

end Model

end Structure

end TauCeti.SecondOrderArithmetic
