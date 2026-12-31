/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Formula
public import TauCeti.SecondOrderArithmetic.OmegaModels.Axioms
import TauCeti.Computability.Primrec.List
import TauCeti.SecondOrderArithmetic.OmegaModels.Definability

/-!
# Computability of arithmetic coding in ω-models

Quadratic pairing on the standard numbers is primitive recursive. The bounded formulas
for binary sequence codes and sequence entries give computable tests for both relations.
These tests let us recognize the codes of finite bit strings when translating between
arithmetic sequences and lists.
-/

public section

open TauCeti.SecondOrder TauCeti.ArithmeticalHierarchy
open scoped FirstOrder TauCeti.SecondOrder TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrderArithmetic.L2

/-- Standard quadratic pairing is primitive recursive. -/
theorem primrec_pair : Primrec₂ (L2.pair (N := ℕ)) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.nat_add Primrec.nat_add)
    Primrec.fst).to₂.of_eq fun i j => (L2.pair_eq i j).symm

/-- The binary code test on the standard numbers is computable uniformly in the length. -/
theorem computablePred_isBinarySeqCode :
    ComputablePred fun p : ℕ × ℕ => IsBinarySeqCode p.1 p.2 := by
  let φ : BareFormula L2 2 0 := isBinarySeqCodeFormula (&0) (&1)
  have hφ : φ.IsSigma00 := by simp [φ]
  have hxs : Primrec fun p : ℕ × ℕ => ![p.1, p.2] :=
    Primrec.fin_cons.comp .fst (Primrec.fin_cons.comp .snd (.const ![]))
  apply isSigma_zero_empty_iff_computablePred.mp
  refine ((hφ.isSigma_zero_realize (M := stdModel) (Xs := Fin.elim0)
    (fun i => i.elim0)).preimage hxs.computableIn).of_eq fun p => ?_
  simp [φ, realize_isBinarySeqCodeFormula (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 0)]

/-- The entry relation on standard sequence codes is computable in all three arguments. -/
theorem computablePred_seqAt :
    ComputablePred fun p : ℕ × ℕ × ℕ => SeqAt p.1 p.2.1 p.2.2 := by
  let φ : BareFormula L2 3 0 := seqAtFormula (&0) (&1) (&2)
  have hφ : φ.IsSigma00 := by simp [φ]
  have hxs : Primrec fun p : ℕ × ℕ × ℕ => ![p.1, p.2.1, p.2.2] :=
    Primrec.fin_cons.comp .fst (Primrec.fin_cons.comp (Primrec.fst.comp .snd)
      (Primrec.fin_cons.comp (Primrec.snd.comp .snd) (.const ![])))
  apply isSigma_zero_empty_iff_computablePred.mp
  refine ((hφ.isSigma_zero_realize (M := stdModel) (Xs := Fin.elim0)
    (fun i => i.elim0)).preimage hxs.computableIn).of_eq fun p => ?_
  simp [φ, realize_seqAtFormula (models_basicAxioms_nat stdModel)
    (models_sigma0kInd_nat stdModel 0)]

end TauCeti.SecondOrderArithmetic.L2
