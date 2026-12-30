/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
import Mathlib.Data.Set.BoolIndicator
import TauCeti.Computability.Hierarchy.One

/-!
# 2-valued diagonally non-computable functions

A total Boolean sequence `f : ℕ → Bool` is a **2-valued diagonally non-computable function relative
to `X`** (`IsDNC2 X f`) when for every oracle program `c`, the diagonal evaluation
`Code.eval X.oracle c c.encodeCode` does not converge to `(f c.encodeCode).toNat`.

This file defines `IsDNC2` and proves that every oracle `X` admits a disjoint pair of `Σ⁰₁(X)`
diagonal fibers whose separating sets are precisely the coded sets `pathSet f` of `DNC₂(X)`
functions, that any family separating all disjoint `Σ⁰₁(X)` pairs contains `pathSet f` for some
`DNC₂(X)` function, that no `DNC₂(X)` function is computable in `X`, and that every
`P`-computable `DNC₂(X)` function yields a `P`-computable total function uniformly extending the
`0`/`1`-valued partial evaluations of all `X`-oracle programs, as well as a `P`-computable total
extension of every `Bool`-valued partial `X`-computable function.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsDNC2`: `f : ℕ → Bool` is 2-valued diagonally non-computable
  relative to `X`.

## Main results

* `TauCeti.SecondOrderArithmetic.isDNC2_iff`: unfolding characterization of `IsDNC2`.
* `TauCeti.SecondOrderArithmetic.isDNC2_iff_forall_evaln_ne`: bounded-evaluation characterization
  of `IsDNC2` against `Code.setAnswers X`.
* `TauCeti.SecondOrderArithmetic.exists_disjoint_isSigma_one_isDNC2_iff_separates`: diagonal-fiber
  separation characterization of `IsDNC2`.
* `TauCeti.SecondOrderArithmetic.exists_isDNC2_of_forall_exists_separating`: separating every
  disjoint pair of `Σ⁰₁(X)` sets in a family `Q` yields a `DNC₂(X)` function with `Q (pathSet f)`.
* `TauCeti.SecondOrderArithmetic.IsDNC2.not_computableIn`: no `DNC₂(X)` function is computable in
  `X`.
* `TauCeti.SecondOrderArithmetic.IsDNC2.exists_uniform_extension`,
  `TauCeti.SecondOrderArithmetic.IsDNC2.exists_extension`: uniform and pointwise extension of
  partial `X`-computable Boolean functions from a `DNC₂(X)` function.

## Implementation notes

The diagonal-fiber separation argument in `exists_disjoint_isSigma_one_isDNC2_iff_separates` and
the non-computability argument in `IsDNC2.not_computableIn` were extracted from the original inline
proofs of `exists_turingReducible_infinite_tree_bool_isBranch_iff_eval_ne` and
`exists_turingReducible_infinite_tree_bool_not_turingReducible_branch` in
`TauCeti/SecondOrderArithmetic/OmegaModels/KleeneTree.lean`, which now reuse them.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Proposition 2.8.14, Theorem 2.8.15, and Theorem 2.8.25.
* C. G. Jockusch, *Degrees of functions with no fixed points*, in *Logic, Methodology and
  Philosophy of Science VIII*, Stud. Logic Found. Math. 126, North-Holland, 1989, 191–201.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §VIII.2.
-/

public section

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

namespace TauCeti.SecondOrderArithmetic

/-- `f : ℕ → Bool` is a **2-valued diagonally non-computable function relative to `X`**
(`DNC₂(X)`): for every oracle program `c`, `Code.eval X.oracle c c.encodeCode` does not converge
to `(f c.encodeCode).toNat`. -/
def IsDNC2 (X : Set ℕ) (f : ℕ → Bool) : Prop :=
  ∀ c : Code, Code.eval X.oracle c c.encodeCode ≠ Part.some (f c.encodeCode).toNat

/-- Unfolding characterization of `IsDNC2`. -/
theorem isDNC2_iff {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔
      ∀ c : Code, Code.eval X.oracle c c.encodeCode ≠ Part.some (f c.encodeCode).toNat :=
  Iff.rfl

/-- `f : ℕ → Bool` is `DNC₂(X)` iff no bounded diagonal evaluation against `Code.setAnswers X`
halts with output `(f e).toNat`. -/
theorem isDNC2_iff_forall_evaln_ne {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔ ∀ k e : ℕ,
      (Code.evaln (Code.setAnswers X) k (Code.ofNatCode e) e).map Code.Halt.output ≠
        some (f e).toNat := by
  have hσ : ∀ z y, Code.setAnswers X z = some y ↔ y ∈ X.oracle z := fun _ _ => by
    simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm]
  rw [isDNC2_iff]
  constructor
  · intro hf k e hsome
    obtain ⟨d, hd, hout⟩ := Option.map_eq_some_iff.1 hsome
    have hmem : (f e).toNat ∈ Code.eval X.oracle (Code.ofNatCode e) e :=
      (Code.mem_eval_iff_exists_evaln hσ).2 ⟨k, d, hd, hout⟩
    exact hf (Code.ofNatCode e) (by rw [Code.encodeCode_ofNatCode]; exact Part.eq_some_iff.2 hmem)
  · intro hne c hc
    obtain ⟨k, d, hd, hout⟩ := (Code.mem_eval_iff_exists_evaln hσ).1 (Part.eq_some_iff.1 hc)
    refine hne k c.encodeCode ?_
    rw [Code.ofNatCode_encodeCode, hd, Option.map_some, hout]

/-- Every oracle `X` admits a disjoint pair of `Σ⁰₁(X)` sets whose separating sets are precisely
the coded sets `pathSet f` of `DNC₂(X)` functions `f : ℕ → Bool`. Extracted from
`exists_turingReducible_infinite_tree_bool_isBranch_iff_eval_ne` in
`TauCeti/SecondOrderArithmetic/OmegaModels/KleeneTree.lean`. -/
theorem exists_disjoint_isSigma_one_isDNC2_iff_separates (X : Set ℕ) :
    ∃ A B : Set ℕ, IsSigma X 1 (· ∈ A) ∧ IsSigma X 1 (· ∈ B) ∧ Disjoint A B ∧
      ∀ f : ℕ → Bool, IsDNC2 X f ↔ A ⊆ pathSet f ∧ Disjoint (pathSet f) B := by
  let d : ℕ →. ℕ := fun i => Code.eval X.oracle (Code.ofNatCode i) i
  have hev : RecursiveIn {X.oracle} d := by
    dsimp only [d]
    exact Code.ofNatCode_eq ▸ RecursiveIn.iff_nat.2 X.recursiveIn_eval_diag
  have hfiber (b : ℕ) : IsSigma X 1 (· ∈ d.preimage {b}) :=
    hev.isSigma_one_mem_preimage <|
      (isSigma_zero_iff.2 ⟨fun n => decide (n = b),
        (Primrec.eq.decide.comp Primrec.id (Primrec.const b)).computableIn,
        fun n => by simp⟩).one_of_zero
  refine ⟨d.preimage {0}, d.preimage {1}, hfiber 0, hfiber 1,
    d.disjoint_preimage_of_disjoint (by simp), fun f => ?_⟩
  have hsep :
      (d.preimage {0} ⊆ pathSet f ∧ Disjoint (pathSet f) (d.preimage {1})) ↔
        ∀ i : ℕ, d i ≠ Part.some (f i).toNat := by
    simp only [Set.subset_def, Set.disjoint_left, PFun.mem_preimage, Set.mem_singleton_iff,
      exists_eq_left, mem_pathSet_iff, ← forall_and]
    refine forall_congr' fun i => ?_
    cases hf : f i <;> simp [Part.eq_some_iff]
  refine isDNC2_iff.trans (Iff.trans ?_ hsep.symm)
  exact ⟨fun h i => by simpa [d, Code.encodeCode_ofNatCode] using h (Code.ofNatCode i),
    fun h c => by simpa [d, Code.ofNatCode_encodeCode] using h c.encodeCode⟩

/-- If every disjoint pair of `Σ⁰₁(X)` sets admits a separating set satisfying `Q`, then there
exists a `DNC₂(X)` function whose coded set `pathSet f` satisfies `Q`. -/
theorem exists_isDNC2_of_forall_exists_separating {X : Set ℕ} {Q : Set ℕ → Prop}
    (hsep : ∀ A B : Set ℕ, IsSigma X 1 (· ∈ A) → IsSigma X 1 (· ∈ B) → Disjoint A B →
      ∃ Y : Set ℕ, Q Y ∧ A ⊆ Y ∧ Disjoint Y B) :
    ∃ f : ℕ → Bool, IsDNC2 X f ∧ Q (pathSet f) := by
  obtain ⟨A, B, hA, hB, hAB, hiff⟩ := exists_disjoint_isSigma_one_isDNC2_iff_separates X
  obtain ⟨Y, hQY, hAY, hYB⟩ := hsep A B hA hB hAB
  have hpf : pathSet Y.boolIndicator = Y := by
    rw [pathSet_def]
    exact Y.preimage_boolIndicator_true
  exact ⟨Y.boolIndicator, (hiff Y.boolIndicator).2 (hpf.symm ▸ ⟨hAY, hYB⟩), hpf.symm ▸ hQY⟩

/-- No `DNC₂(X)` function is computable in `X`. Extracted from
`exists_turingReducible_infinite_tree_bool_not_turingReducible_branch` in
`TauCeti/SecondOrderArithmetic/OmegaModels/KleeneTree.lean`. -/
theorem IsDNC2.not_computableIn {X : Set ℕ} {f : ℕ → Bool} (hf : IsDNC2 X f) :
    ¬ ComputableIn {X.oracle} f := by
  intro hcomp
  have hred : TuringReducible (pathSet f).oracle X.oracle :=
    (turingReducible_pathSet_iff_computableIn f X).2 hcomp
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hred
  have hval := congrFun hc c.encodeCode
  rw [Set.oracle_apply] at hval
  have hind : (pathSet f).indicator 1 c.encodeCode = (f c.encodeCode).toNat := by
    cases hfc : f c.encodeCode <;> simp [hfc]
  rw [hind] at hval
  exact hf c hval

/-- A `P`-computable `DNC₂(X)` function yields a `P`-computable total function extending the
`0`/`1`-valued partial evaluations of all `X`-oracle programs. -/
theorem IsDNC2.exists_uniform_extension {P X : Set ℕ} {f : ℕ → Bool}
    (hf : ComputableIn {P.oracle} f) (hdnc : IsDNC2 X f) :
    ∃ g : Code × ℕ → Bool, ComputableIn {P.oracle} g ∧
      ∀ (c : Code) (n : ℕ) (b : Bool), b.toNat ∈ Code.eval X.oracle c n → g (c, n) = b := by
  refine ⟨fun p => !(f (p.1.haltingIndex p.2)),
    Primrec.not.computableIn.comp
      (hf.comp (Code.primrec₂_haltingIndex.comp Primrec.fst Primrec.snd).computableIn),
    fun c n b hb => ?_⟩
  have hne := isDNC2_iff.1 hdnc (c.fixInput n)
  rw [Code.eval_fixInput, Part.eq_some_iff.2 hb] at hne
  have henc : (c.fixInput n).encodeCode = c.haltingIndex n := by
    rw [← Code.encodeCode_eq, ← Code.ofNat_haltingIndex c n, Denumerable.encode_ofNat]
  rw [henc] at hne
  cases b <;> cases hfn : f (c.haltingIndex n) <;> simp_all

/-- A `P`-computable `DNC₂(X)` function yields a `P`-computable total extension of every
`Bool`-valued partial `X`-computable function. -/
theorem IsDNC2.exists_extension {α : Type*} [Primcodable α] {P X : Set ℕ} {f : ℕ → Bool}
    (hf : ComputableIn {P.oracle} f) (hdnc : IsDNC2 X f)
    {ψ : α →. Bool} (hψ : RecursiveIn {X.oracle} ψ) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧ ∀ a b, b ∈ ψ a → g a = b := by
  obtain ⟨h, hh, hhext⟩ := hdnc.exists_uniform_extension hf
  obtain ⟨c, hc⟩ := Code.exists_code.1 hψ
  refine ⟨fun a => h (c, Encodable.encode a),
    hh.comp ((ComputableIn.const c).pair Primrec.encode.computableIn), fun a b hb => ?_⟩
  refine hhext c (Encodable.encode a) b ?_
  have hmem : Encodable.encode b ∈ Code.eval X.oracle c (Encodable.encode a) := by
    rw [hc]
    simp [Encodable.encodek, hb]
  cases b <;> simpa using hmem

end TauCeti.SecondOrderArithmetic
