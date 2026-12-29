/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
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

/-- Every oracle `X` admits a disjoint pair of `Σ⁰₁(X)` sets whose separating sets are precisely
the coded sets `pathSet f` of `DNC₂(X)` functions `f : ℕ → Bool`. Extracted from
`exists_turingReducible_infinite_tree_bool_isBranch_iff_eval_ne` in
`TauCeti/SecondOrderArithmetic/OmegaModels/KleeneTree.lean`. -/
theorem exists_disjoint_isSigma_one_isDNC2_iff_separates (X : Set ℕ) :
    ∃ A B : Set ℕ, IsSigma X 1 (· ∈ A) ∧ IsSigma X 1 (· ∈ B) ∧ Disjoint A B ∧
      ∀ f : ℕ → Bool, IsDNC2 X f ↔ A ⊆ pathSet f ∧ Disjoint (pathSet f) B := by
  have hev : RecursiveIn {X.oracle} fun i : ℕ => Code.eval X.oracle (Code.ofNatCode i) i :=
    Code.ofNatCode_eq ▸ RecursiveIn.iff_nat.2 X.recursiveIn_eval_diag
  have hfiber (b : ℕ) :
      IsSigma X 1 (· ∈ {i : ℕ | b ∈ Code.eval X.oracle (Code.ofNatCode i) i}) := by
    have hb : IsSigma X 1 (· ∈ ({b} : Set ℕ)) :=
      (isSigma_zero_iff.2 ⟨fun n => decide (n = b),
        (Primrec.eq.decide.comp Primrec.id (Primrec.const b)).computableIn,
        fun n => by simp⟩).one_of_zero
    exact (hev.isSigma_one_mem_preimage hb).of_eq fun i =>
      ⟨fun ⟨_, hy, h⟩ => hy ▸ h, fun h => ⟨b, rfl, h⟩⟩
  refine ⟨{i | 0 ∈ Code.eval X.oracle (Code.ofNatCode i) i},
    {i | 1 ∈ Code.eval X.oracle (Code.ofNatCode i) i}, hfiber 0, hfiber 1,
    Set.disjoint_left.2 fun _ h0 h1 => absurd (Part.mem_unique h0 h1) (by decide), fun f => ?_⟩
  have hsep :
      ({i : ℕ | 0 ∈ Code.eval X.oracle (Code.ofNatCode i) i} ⊆ pathSet f ∧
        Disjoint (pathSet f) {i : ℕ | 1 ∈ Code.eval X.oracle (Code.ofNatCode i) i}) ↔
        ∀ i : ℕ, Code.eval X.oracle (Code.ofNatCode i) i ≠ Part.some (f i).toNat := by
    simp only [Set.subset_def, Set.disjoint_left, mem_pathSet_iff, Set.mem_ofPred_eq, ← forall_and]
    refine forall_congr' fun i => ?_
    cases hf : f i <;> simp [Part.eq_some_iff]
  refine isDNC2_iff.trans (Iff.trans ?_ hsep.symm)
  exact ⟨fun h i => by simpa [Code.encodeCode_ofNatCode] using h (Code.ofNatCode i),
    fun h c => by simpa [Code.ofNatCode_encodeCode] using h c.encodeCode⟩

/-- If every disjoint pair of `Σ⁰₁(X)` sets admits a separating set satisfying `Q`, then there
exists a `DNC₂(X)` function whose coded set `pathSet f` satisfies `Q`. -/
theorem exists_isDNC2_of_forall_exists_separating {X : Set ℕ} {Q : Set ℕ → Prop}
    (hsep : ∀ A B : Set ℕ, IsSigma X 1 (· ∈ A) → IsSigma X 1 (· ∈ B) → Disjoint A B →
      ∃ Y : Set ℕ, Q Y ∧ A ⊆ Y ∧ Disjoint Y B) :
    ∃ f : ℕ → Bool, IsDNC2 X f ∧ Q (pathSet f) := by
  obtain ⟨A, B, hA, hB, hAB, hiff⟩ := exists_disjoint_isSigma_one_isDNC2_iff_separates X
  obtain ⟨Y, hQY, hAY, hYB⟩ := hsep A B hA hB hAB
  classical
  let f : ℕ → Bool := fun n => decide (n ∈ Y)
  have hpf : pathSet f = Y := Set.ext fun n => by simp [f, mem_pathSet_iff]
  exact ⟨f, (hiff f).2 (hpf.symm ▸ ⟨hAY, hYB⟩), hpf.symm ▸ hQY⟩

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
