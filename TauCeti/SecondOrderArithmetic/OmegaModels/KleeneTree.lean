/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Enumeration.Relative.Code
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Inseparable
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Set.Finite.List
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Partrec.FiniteSet
import TauCeti.Computability.SingleOracle.Universal

/-!
# Separating binary trees and the relativized Kleene tree

For any oracle `X : Set ℕ` and any pair of single-oracle programs `c₀, c₁ : Code`, the
**separating tree** `separatingTree X c₀ c₁` consists of those finite binary strings `w` such
that for every `i < w.length`, if `i ∈ c₀.domStage (Code.setAnswers X) w.length` then
`w[i] = true`, and if `i ∈ c₁.domStage (Code.setAnswers X) w.length` then `w[i] = false`.
Its infinite branches are exactly the characteristic functions of sets separating the halting
domains of `c₀` and `c₁` relative to `X`, it is infinite exactly when those domains are disjoint,
and its encoded membership predicate is Turing reducible to `X`. Applied to any pair of
computably inseparable c.e. sets, this yields an infinite computable binary tree with no
computable infinite branch.

Applying this separation theorem to the two disjoint `X`-c.e. diagonal fibers
`{i | 0 ∈ φᵢ^X(i)}` and `{i | 1 ∈ φᵢ^X(i)}` produces an infinite `X`-computable binary tree
whose infinite branches are precisely the 2-valued diagonally non-computable functions relative
to `X`. For every oracle `X`, a total diagonalizing selector exists classically, so such a tree
is infinite, and none of its branches defines a set Turing reducible to `X`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.separatingTree`: the binary tree of finite approximations to
  sets separating two `X`-c.e. halting domains.

## Main results

* `TauCeti.SecondOrderArithmetic.mem_separatingTree_iff`,
  `TauCeti.SecondOrderArithmetic.isBranch_separatingTree_iff`,
  `TauCeti.SecondOrderArithmetic.infinite_separatingTree_iff`,
  `TauCeti.SecondOrderArithmetic.isSigma_zero_mem_separatingTree`,
  `TauCeti.SecondOrderArithmetic.turingReducible_image_encode_separatingTree`: exact membership,
  branch, infiniteness, and computability characterizations of `separatingTree`.
* `TauCeti.SecondOrderArithmetic.exists_infinite_binaryTree_isBranch_iff_separates_of_isSigma_one`:
  every disjoint pair of `Σ⁰₁(X)` sets is separated by the branches of an infinite `X`-computable
  binary tree.
* `exists_computable_infinite_binaryTree_no_computable_branch_of_computablyInseparable`:
  every pair of computably inseparable c.e. sets yields an infinite computable binary tree with no
  computable branch.
* `TauCeti.SecondOrderArithmetic.exists_computable_infinite_binaryTree_no_computable_branch`:
  unrelativized specialization giving an infinite computable binary tree with no computable branch.
* `TauCeti.SecondOrderArithmetic.exists_turingReducible_infinite_binaryTree_isBranch_iff_eval_ne`:
  for every oracle `X`, there is an infinite `X`-computable binary tree whose infinite branches
  are precisely the 2-valued diagonally non-computable functions relative to `X`.
* `exists_turingReducible_infinite_binaryTree_not_turingReducible_branch`:
  for every oracle `X`, there is an infinite `X`-computable binary tree with no infinite branch
  whose characteristic set is Turing reducible to `X`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Lemma I.8.8 and Theorem VIII.2.15.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Proposition 2.8.14 and Theorem 2.8.15.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

/-! ### Separating binary trees -/

/-- The binary tree of finite approximations to sets separating the halting domains of `c₀` and
`c₁` relative to `X`: at every index `i < w.length`, `w[i]` must be `true` if
`i ∈ c₀.domStage (Code.setAnswers X) w.length`, and `false` if
`i ∈ c₁.domStage (Code.setAnswers X) w.length`. -/
def separatingTree (X : Set ℕ) (c₀ c₁ : Code) : Descriptive.tree Bool :=
  ⟨{w : List Bool | ∀ (i : ℕ) (hi : i < w.length),
      (i ∈ c₀.domStage (Code.setAnswers X) w.length → w[i]'hi = true) ∧
      (i ∈ c₁.domStage (Code.setAnswers X) w.length → w[i]'hi = false)},
    fun w b hw i hi => by
      have hi' : i < (w ++ [b]).length := by simp; omega
      have hle : w.length ≤ (w ++ [b]).length := by simp
      have hget : (w ++ [b])[i]'hi' = w[i]'hi := List.getElem_append_left hi
      obtain ⟨h₀, h₁⟩ := hw i hi'
      exact ⟨fun h => hget ▸ h₀ (c₀.monotone_domStage _ hle h),
             fun h => hget ▸ h₁ (c₁.monotone_domStage _ hle h)⟩⟩

@[simp]
theorem mem_separatingTree_iff {X : Set ℕ} {c₀ c₁ : Code} {w : List Bool} :
    w ∈ separatingTree X c₀ c₁ ↔
      ∀ (i : ℕ) (hi : i < w.length),
        (i ∈ c₀.domStage (Code.setAnswers X) w.length → w[i]'hi = true) ∧
        (i ∈ c₁.domStage (Code.setAnswers X) w.length → w[i]'hi = false) :=
  Iff.rfl

private theorem exists_mem_domStage_setAnswers_iff {X : Set ℕ} {c : Code} {i : ℕ} :
    (∃ s, i ∈ c.domStage (Code.setAnswers X) s) ↔ (Code.eval X.oracle c i).Dom := by
  rw [← TauCeti.Enumeration.mem_stageLimit, Code.stageLimit_domStage_setAnswers]
  rfl

/-- An infinite binary sequence is a branch of `separatingTree X c₀ c₁` exactly when its `true`
indices contain the halting domain of `c₀` and miss the halting domain of `c₁` relative to `X`. -/
theorem isBranch_separatingTree_iff {X : Set ℕ} {c₀ c₁ : Code} {f : ℕ → Bool} :
    Descriptive.Tree.IsBranch (separatingTree X c₀ c₁) f ↔
      (∀ i, (Code.eval X.oracle c₀ i).Dom → f i = true) ∧
      (∀ i, (Code.eval X.oracle c₁ i).Dom → f i = false) := by
  rw [Descriptive.Tree.isBranch_iff]
  constructor
  · intro hbr
    have hdir : ∀ (c : Code) (b : Bool),
        (∀ (m i : ℕ) (hi : i < (Descriptive.Tree.initialSegment f m).length),
          i ∈ c.domStage (Code.setAnswers X) (Descriptive.Tree.initialSegment f m).length →
            (Descriptive.Tree.initialSegment f m)[i]'hi = b) →
        ∀ i, (Code.eval X.oracle c i).Dom → f i = b := by
      intro c b h i hdom
      obtain ⟨s, hs⟩ := exists_mem_domStage_setAnswers_iff.2 hdom
      have hlt : i < s := Finset.mem_range.1 (c.domStage_subset_range _ _ hs)
      have hi : i < (Descriptive.Tree.initialSegment f s).length := by simpa using hlt
      have hs' : i ∈ c.domStage (Code.setAnswers X)
          (Descriptive.Tree.initialSegment f s).length := by simpa using hs
      simpa [Descriptive.Tree.initialSegment_def] using h s i hi hs'
    exact ⟨hdir c₀ true fun m i hi => (hbr m i hi).1,
           hdir c₁ false fun m i hi => (hbr m i hi).2⟩
  · rintro ⟨h₀, h₁⟩ m i hi
    have hget : (Descriptive.Tree.initialSegment f m)[i]'hi = f i := by
      simp [Descriptive.Tree.initialSegment_def]
    exact ⟨fun hs => hget ▸ h₀ i (exists_mem_domStage_setAnswers_iff.1 ⟨_, hs⟩),
           fun hs => hget ▸ h₁ i (exists_mem_domStage_setAnswers_iff.1 ⟨_, hs⟩)⟩

/-- `separatingTree X c₀ c₁` is infinite exactly when the halting domains of `c₀` and `c₁`
relative to `X` are disjoint. -/
theorem infinite_separatingTree_iff {X : Set ℕ} {c₀ c₁ : Code} :
    (separatingTree X c₀ c₁ : Set (List Bool)).Infinite ↔
      Disjoint {i | (Code.eval X.oracle c₀ i).Dom} {i | (Code.eval X.oracle c₁ i).Dom} := by
  classical
  constructor
  · intro hinf
    refine Set.disjoint_left.2 fun i h₀ h₁ => ?_
    obtain ⟨s₀, hs₀⟩ := exists_mem_domStage_setAnswers_iff.2 h₀
    obtain ⟨s₁, hs₁⟩ := exists_mem_domStage_setAnswers_iff.2 h₁
    have hlt₀ : i < s₀ := Finset.mem_range.1 (c₀.domStage_subset_range _ _ hs₀)
    set m := max s₀ s₁
    refine hinf ((List.finite_length_lt Bool m).subset fun w hw => ?_)
    by_contra hlen
    have hm : m ≤ w.length := Nat.le_of_not_lt hlen
    have hi : i < w.length := by
      have : s₀ ≤ w.length := (le_max_left s₀ s₁).trans hm
      omega
    have ⟨ht, hf⟩ := hw i hi
    have h₀' := ht (c₀.monotone_domStage _ ((le_max_left s₀ s₁).trans hm) hs₀)
    have h₁' := hf (c₁.monotone_domStage _ ((le_max_right s₀ s₁).trans hm) hs₁)
    exact Bool.false_ne_true (h₁'.symm.trans h₀')
  · intro hdisj
    let f : ℕ → Bool := fun i => decide (Code.eval X.oracle c₀ i).Dom
    have hbr : Descriptive.Tree.IsBranch (separatingTree X c₀ c₁) f := by
      refine isBranch_separatingTree_iff.2 ⟨fun i hi => by simp [f, hi], fun i hi => ?_⟩
      simp only [f, decide_eq_false_iff_not]
      exact Set.disjoint_right.1 hdisj hi
    exact hbr.infinite

/-- Membership in `separatingTree X c₀ c₁` is `Σ⁰₀(X)`. -/
theorem isSigma_zero_mem_separatingTree (X : Set ℕ) (c₀ c₁ : Code) :
    IsSigma X 0 (fun w : List Bool => w ∈ (separatingTree X c₀ c₁ : Set (List Bool))) := by
  have hmem : ∀ c : Code, ComputableIn {X.oracle} fun p : List Bool × ℕ =>
      decide (p.2 ∈ c.domStage (Code.setAnswers X) p.1.length) := fun c =>
    computableIn_mem_of_computableIn_equivBitIndices
      (A := fun w : List Bool => c.domStage (Code.setAnswers X) w.length)
      ((Code.computableIn_domStage_setAnswers X).comp
        ((ComputableIn.const c).pair Primrec.list_length.computableIn))
  have hbit : ComputableIn {X.oracle} fun p : List Bool × ℕ => p.1[p.2]?.getD false :=
    (Primrec.option_getD.comp Primrec.id (Primrec.const false)).computableIn.comp <|
      Primrec.list_getElem?.computableIn.comp (ComputableIn.fst.pair ComputableIn.snd)
  let mat : List Bool × ℕ → Bool := fun p =>
    (!decide (p.2 ∈ c₀.domStage (Code.setAnswers X) p.1.length) || p.1[p.2]?.getD false) &&
    (!decide (p.2 ∈ c₁.domStage (Code.setAnswers X) p.1.length) || !(p.1[p.2]?.getD false))
  have hmat : ComputableIn {X.oracle} mat :=
    Primrec.and.computableIn.comp <|
      (Primrec.or.computableIn.comp ((Primrec.not.computableIn.comp (hmem c₀)).pair hbit)).pair
        (Primrec.or.computableIn.comp
          ((Primrec.not.computableIn.comp (hmem c₁)).pair (Primrec.not.computableIn.comp hbit)))
  have hsig : IsSigma X 0 fun p : List Bool × ℕ => mat p = true :=
    isSigma_zero_iff.2 ⟨mat, hmat, fun _ => Iff.rfl⟩
  refine (hsig.forall_lt Primrec.list_length.computableIn).of_eq fun w => ?_
  simp only [SetLike.mem_coe, mem_separatingTree_iff]
  refine forall₂_congr fun i hi => ?_
  simp only [mat, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.getElem?_eq_getElem hi, Option.getD_some]
  by_cases h₀ : i ∈ c₀.domStage (Code.setAnswers X) w.length <;>
    by_cases h₁ : i ∈ c₁.domStage (Code.setAnswers X) w.length <;>
    cases hw : w[i]'hi <;> simp [h₀, h₁]

/-- The encoded membership predicate of `separatingTree X c₀ c₁` is Turing reducible to `X`. -/
theorem turingReducible_image_encode_separatingTree (X : Set ℕ) (c₀ c₁ : Code) :
    TuringReducible (Encodable.encode '' (separatingTree X c₀ c₁ : Set (List Bool))).oracle
      X.oracle :=
  isSigma_zero_mem_iff_turingReducible_image_encode.1 (isSigma_zero_mem_separatingTree X c₀ c₁)

/-- Any disjoint pair of `Σ⁰₁(X)` sets is separated by the infinite branches of an infinite
`X`-computable binary tree. -/
theorem exists_infinite_binaryTree_isBranch_iff_separates_of_isSigma_one {X A B : Set ℕ}
    (hA : IsSigma X 1 (· ∈ A)) (hB : IsSigma X 1 (· ∈ B)) (hAB : Disjoint A B) :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ↔
        A ⊆ {n | f n = true} ∧ Disjoint {n | f n = true} B := by
  obtain ⟨c₀, hc₀⟩ := isSigma_one_iff_exists_code.1 hA
  obtain ⟨c₁, hc₁⟩ := isSigma_one_iff_exists_code.1 hB
  refine ⟨separatingTree X c₀ c₁, ?_, turingReducible_image_encode_separatingTree X c₀ c₁, ?_⟩
  · refine infinite_separatingTree_iff.2 ?_
    have hAeq : {i | (Code.eval X.oracle c₀ i).Dom} = A := Set.ext fun i => (hc₀ i).symm
    have hBeq : {i | (Code.eval X.oracle c₁ i).Dom} = B := Set.ext fun i => (hc₁ i).symm
    rwa [hAeq, hBeq]
  · intro f
    rw [isBranch_separatingTree_iff]
    constructor
    · rintro ⟨h₀, h₁⟩
      exact ⟨fun i hi => h₀ i ((hc₀ i).1 hi),
             Set.disjoint_left.2 fun i hf hb => by
               have := h₁ i ((hc₁ i).1 hb)
               simp only [Set.mem_ofPred_eq] at hf
               exact Bool.false_ne_true (this.symm.trans hf)⟩
    · rintro ⟨h₀, h₁⟩
      refine ⟨fun i hi => h₀ ((hc₀ i).2 hi), fun i hi => ?_⟩
      cases hf : f i
      · rfl
      · exact False.elim (Set.disjoint_left.1 h₁ hf ((hc₁ i).2 hi))

/-- Any pair of computably inseparable c.e. sets yields an infinite computable binary tree with no
computable infinite branch. -/
theorem exists_computable_infinite_binaryTree_no_computable_branch_of_computablyInseparable
    {A B : Set ℕ} (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hAB : A.ComputablyInseparable B) :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      ComputablePred (· ∈ Encodable.encode '' (T : Set (List Bool))) ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f → ¬ ComputablePred (fun n => f n = true) := by
  obtain ⟨T, hinf, hred, hbr⟩ := exists_infinite_binaryTree_isBranch_iff_separates_of_isSigma_one
    (isSigma_one_empty_iff_rePred.2 hA) (isSigma_one_empty_iff_rePred.2 hB) hAB.disjoint
  refine ⟨T, hinf, (Set.turingReducible_empty_iff _).1 hred, fun f hf hcomp => ?_⟩
  obtain ⟨hsub, hdisj⟩ := (hbr f).1 hf
  obtain ⟨x, hxF, hxB⟩ := hAB.inter_nonempty {n | f n = true} hcomp hsub
  exact Set.disjoint_left.1 hdisj hxF hxB

/-- **Kleene tree** (unrelativized): there exists an infinite computable binary tree with no
computable infinite branch. -/
theorem exists_computable_infinite_binaryTree_no_computable_branch :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      ComputablePred (· ∈ Encodable.encode '' (T : Set (List Bool))) ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f → ¬ ComputablePred (fun n => f n = true) :=
  let ⟨_, _, hA, hB, hAB⟩ := exists_computablyInseparable_rePred
  exists_computable_infinite_binaryTree_no_computable_branch_of_computablyInseparable hA hB hAB

/-! ### Relativized Kleene trees -/

/-- For every oracle `X`, there exists an infinite `X`-computable binary tree whose infinite
branches are precisely the 2-valued diagonally non-computable functions relative to `X`. -/
theorem exists_turingReducible_infinite_binaryTree_isBranch_iff_eval_ne (X : Set ℕ) :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ↔
        ∀ c : Code, Code.eval X.oracle c c.encodeCode ≠ Part.some (f c.encodeCode).toNat := by
  have hev : RecursiveIn {X.oracle} fun i : ℕ => Code.eval X.oracle (Code.ofNatCode i) i := by
    rw [X.oracle_eq_indicator]
    exact (Code.recursiveIn₂_eval (X.indicator 1)).comp
      ((Code.ofNatCode_eq ▸ Primrec.ofNat Code).pair Primrec.id).computableIn
  have hfiber (b : ℕ) :
      IsSigma X 1 (· ∈ {i : ℕ | b ∈ Code.eval X.oracle (Code.ofNatCode i) i}) := by
    have hb : IsSigma X 1 (· ∈ ({b} : Set ℕ)) :=
      (isSigma_zero_iff.2 ⟨fun n => decide (n = b),
        (Primrec.eq.decide.comp Primrec.id (Primrec.const b)).computableIn,
        fun n => by simp⟩).one_of_zero
    exact (hev.isSigma_one_mem_preimage hb).of_eq fun i =>
      ⟨fun ⟨_, hy, h⟩ => hy ▸ h, fun h => ⟨b, rfl, h⟩⟩
  have hdisj : Disjoint {i : ℕ | 0 ∈ Code.eval X.oracle (Code.ofNatCode i) i}
      {i : ℕ | 1 ∈ Code.eval X.oracle (Code.ofNatCode i) i} :=
    Set.disjoint_left.2 fun i h0 h1 => absurd (Part.mem_unique h0 h1) (by decide)
  obtain ⟨T, hinf, hred, hbr⟩ := exists_infinite_binaryTree_isBranch_iff_separates_of_isSigma_one
    (hfiber 0) (hfiber 1) hdisj
  refine ⟨T, hinf, hred, fun f => (hbr f).trans ?_⟩
  have hsep :
      ({i : ℕ | 0 ∈ Code.eval X.oracle (Code.ofNatCode i) i} ⊆ {n | f n = true} ∧
        Disjoint {n | f n = true} {i : ℕ | 1 ∈ Code.eval X.oracle (Code.ofNatCode i) i}) ↔
        ∀ i : ℕ, Code.eval X.oracle (Code.ofNatCode i) i ≠ Part.some (f i).toNat := by
    simp only [Set.subset_def, Set.disjoint_left, Set.mem_ofPred_eq, ← forall_and]
    refine forall_congr' fun i => ?_
    cases hf : f i <;> simp [Part.eq_some_iff]
  refine hsep.trans ⟨fun h c => ?_, fun h i => ?_⟩
  · simpa [Code.ofNatCode_encodeCode] using h c.encodeCode
  · simpa [Code.encodeCode_ofNatCode] using h (Code.ofNatCode i)

/-- **Relativized Kleene tree**: for every oracle `X`, there exists an infinite `X`-computable
binary tree with no infinite branch whose characteristic set is Turing reducible to `X`. -/
theorem exists_turingReducible_infinite_binaryTree_not_turingReducible_branch (X : Set ℕ) :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f →
        ¬ TuringReducible ({n | f n = true} : Set ℕ).oracle X.oracle := by
  obtain ⟨T, hinf, hred, hbr⟩ :=
    exists_turingReducible_infinite_binaryTree_isBranch_iff_eval_ne X
  refine ⟨T, hinf, hred, fun f hf hfreduce => ?_⟩
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hfreduce
  have hval := congrFun hc c.encodeCode
  rw [Set.oracle_apply] at hval
  have hind : ({n | f n = true} : Set ℕ).indicator 1 c.encodeCode = (f c.encodeCode).toNat := by
    cases hfc : f c.encodeCode <;> simp [hfc]
  rw [hind] at hval
  exact (hbr f).1 hf c hval

end TauCeti.SecondOrderArithmetic
