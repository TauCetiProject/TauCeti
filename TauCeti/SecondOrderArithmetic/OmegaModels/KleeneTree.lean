/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Inseparable
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Set.Finite.List
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.Relative

/-!
# Separating binary trees and the relativized Kleene tree

For any oracle `X : Set ℕ` and any pair of single-oracle programs `c₀, c₁ : Code`, the
**separating tree** `separatingTree X c₀ c₁` consists of those finite binary strings `w` such
that for every `i < w.length`, if `c₀` halts on `i` within fuel `w.length` against `X` then
`w[i] = true`, and if `c₁` halts on `i` within fuel `w.length` against `X` then `w[i] = false`.
Its infinite branches are exactly the characteristic functions of sets separating the halting
domains of `c₀` and `c₁` relative to `X`, it is infinite exactly when those domains are disjoint,
and its encoded membership predicate is Turing reducible to `X`. Applied to any pair of
computably inseparable c.e. sets, this yields an infinite computable binary tree with no
computable infinite branch.

The canonical **relativized Kleene tree** `kleeneTree X` consists of those finite binary strings
`w` such that for every `i < w.length`, if the `i`-th single-oracle program halts on input `i`
within fuel `w.length` against `X`, its output disagrees with `(w[i]).toNat`. Its infinite
branches are precisely the 2-valued diagonally non-computable functions relative to `X`. For every
oracle `X`, a total diagonalizing selector exists classically, so `kleeneTree X` is infinite; its
encoded membership predicate is `X`-computable; and none of its branches is `X`-computable.

## Main definitions

* `TauCeti.SecondOrderArithmetic.separatingTree`: the binary tree of finite approximations to
  sets separating two `X`-c.e. halting domains.
* `TauCeti.SecondOrderArithmetic.kleeneTree`: the canonical relativized Kleene binary tree whose
  branches are the 2-valued diagonally non-computable functions relative to `X`.

## Main results

* `TauCeti.SecondOrderArithmetic.isBranch_separatingTree_iff`,
  `TauCeti.SecondOrderArithmetic.infinite_separatingTree_iff`,
  `TauCeti.SecondOrderArithmetic.isSigma_zero_mem_separatingTree`,
  `TauCeti.SecondOrderArithmetic.turingReducible_encode_separatingTree`: exact branch,
  infiniteness, and computability characterizations of `separatingTree`.
* `TauCeti.SecondOrderArithmetic.exists_separatingTree_of_isSigma_one`: every disjoint pair of
  `Σ⁰₁(X)` sets is separated by the branches of an infinite `X`-computable binary tree.
* `exists_computable_binaryTree_no_computable_path_of_computablyInseparable`:
  every pair of computably inseparable c.e. sets yields an infinite computable binary tree with no
  computable branch.
* `TauCeti.SecondOrderArithmetic.isBranch_kleeneTree_iff`,
  `TauCeti.SecondOrderArithmetic.infinite_kleeneTree`,
  `TauCeti.SecondOrderArithmetic.isSigma_zero_mem_kleeneTree`,
  `TauCeti.SecondOrderArithmetic.turingReducible_encode_kleeneTree`,
  `TauCeti.SecondOrderArithmetic.not_turingReducible_of_isBranch_kleeneTree`,
  `TauCeti.SecondOrderArithmetic.not_computableIn_of_isBranch_kleeneTree`: characterizations of
  `kleeneTree X`.
* `TauCeti.SecondOrderArithmetic.exists_infinite_binaryTree_no_computable_path`: for every oracle
  `X`, there is an infinite `X`-computable binary tree with no `X`-computable infinite branch.
* `TauCeti.SecondOrderArithmetic.exists_computable_infinite_binaryTree_no_computable_path`:
  unrelativized specialization giving an infinite computable binary tree with no computable branch.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Lemma I.8.8 and Theorem VIII.2.15.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Proposition 2.8.14 and Theorem 2.8.15.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

private theorem evaln_setAnswers_isSome_mono {X : Set ℕ} {k₁ k₂ : ℕ} {c : Code} {i : ℕ}
    (hk : k₁ ≤ k₂) (h : (Code.evaln (Code.setAnswers X) k₁ c i).isSome) :
    (Code.evaln (Code.setAnswers X) k₂ c i).isSome := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
  rw [Code.evaln_mono hk hd]
  rfl

private theorem computableIn_evaln_setAnswers (X : Set ℕ) :
    ComputableIn {X.oracle} fun p : ℕ × Code × ℕ =>
      Code.evaln (Code.setAnswers X) p.1 p.2.1 p.2.2 := by
  have hσ : ComputableIn₂ {X.oracle} fun (_ : Unit) z => X.indicator 1 z :=
    X.computableIn_indicator.comp ComputableIn.snd
  have hev := Code.computableIn_evaln hσ
  have hcomp := hev.comp ((ComputableIn.const ()).pair ComputableIn.id)
  refine RecursiveIn.of_eq hcomp fun p => ?_
  have hfun : (fun z => some (X.indicator 1 z)) = Code.setAnswers X :=
    funext fun z => (Code.setAnswers_apply X z).symm
  simp only [hfun, id_eq]

private theorem setAnswers_iff_mem_oracle {X : Set ℕ} (z y : ℕ) :
    Code.setAnswers X z = some y ↔ y ∈ X.oracle z := by
  rw [Code.setAnswers_apply, Set.oracle_apply, Option.some.injEq, Part.mem_some_iff, eq_comm]

/-! ### Separating binary trees -/

/-- The binary tree of finite approximations to sets separating the halting domains of `c₀` and
`c₁` relative to `X`: at every index `i < w.length`, `w[i]` must be `true` if `c₀` halts on `i`
within fuel `w.length`, and `false` if `c₁` halts on `i` within fuel `w.length`. -/
def separatingTree (X : Set ℕ) (c₀ c₁ : Code) : Descriptive.tree Bool :=
  ⟨{w : List Bool | ∀ (i : ℕ) (hi : i < w.length),
      ((Code.evaln (Code.setAnswers X) w.length c₀ i).isSome → w[i]'hi = true) ∧
      ((Code.evaln (Code.setAnswers X) w.length c₁ i).isSome → w[i]'hi = false)},
    fun w b hw i hi => by
      have hi' : i < (w ++ [b]).length := by simp; omega
      have hle : w.length ≤ (w ++ [b]).length := by simp
      have hget : (w ++ [b])[i]'hi' = w[i]'hi := List.getElem_append_left hi
      obtain ⟨h₀, h₁⟩ := hw i hi'
      exact ⟨fun h => hget ▸ h₀ (evaln_setAnswers_isSome_mono hle h),
             fun h => hget ▸ h₁ (evaln_setAnswers_isSome_mono hle h)⟩⟩

@[simp]
theorem mem_separatingTree_iff {X : Set ℕ} {c₀ c₁ : Code} {w : List Bool} :
    w ∈ separatingTree X c₀ c₁ ↔
      ∀ (i : ℕ) (hi : i < w.length),
        ((Code.evaln (Code.setAnswers X) w.length c₀ i).isSome → w[i]'hi = true) ∧
        ((Code.evaln (Code.setAnswers X) w.length c₁ i).isSome → w[i]'hi = false) :=
  Iff.rfl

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
          (Code.evaln (Code.setAnswers X) (Descriptive.Tree.initialSegment f m).length c i).isSome →
            (Descriptive.Tree.initialSegment f m)[i]'hi = b) →
        ∀ i, (Code.eval X.oracle c i).Dom → f i = b := by
      intro c b h i hdom
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
      obtain ⟨k, d, hd, -⟩ := (Code.mem_eval_iff_exists_evaln setAnswers_iff_mem_oracle).1 hy
      set m := max k (i + 1)
      have hi : i < (Descriptive.Tree.initialSegment f m).length := by simp [m]
      have hs : (Code.evaln (Code.setAnswers X)
          (Descriptive.Tree.initialSegment f m).length c i).isSome := by
        rw [Descriptive.Tree.length_initialSegment,
          Code.evaln_mono (le_max_left k (i + 1)) hd]
        rfl
      have hres := h m i hi hs
      simpa [Descriptive.Tree.initialSegment_def] using hres
    exact ⟨hdir c₀ true fun m i hi => (hbr m i hi).1,
           hdir c₁ false fun m i hi => (hbr m i hi).2⟩
  · rintro ⟨h₀, h₁⟩ m i hi
    have hdom_of_isSome : ∀ c, (Code.evaln (Code.setAnswers X)
        (Descriptive.Tree.initialSegment f m).length c i).isSome →
        (Code.eval X.oracle c i).Dom := by
      intro c hs
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
      exact Part.dom_iff_mem.2 ⟨d.output, Code.evaln_sound hd fun z _ y hy =>
        (setAnswers_iff_mem_oracle z y).1 hy⟩
    have hget : (Descriptive.Tree.initialSegment f m)[i]'hi = f i := by
      simp [Descriptive.Tree.initialSegment_def]
    exact ⟨fun hs => hget ▸ h₀ i (hdom_of_isSome c₀ hs),
           fun hs => hget ▸ h₁ i (hdom_of_isSome c₁ hs)⟩

/-- `separatingTree X c₀ c₁` is infinite exactly when the halting domains of `c₀` and `c₁`
relative to `X` are disjoint. -/
theorem infinite_separatingTree_iff {X : Set ℕ} {c₀ c₁ : Code} :
    (separatingTree X c₀ c₁ : Set (List Bool)).Infinite ↔
      Disjoint {i | (Code.eval X.oracle c₀ i).Dom} {i | (Code.eval X.oracle c₁ i).Dom} := by
  classical
  constructor
  · intro hinf
    refine Set.disjoint_left.2 fun i h₀ h₁ => ?_
    obtain ⟨y₀, hy₀⟩ := Part.dom_iff_mem.1 h₀
    obtain ⟨y₁, hy₁⟩ := Part.dom_iff_mem.1 h₁
    obtain ⟨k₀, d₀, hd₀, -⟩ := (Code.mem_eval_iff_exists_evaln setAnswers_iff_mem_oracle).1 hy₀
    obtain ⟨k₁, d₁, hd₁, -⟩ := (Code.mem_eval_iff_exists_evaln setAnswers_iff_mem_oracle).1 hy₁
    set m := max (max k₀ k₁) (i + 1)
    refine hinf ((List.finite_length_lt Bool m).subset fun w hw => ?_)
    by_contra hlen
    have hm : m ≤ w.length := Nat.le_of_not_lt hlen
    have hi : i < w.length := by omega
    have hs₀ : (Code.evaln (Code.setAnswers X) w.length c₀ i).isSome := by
      rw [Code.evaln_mono (le_trans (le_trans (le_max_left k₀ k₁) (le_max_left _ _)) hm) hd₀]
      rfl
    have hs₁ : (Code.evaln (Code.setAnswers X) w.length c₁ i).isSome := by
      rw [Code.evaln_mono (le_trans (le_trans (le_max_right k₀ k₁) (le_max_left _ _)) hm) hd₁]
      rfl
    have ⟨ht, hf⟩ := hw i hi
    have := (ht hs₀).symm.trans (hf hs₁)
    cases this
  · intro hdisj
    let f : ℕ → Bool := fun i => decide (Code.eval X.oracle c₀ i).Dom
    have hbr : Descriptive.Tree.IsBranch (separatingTree X c₀ c₁) f := by
      refine isBranch_separatingTree_iff.2 ⟨fun i hi => by simp [f, hi], fun i hi => ?_⟩
      simp only [f, decide_eq_false_iff_not]
      exact Set.disjoint_right.1 hdisj hi
    exact Set.infinite_of_injective_forall_mem
      (f := Descriptive.Tree.initialSegment f)
      (fun m n h => by
        simpa using congrArg List.length h)
      (Descriptive.Tree.isBranch_iff.1 hbr)

/-- Membership in `separatingTree X c₀ c₁` is `Σ⁰₀(X)`. -/
theorem isSigma_zero_mem_separatingTree (X : Set ℕ) (c₀ c₁ : Code) :
    IsSigma X 0 (fun w : List Bool => w ∈ (separatingTree X c₀ c₁ : Set (List Bool))) := by
  have hev : ∀ c : Code, ComputableIn {X.oracle} fun p : List Bool × ℕ =>
      (Code.evaln (Code.setAnswers X) p.1.length c p.2).isSome := fun c =>
    Primrec.option_isSome.computableIn.comp <|
      (computableIn_evaln_setAnswers X).comp <|
        (Primrec.list_length.computableIn.comp ComputableIn.fst).pair
          ((ComputableIn.const c).pair ComputableIn.snd)
  have hbit : ComputableIn {X.oracle} fun p : List Bool × ℕ => p.1[p.2]?.getD false :=
    (Primrec.option_getD.comp Primrec.id (Primrec.const false)).computableIn.comp <|
      Primrec.list_getElem?.computableIn.comp (ComputableIn.fst.pair ComputableIn.snd)
  let mat : List Bool × ℕ → Bool := fun p =>
    (!(Code.evaln (Code.setAnswers X) p.1.length c₀ p.2).isSome || p.1[p.2]?.getD false) &&
    (!(Code.evaln (Code.setAnswers X) p.1.length c₁ p.2).isSome || !(p.1[p.2]?.getD false))
  have hmat : ComputableIn {X.oracle} mat :=
    Primrec.and.computableIn.comp <|
      (Primrec.or.computableIn.comp ((Primrec.not.computableIn.comp (hev c₀)).pair hbit)).pair
        (Primrec.or.computableIn.comp
          ((Primrec.not.computableIn.comp (hev c₁)).pair (Primrec.not.computableIn.comp hbit)))
  have hsig : IsSigma X 0 fun p : List Bool × ℕ => mat p = true :=
    isSigma_zero_iff.2 ⟨mat, hmat, fun _ => Iff.rfl⟩
  refine (hsig.forall_lt Primrec.list_length.computableIn).of_eq fun w => ?_
  simp only [SetLike.mem_coe, mem_separatingTree_iff]
  refine forall₂_congr fun i hi => ?_
  simp only [mat, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.getElem?_eq_getElem hi, Option.getD_some]
  cases h₀ : (Code.evaln (Code.setAnswers X) w.length c₀ i).isSome <;>
    cases h₁ : (Code.evaln (Code.setAnswers X) w.length c₁ i).isSome <;>
    cases hw : w[i]'hi <;> simp

/-- The encoded membership predicate of `separatingTree X c₀ c₁` is Turing reducible to `X`. -/
theorem turingReducible_encode_separatingTree (X : Set ℕ) (c₀ c₁ : Code) :
    TuringReducible (Encodable.encode '' (separatingTree X c₀ c₁ : Set (List Bool))).oracle
      X.oracle :=
  isSigma_zero_mem_iff_turingReducible_encode.1 (isSigma_zero_mem_separatingTree X c₀ c₁)

/-- Any disjoint pair of `Σ⁰₁(X)` sets is separated by the infinite branches of an infinite
`X`-computable binary tree. -/
theorem exists_separatingTree_of_isSigma_one {X A B : Set ℕ}
    (hA : IsSigma X 1 (· ∈ A)) (hB : IsSigma X 1 (· ∈ B)) (hAB : Disjoint A B) :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ↔
        A ⊆ {n | f n = true} ∧ Disjoint {n | f n = true} B := by
  obtain ⟨c₀, hc₀⟩ := isSigma_one_iff_exists_code.1 hA
  obtain ⟨c₁, hc₁⟩ := isSigma_one_iff_exists_code.1 hB
  refine ⟨separatingTree X c₀ c₁, ?_, turingReducible_encode_separatingTree X c₀ c₁, ?_⟩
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
theorem exists_computable_binaryTree_no_computable_path_of_computablyInseparable {A B : Set ℕ}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hAB : A.ComputablyInseparable B) :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      ComputablePred (· ∈ Encodable.encode '' (T : Set (List Bool))) ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f → ¬ ComputablePred (fun n => f n = true) := by
  obtain ⟨T, hinf, hred, hbr⟩ := exists_separatingTree_of_isSigma_one
    (isSigma_one_empty_iff_rePred.2 hA) (isSigma_one_empty_iff_rePred.2 hB) hAB.disjoint
  refine ⟨T, hinf, (Set.turingReducible_empty_iff _).1 hred, fun f hf hcomp => ?_⟩
  obtain ⟨hsub, hdisj⟩ := (hbr f).1 hf
  obtain ⟨x, hxF, hxB⟩ := hAB.inter_nonempty {n | f n = true} hcomp hsub
  exact Set.disjoint_left.1 hdisj hxF hxB

/-! ### The canonical relativized Kleene tree -/

/-- The canonical **relativized Kleene tree** over `X : Set ℕ`: a finite binary string `w` lies in
`kleeneTree X` when for every `i < w.length`, if the `i`-th single-oracle program halts on input
`i` within fuel `w.length` against `X`, then its output differs from `(w[i]).toNat`. -/
def kleeneTree (X : Set ℕ) : Descriptive.tree Bool :=
  ⟨{w : List Bool | ∀ (i : ℕ) (hi : i < w.length) (d : Code.Halt),
      Code.evaln (Code.setAnswers X) w.length (Code.ofNatCode i) i = some d →
        d.output ≠ (w[i]'hi).toNat},
    fun w b hw i hi d hd => by
      have hi' : i < (w ++ [b]).length := by simp; omega
      have hle : w.length ≤ (w ++ [b]).length := by simp
      have hget : (w ++ [b])[i]'hi' = w[i]'hi := List.getElem_append_left hi
      exact hget ▸ hw i hi' d (Code.evaln_mono hle hd)⟩

@[simp]
theorem mem_kleeneTree_iff {X : Set ℕ} {w : List Bool} :
    w ∈ kleeneTree X ↔
      ∀ (i : ℕ) (hi : i < w.length) (d : Code.Halt),
        Code.evaln (Code.setAnswers X) w.length (Code.ofNatCode i) i = some d →
          d.output ≠ (w[i]'hi).toNat :=
  Iff.rfl

/-- An infinite binary sequence is a branch of `kleeneTree X` exactly when it is a 2-valued
diagonally non-computable function relative to `X`. -/
theorem isBranch_kleeneTree_iff {X : Set ℕ} {f : ℕ → Bool} :
    Descriptive.Tree.IsBranch (kleeneTree X) f ↔
      ∀ c : Code, Code.eval X.oracle c c.encodeCode ≠ Part.some (f c.encodeCode).toNat := by
  rw [Descriptive.Tree.isBranch_iff]
  constructor
  · intro hbr c hc
    have hmem : (f c.encodeCode).toNat ∈ Code.eval X.oracle c c.encodeCode :=
      Part.eq_some_iff.1 hc
    obtain ⟨k, d, hd, hout⟩ := (Code.mem_eval_iff_exists_evaln setAnswers_iff_mem_oracle).1 hmem
    set m := max k (c.encodeCode + 1)
    have hi : c.encodeCode < (Descriptive.Tree.initialSegment f m).length := by simp [m]
    have hdm : Code.evaln (Code.setAnswers X) (Descriptive.Tree.initialSegment f m).length
        (Code.ofNatCode c.encodeCode) c.encodeCode = some d := by
      rw [Descriptive.Tree.length_initialSegment, Code.ofNatCode_encodeCode]
      exact Code.evaln_mono (le_max_left k (c.encodeCode + 1)) hd
    have hne := hbr m c.encodeCode hi d hdm
    have hget : (Descriptive.Tree.initialSegment f m)[c.encodeCode]'hi = f c.encodeCode := by
      simp [Descriptive.Tree.initialSegment_def]
    exact hne (hout.trans (congrArg Bool.toNat hget.symm))
  · intro hdnc m i hi d hd heq
    have hmem : d.output ∈ Code.eval X.oracle (Code.ofNatCode i) i :=
      Code.evaln_sound hd fun z _ y hy => (setAnswers_iff_mem_oracle z y).1 hy
    have hget : (Descriptive.Tree.initialSegment f m)[i]'hi = f i := by
      simp [Descriptive.Tree.initialSegment_def]
    have heq' : d.output = (f i).toNat := heq.trans (congrArg Bool.toNat hget)
    have hc := hdnc (Code.ofNatCode i)
    rw [Code.encodeCode_ofNatCode] at hc
    exact hc (Part.eq_some_iff.2 (heq' ▸ hmem))

/-- Every relativized Kleene tree has an infinite branch (constructed classically). -/
theorem exists_isBranch_kleeneTree (X : Set ℕ) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch (kleeneTree X) f := by
  classical
  refine ⟨fun i => decide (Code.eval X.oracle (Code.ofNatCode i) i = Part.some 0),
    isBranch_kleeneTree_iff.2 fun c hc => ?_⟩
  rw [Code.ofNatCode_encodeCode] at hc
  by_cases h0 : Code.eval X.oracle c c.encodeCode = Part.some 0 <;> simp [h0] at hc

/-- Every relativized Kleene tree is infinite. -/
theorem infinite_kleeneTree (X : Set ℕ) :
    (kleeneTree X : Set (List Bool)).Infinite := by
  obtain ⟨f, hf⟩ := exists_isBranch_kleeneTree X
  exact Set.infinite_of_injective_forall_mem
    (f := Descriptive.Tree.initialSegment f)
    (fun m n h => by simpa using congrArg List.length h)
    (Descriptive.Tree.isBranch_iff.1 hf)

/-- Membership in `kleeneTree X` is `Σ⁰₀(X)`. -/
theorem isSigma_zero_mem_kleeneTree (X : Set ℕ) :
    IsSigma X 0 (fun w : List Bool => w ∈ (kleeneTree X : Set (List Bool))) := by
  have hev : ComputableIn {X.oracle} fun p : List Bool × ℕ =>
      Code.evaln (Code.setAnswers X) p.1.length (Code.ofNatCode p.2) p.2 :=
    (computableIn_evaln_setAnswers X).comp <|
      (Primrec.list_length.computableIn.comp ComputableIn.fst).pair <|
        ((Code.ofNatCode_eq ▸ Primrec.ofNat Code).computableIn.comp ComputableIn.snd).pair
          ComputableIn.snd
  have hout : ComputableIn {X.oracle} fun p : List Bool × ℕ =>
      (Code.evaln (Code.setAnswers X) p.1.length (Code.ofNatCode p.2) p.2).map Code.Halt.output :=
    hev.option_map (Code.Halt.primrec_output.computableIn.comp ComputableIn.snd)
  have hbit : ComputableIn {X.oracle} fun p : List Bool × ℕ =>
      some ((p.1[p.2]?.getD false).toNat) :=
    Primrec.option_some.computableIn.comp <|
      Primrec.bool_toNat.computableIn.comp <|
        (Primrec.option_getD.comp Primrec.id (Primrec.const false)).computableIn.comp <|
          Primrec.list_getElem?.computableIn.comp (ComputableIn.fst.pair ComputableIn.snd)
  let mat : List Bool × ℕ → Bool := fun p =>
    !decide ((Code.evaln (Code.setAnswers X) p.1.length (Code.ofNatCode p.2) p.2).map
        Code.Halt.output = some ((p.1[p.2]?.getD false).toNat))
  have hmat : ComputableIn {X.oracle} mat :=
    Primrec.not.computableIn.comp <|
      (Primrec.eq (α := Option ℕ)).decide.computableIn.comp (hout.pair hbit)
  refine (isSigma_zero_iff.2 ⟨mat, hmat, fun _ => Iff.rfl⟩ |>.forall_lt
    Primrec.list_length.computableIn).of_eq fun w => ?_
  simp only [SetLike.mem_coe, mem_kleeneTree_iff]
  refine forall₂_congr fun i hi => ?_
  simp only [mat, Bool.not_eq_true', decide_eq_false_iff_not,
    List.getElem?_eq_getElem hi, Option.getD_some, Option.map_eq_some_iff, not_exists, not_and]

/-- The encoded membership predicate of `kleeneTree X` is Turing reducible to `X`. -/
theorem turingReducible_encode_kleeneTree (X : Set ℕ) :
    TuringReducible (Encodable.encode '' (kleeneTree X : Set (List Bool))).oracle X.oracle :=
  isSigma_zero_mem_iff_turingReducible_encode.1 (isSigma_zero_mem_kleeneTree X)

/-- No infinite branch of `kleeneTree X` defines a set Turing reducible to `X`. -/
theorem not_turingReducible_of_isBranch_kleeneTree {X : Set ℕ} {f : ℕ → Bool}
    (hf : Descriptive.Tree.IsBranch (kleeneTree X) f) :
    ¬ TuringReducible ({n | f n = true} : Set ℕ).oracle X.oracle := by
  intro hred
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hred
  have hval := congrFun hc c.encodeCode
  rw [Set.oracle_apply] at hval
  have hind : ({n | f n = true} : Set ℕ).indicator 1 c.encodeCode = (f c.encodeCode).toNat := by
    cases hfc : f c.encodeCode <;> simp [hfc]
  rw [hind] at hval
  exact isBranch_kleeneTree_iff.1 hf c hval

/-- No infinite branch of `kleeneTree X` is computable in `X`. -/
theorem not_computableIn_of_isBranch_kleeneTree {X : Set ℕ} {f : ℕ → Bool}
    (hf : Descriptive.Tree.IsBranch (kleeneTree X) f) :
    ¬ ComputableIn {X.oracle} f := by
  intro hcomp
  refine not_turingReducible_of_isBranch_kleeneTree hf ?_
  rw [Set.turingReducible_iff_computableIn_indicator]
  refine RecursiveIn.of_eq (Primrec.bool_toNat.computableIn.comp hcomp) fun n => ?_
  cases hfn : f n <;> simp [hfn]

/-- **Relativized Kleene tree**: for every oracle `X`, there exists an infinite `X`-computable
binary tree with no `X`-computable infinite branch. -/
theorem exists_infinite_binaryTree_no_computable_path (X : Set ℕ) :
    ∃ T : Set (List Bool), T ∈ Descriptive.tree Bool ∧ T.Infinite ∧
      TuringReducible (Encodable.encode '' T).oracle X.oracle ∧
      ∀ f : ℕ → Bool, (∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T) →
        ¬ TuringReducible ({n | f n = true} : Set ℕ).oracle X.oracle :=
  ⟨kleeneTree X, (kleeneTree X).prop, infinite_kleeneTree X,
    turingReducible_encode_kleeneTree X, fun _ hf =>
      not_turingReducible_of_isBranch_kleeneTree <| Descriptive.Tree.isBranch_iff.2 fun n => by
        rw [Descriptive.Tree.initialSegment_def]
        exact hf n⟩

/-- **Kleene tree** (unrelativized): there exists an infinite computable binary tree with no
computable infinite branch. -/
theorem exists_computable_infinite_binaryTree_no_computable_path :
    ∃ T : Set (List Bool), T ∈ Descriptive.tree Bool ∧ T.Infinite ∧
      ComputablePred (· ∈ Encodable.encode '' T) ∧
      ∀ f : ℕ → Bool, (∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T) →
        ¬ ComputablePred (fun n => f n = true) := by
  obtain ⟨T, hT, hinf, hred, hno⟩ := exists_infinite_binaryTree_no_computable_path ∅
  exact ⟨T, hT, hinf, (Set.turingReducible_empty_iff _).1 hred,
    fun f hf hcomp => hno f hf ((Set.turingReducible_empty_iff _).2 hcomp)⟩

end TauCeti.SecondOrderArithmetic
