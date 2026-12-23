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

The canonical **relativized Kleene tree** `kleeneTree X` is defined as the separating binary tree
for the two disjoint `X`-c.e. diagonal fibers `{i | 0 ∈ φᵢ^X(i)}` and `{i | 1 ∈ φᵢ^X(i)}`. Its
infinite branches are precisely the 2-valued diagonally non-computable functions relative to `X`.
For every oracle `X`, a total diagonalizing selector exists classically, so `kleeneTree X` is
infinite; its encoded membership predicate is `X`-computable; and none of its branches is
`X`-computable.

## Main definitions

* `TauCeti.SecondOrderArithmetic.separatingTree`: the binary tree of finite approximations to
  sets separating two `X`-c.e. halting domains.
* `TauCeti.SecondOrderArithmetic.kleeneTree`: the canonical relativized Kleene binary tree whose
  branches are the 2-valued diagonally non-computable functions relative to `X`.

## Main results

* `TauCeti.SecondOrderArithmetic.isBranch_separatingTree_iff`,
  `TauCeti.SecondOrderArithmetic.infinite_separatingTree_iff`,
  `TauCeti.SecondOrderArithmetic.isSigma_zero_mem_separatingTree`,
  `TauCeti.SecondOrderArithmetic.turingReducible_image_encode_separatingTree`: exact branch,
  infiniteness, and computability characterizations of `separatingTree`.
* `TauCeti.SecondOrderArithmetic.exists_infinite_binaryTree_isBranch_iff_separates_of_isSigma_one`:
  every disjoint pair of `Σ⁰₁(X)` sets is separated by the branches of an infinite `X`-computable
  binary tree.
* `exists_computable_infinite_binaryTree_no_computable_path_of_computablyInseparable`:
  every pair of computably inseparable c.e. sets yields an infinite computable binary tree with no
  computable branch.
* `TauCeti.SecondOrderArithmetic.exists_computable_infinite_binaryTree_no_computable_path`:
  unrelativized specialization giving an infinite computable binary tree with no computable branch.
* `TauCeti.SecondOrderArithmetic.isBranch_kleeneTree_iff`,
  `TauCeti.SecondOrderArithmetic.infinite_kleeneTree`,
  `TauCeti.SecondOrderArithmetic.isSigma_zero_mem_kleeneTree`,
  `TauCeti.SecondOrderArithmetic.turingReducible_image_encode_kleeneTree`,
  `TauCeti.SecondOrderArithmetic.not_turingReducible_of_isBranch_kleeneTree`,
  `TauCeti.SecondOrderArithmetic.not_computableIn_of_isBranch_kleeneTree`: characterizations of
  `kleeneTree X`.
* `TauCeti.SecondOrderArithmetic.exists_infinite_binaryTree_no_computable_path`: for every oracle
  `X`, there is an infinite `X`-computable binary tree with no `X`-computable infinite branch.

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

/-- An infinite binary sequence is a branch of `separatingTree X c₀ c₁` exactly when its `true`
indices contain the halting domain of `c₀` and miss the halting domain of `c₁` relative to `X`. -/
theorem isBranch_separatingTree_iff {X : Set ℕ} {c₀ c₁ : Code} {f : ℕ → Bool} :
    Descriptive.Tree.IsBranch (separatingTree X c₀ c₁) f ↔
      (∀ i, (Code.eval X.oracle c₀ i).Dom → f i = true) ∧
      (∀ i, (Code.eval X.oracle c₁ i).Dom → f i = false) := by
  have hiff : ∀ {c : Code} {i : ℕ},
      (∃ s, i ∈ c.domStage (Code.setAnswers X) s) ↔ (Code.eval X.oracle c i).Dom :=
    fun {c i} => Code.exists_mem_domStage_iff (σ := Code.setAnswers X) (O := X.oracle)
      (by simp [eq_comm])
  rw [Descriptive.Tree.isBranch_iff]
  constructor
  · intro hbr
    have hdir : ∀ (c : Code) (b : Bool),
        (∀ (m i : ℕ) (hi : i < (Descriptive.Tree.initialSegment f m).length),
          i ∈ c.domStage (Code.setAnswers X) (Descriptive.Tree.initialSegment f m).length →
            (Descriptive.Tree.initialSegment f m)[i]'hi = b) →
        ∀ i, (Code.eval X.oracle c i).Dom → f i = b := by
      intro c b h i hdom
      obtain ⟨s, hs⟩ := hiff.2 hdom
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
    exact ⟨fun hs => hget ▸ h₀ i (hiff.1 ⟨_, hs⟩),
           fun hs => hget ▸ h₁ i (hiff.1 ⟨_, hs⟩)⟩

/-- `separatingTree X c₀ c₁` is infinite exactly when the halting domains of `c₀` and `c₁`
relative to `X` are disjoint. -/
theorem infinite_separatingTree_iff {X : Set ℕ} {c₀ c₁ : Code} :
    (separatingTree X c₀ c₁ : Set (List Bool)).Infinite ↔
      Disjoint {i | (Code.eval X.oracle c₀ i).Dom} {i | (Code.eval X.oracle c₁ i).Dom} := by
  classical
  have hiff : ∀ {c : Code} {i : ℕ},
      (∃ s, i ∈ c.domStage (Code.setAnswers X) s) ↔ (Code.eval X.oracle c i).Dom :=
    fun {c i} => Code.exists_mem_domStage_iff (σ := Code.setAnswers X) (O := X.oracle)
      (by simp [eq_comm])
  constructor
  · intro hinf
    refine Set.disjoint_left.2 fun i h₀ h₁ => ?_
    obtain ⟨s₀, hs₀⟩ := hiff.2 h₀
    obtain ⟨s₁, hs₁⟩ := hiff.2 h₁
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
      decide (p.2 ∈ c.domStage (Code.setAnswers X) p.1.length) := fun c => by
    have hstage : ComputableIn {X.oracle} fun p : List Bool × ℕ =>
        Finset.equivBitIndices.symm (c.domStage (Code.setAnswers X) p.1.length) :=
      (Code.computableIn_domStage_setAnswers X).comp <|
        (ComputableIn.const c).pair (Primrec.list_length.computableIn.comp ComputableIn.fst)
    exact RecursiveIn.of_eq
      (Primrec.mem_equivBitIndices.decide.computableIn.comp
        (hstage.pair (ComputableIn.snd (α := List Bool) (β := ℕ))))
      fun p => by simp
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
theorem exists_computable_infinite_binaryTree_no_computable_path_of_computablyInseparable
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
theorem exists_computable_infinite_binaryTree_no_computable_path :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      ComputablePred (· ∈ Encodable.encode '' (T : Set (List Bool))) ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f → ¬ ComputablePred (fun n => f n = true) :=
  let ⟨_, _, hA, hB, hAB⟩ := exists_computablyInseparable_rePred
  exists_computable_infinite_binaryTree_no_computable_path_of_computablyInseparable hA hB hAB

/-! ### The canonical relativized Kleene tree -/

private theorem exists_kleeneCodes (X : Set ℕ) :
    ∃ c₀ c₁ : Code,
      (∀ i, (Code.eval X.oracle c₀ i).Dom ↔ 0 ∈ Code.eval X.oracle (Code.ofNatCode i) i) ∧
      (∀ i, (Code.eval X.oracle c₁ i).Dom ↔ 1 ∈ Code.eval X.oracle (Code.ofNatCode i) i) := by
  let f : ℕ →. ℕ := fun i => Code.eval X.oracle (Code.ofNatCode i) i
  have hev : RecursiveIn {X.oracle} f := by
    change RecursiveIn {X.oracle} fun i : ℕ => Code.eval X.oracle (Code.ofNatCode i) i
    rw [X.oracle_eq_indicator]
    exact (Code.recursiveIn₂_eval (X.indicator 1)).comp
      (((Code.ofNatCode_eq ▸ Primrec.ofNat Code).pair Primrec.id).computableIn)
  have hfiber (b : ℕ) : ∃ c : Code, ∀ i, (Code.eval X.oracle c i).Dom ↔ b ∈ f i := by
    have hb : IsSigma X 1 (· ∈ ({b} : Set ℕ)) :=
      (isSigma_zero_iff.2 ⟨fun n => decide (n = b),
        (Primrec.eq.decide.comp Primrec.id (Primrec.const b)).computableIn,
        fun n => by simp⟩).one_of_zero
    obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.1 <|
      (hev.isSigma_one_mem_preimage hb).of_eq (q := fun i => b ∈ f i) fun i => by
        simp [PFun.mem_preimage]
    exact ⟨c, fun i => by simpa using (hc i).symm⟩
  obtain ⟨c₀, hc₀⟩ := hfiber 0
  obtain ⟨c₁, hc₁⟩ := hfiber 1
  exact ⟨c₀, c₁, hc₀, hc₁⟩

/-- The canonical **relativized Kleene tree** over `X : Set ℕ`, constructed as the separating
binary tree for the two disjoint `X`-c.e. diagonal fibers `{i | 0 ∈ φᵢ^X(i)}` and
`{i | 1 ∈ φᵢ^X(i)}`. -/
noncomputable def kleeneTree (X : Set ℕ) : Descriptive.tree Bool :=
  separatingTree X (exists_kleeneCodes X).choose (exists_kleeneCodes X).choose_spec.choose

/-- An infinite binary sequence is a branch of `kleeneTree X` exactly when it is a 2-valued
diagonally non-computable function relative to `X`. -/
theorem isBranch_kleeneTree_iff {X : Set ℕ} {f : ℕ → Bool} :
    Descriptive.Tree.IsBranch (kleeneTree X) f ↔
      ∀ c : Code, Code.eval X.oracle c c.encodeCode ≠ Part.some (f c.encodeCode).toNat := by
  rw [kleeneTree, isBranch_separatingTree_iff]
  have hc₀ := (exists_kleeneCodes X).choose_spec.choose_spec.1
  have hc₁ := (exists_kleeneCodes X).choose_spec.choose_spec.2
  constructor
  · rintro ⟨h₀, h₁⟩ c hc
    have hmem : (f c.encodeCode).toNat ∈ Code.eval X.oracle c c.encodeCode :=
      Part.eq_some_iff.1 hc
    cases hf : f c.encodeCode with
    | false =>
      have h0 : 0 ∈ Code.eval X.oracle (Code.ofNatCode c.encodeCode) c.encodeCode := by
        simpa [Code.ofNatCode_encodeCode, hf] using hmem
      have := h₀ c.encodeCode ((hc₀ c.encodeCode).2 h0)
      simp [hf] at this
    | true =>
      have h1 : 1 ∈ Code.eval X.oracle (Code.ofNatCode c.encodeCode) c.encodeCode := by
        simpa [Code.ofNatCode_encodeCode, hf] using hmem
      have := h₁ c.encodeCode ((hc₁ c.encodeCode).2 h1)
      simp [hf] at this
  · intro hdnc
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases hf : f i with
      | false =>
        exfalso
        have hc := hdnc (Code.ofNatCode i)
        rw [Code.encodeCode_ofNatCode, hf] at hc
        exact hc (Part.eq_some_iff.2 ((hc₀ i).1 hi))
      | true => rfl
    · cases hf : f i with
      | false => rfl
      | true =>
        exfalso
        have hc := hdnc (Code.ofNatCode i)
        rw [Code.encodeCode_ofNatCode, hf] at hc
        exact hc (Part.eq_some_iff.2 ((hc₁ i).1 hi))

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
    (kleeneTree X : Set (List Bool)).Infinite :=
  let ⟨_, hf⟩ := exists_isBranch_kleeneTree X
  hf.infinite

/-- Membership in `kleeneTree X` is `Σ⁰₀(X)`. -/
theorem isSigma_zero_mem_kleeneTree (X : Set ℕ) :
    IsSigma X 0 (fun w : List Bool => w ∈ (kleeneTree X : Set (List Bool))) :=
  isSigma_zero_mem_separatingTree X _ _

/-- The encoded membership predicate of `kleeneTree X` is Turing reducible to `X`. -/
theorem turingReducible_image_encode_kleeneTree (X : Set ℕ) :
    TuringReducible (Encodable.encode '' (kleeneTree X : Set (List Bool))).oracle X.oracle :=
  turingReducible_image_encode_separatingTree X _ _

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
    ¬ ComputableIn {X.oracle} f :=
  fun hcomp => not_turingReducible_of_isBranch_kleeneTree hf <|
    isSigma_zero_mem_iff_turingReducible.1 (isSigma_zero_iff.2 ⟨f, hcomp, fun _ => Iff.rfl⟩)

/-- **Relativized Kleene tree**: for every oracle `X`, there exists an infinite `X`-computable
binary tree with no `X`-computable infinite branch. -/
theorem exists_infinite_binaryTree_no_computable_path (X : Set ℕ) :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f →
        ¬ TuringReducible ({n | f n = true} : Set ℕ).oracle X.oracle :=
  ⟨kleeneTree X, infinite_kleeneTree X, turingReducible_image_encode_kleeneTree X,
    fun _ => not_turingReducible_of_isBranch_kleeneTree⟩

end TauCeti.SecondOrderArithmetic
