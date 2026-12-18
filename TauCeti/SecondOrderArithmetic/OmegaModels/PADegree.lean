/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.SecondOrderArithmetic.OmegaModels.BasisTheorems
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.SingleOracle.Relative

/-!
# Relativized Kleene tree, 2-valued DNC functions, and PA degrees

This file develops the computability-theoretic theory of 2-valued diagonally non-computable
functions (`DNC₂`), the relativized Kleene tree (`dnc2Tree`), and degrees of complete extensions
of Peano arithmetic (`PA` degrees) relative to an oracle `X : Set ℕ`:

* `TauCeti.SecondOrderArithmetic.IsDNC2`: `f : ℕ → Bool` avoids every diagonal `X`-computable
  value `Code.eval X.oracle c c.encodeCode`.
* `TauCeti.SecondOrderArithmetic.dnc2Tree`,
  `TauCeti.SecondOrderArithmetic.exists_infinite_binaryTree_no_computable_branch`: the
  relativized Kleene tree is an infinite `X`-computable binary tree whose infinite branches are
  precisely the `DNC₂(X)` functions, so it has no `X`-computable infinite branch.
* `TauCeti.SecondOrderArithmetic.IsPAOver`: `P` has PA degree over `X` when `P` computes an
  infinite branch through every infinite `X`-computable binary tree. We prove the standard
  equivalences between `IsPAOver P X`, computing a `DNC₂(X)` function, extending every 2-valued
  partial `X`-computable function, and uniformly selecting a true `Π⁰₁(X)` disjunct, together
  with existence of `X.jump` and low PA degrees via the relativized low basis theorem.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §§I.8.8, VIII.2.15–16.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§2.8.14–15, 2.8.18, 2.8.25.
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single

namespace TauCeti.SecondOrderArithmetic

/-! ### 2-valued DNC functions and the relativized Kleene tree -/

/-- `f : ℕ → Bool` is a 2-valued diagonally non-computable function relative to `X` (`DNC₂(X)`)
[DM, Prop. 2.8.14, Thm. 2.8.25]. -/
def IsDNC2 (X : Set ℕ) (f : ℕ → Bool) : Prop :=
  ∀ c : Code, Code.eval X.oracle c c.encodeCode ≠ Part.some (if f c.encodeCode then 1 else 0)

/-- Characterization of `IsDNC2` using `Bool.toNat`. -/
theorem isDNC2_iff {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔ ∀ c : Code, Code.eval X.oracle c (encode c) ≠ Part.some (f (encode c)).toNat := by
  refine forall_congr' fun c => ?_
  cases f (encode c) <;> simp [Code.encodeCode_eq]

/-- Any Boolean function characterizing when the `e`-th diagonal `X`-computation outputs `0` is
`DNC₂(X)`. -/
theorem isDNC2_of_forall_iff_eval_eq_zero {X : Set ℕ} {f : ℕ → Bool}
    (hf : ∀ e, f e = true ↔ Code.eval X.oracle (ofNat Code e) e = Part.some 0) :
    IsDNC2 X f := by
  intro c hc
  rw [← Code.encodeCode_eq] at hc
  cases hfc : f (encode c)
  · simp only [hfc, Bool.false_eq_true, ↓reduceIte] at hc
    exact Bool.false_ne_true (hfc.symm.trans ((hf (encode c)).2 (by simpa using hc)))
  · simp only [hfc, ↓reduceIte] at hc
    have h0 : Code.eval X.oracle c (encode c) = Part.some 0 := by
      simpa using (hf (encode c)).1 hfc
    exact absurd (Part.some_inj.1 (h0.symm.trans hc)) (by decide)

/-- Every oracle `X` admits a 2-valued `X`-DNC function. -/
theorem exists_isDNC2 (X : Set ℕ) : ∃ f : ℕ → Bool, IsDNC2 X f := by
  classical
  exact ⟨fun e => decide (Code.eval X.oracle (ofNat Code e) e = Part.some 0),
    isDNC2_of_forall_iff_eval_eq_zero fun _ => decide_eq_true_iff⟩

/-- No 2-valued `X`-DNC function is `X`-computable. -/
theorem IsDNC2.not_computableIn {X : Set ℕ} {f : ℕ → Bool} (hf : IsDNC2 X f) :
    ¬ ComputableIn {X.oracle} f := by
  intro hc
  have hnat : Nat.RecursiveIn {X.oracle} fun n => Part.some (f n).toNat := by
    have htoNat : Primrec Bool.toNat := Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)
    exact (RecursiveIn.iff_nat_map_encode.1 (htoNat.computableIn.comp hc)).of_eq fun n => by simp
  obtain ⟨c, hc_eval⟩ := Code.exists_code.1 hnat
  have heq : Code.eval X.oracle c (encode c) = Part.some (f (encode c)).toNat := congrFun hc_eval _
  exact (isDNC2_iff.1 hf) c heq

private def evalnCheckTree (X : Set ℕ) (code : ℕ → Code) (ok : ℕ → Bool → Bool) :
    Descriptive.tree Bool where
  val := {σ : List Bool | ∀ (x : ℕ) (hx : x < σ.length) (d : Code.Halt),
    Code.evaln (Code.setAnswers X) σ.length (code x) x = some d → ok d.output σ[x] = true}
  property := by
    rintro σ a hmem x hx d hd
    have hx' : x < (σ ++ [a]).length := by simp; omega
    have hd' := Code.evaln_mono (by simp : σ.length ≤ (σ ++ [a]).length) hd
    simpa [List.getElem_append_left hx] using hmem x hx' d hd'

private theorem isSigma_zero_mem_evalnCheckTree (X : Set ℕ) {code : ℕ → Code}
    (hcode : Primrec code) {ok : ℕ → Bool → Bool} (hok : Primrec₂ ok) :
    IsSigma X 0 (· ∈ (evalnCheckTree X code ok : Set (List Bool))) := by
  have hev : ComputableIn {X.oracle} fun q : List Bool × ℕ =>
      Code.evaln (Code.setAnswers X) q.1.length (code q.2) q.2 :=
    (Code.computableIn_evaln_setAnswers X).comp
      ((Primrec.list_length.comp Primrec.fst).computableIn.pair
        ((hcode.computableIn.comp ComputableIn.snd).pair ComputableIn.snd))
  have hbit : Primrec fun q : List Bool × ℕ => q.1[q.2]?.getD false :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const false)
  have hr : IsSigma X 0 fun p : (List Bool × ℕ) × Code.Halt =>
      ok p.2.output (p.1.1[p.1.2]?.getD false) = true :=
    isSigma_zero_iff.2 ⟨fun p => ok p.2.output (p.1.1[p.1.2]?.getD false),
      (hok.comp (Code.Halt.primrec_output.comp Primrec.snd)
        (hbit.comp Primrec.fst)).computableIn,
      fun _ => Iff.rfl⟩
  refine ((hr.forall_eq_some hev).forall_lt Primrec.list_length.computableIn).of_eq fun σ => ?_
  exact forall₂_congr fun x hx => by simp [List.getElem?_eq_getElem hx]

private theorem evalnCheckTree_branch_spec {X : Set ℕ} {code : ℕ → Code} {ok : ℕ → Bool → Bool}
    {f : ℕ → Bool} (hf : Descriptive.Tree.IsBranch (evalnCheckTree X code ok) f) {x y : ℕ}
    (hy : y ∈ Code.eval X.oracle (code x) x) : ok y (f x) = true := by
  obtain ⟨k, d, hd, rfl⟩ :=
    Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers X) (by simp) hy
  let n := max k (x + 1)
  have hlt : x < (Descriptive.Tree.initialSegment f n).length := by
    rw [Descriptive.Tree.length_initialSegment]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (le_max_right _ _)
  have hd' : Code.evaln (Code.setAnswers X) (Descriptive.Tree.initialSegment f n).length
      (code x) x = some d := by
    rw [Descriptive.Tree.length_initialSegment]
    exact Code.evaln_mono (le_max_left _ _) hd
  have hok := (Descriptive.Tree.isBranch_iff.1 hf n) x hlt d hd'
  simpa [Descriptive.Tree.initialSegment_def] using hok

/-- The **relativized Kleene tree** of 2-valued `X`-DNC prefixes: strings `σ : List Bool` not
refuted within `σ.length` steps of bounded evaluation against `X`. -/
def dnc2Tree (X : Set ℕ) : Descriptive.tree Bool :=
  evalnCheckTree X (ofNat Code) fun y b => !(y == b.toNat)

/-- Membership in `dnc2Tree X`. -/
theorem mem_dnc2Tree_iff {X : Set ℕ} {σ : List Bool} :
    σ ∈ dnc2Tree X ↔ ∀ (e : ℕ) (he : e < σ.length) (d : Code.Halt),
      Code.evaln (Code.setAnswers X) σ.length (ofNat Code e) e = some d →
        d.output ≠ σ[e].toNat := by
  simp [dnc2Tree, evalnCheckTree]

/-- Infinite branches of `dnc2Tree X` are precisely the `DNC₂(X)` functions. -/
@[simp]
theorem isBranch_dnc2Tree_iff {X : Set ℕ} {f : ℕ → Bool} :
    Descriptive.Tree.IsBranch (dnc2Tree X) f ↔ IsDNC2 X f := by
  rw [isDNC2_iff]
  constructor
  · intro hf c hceval
    have hok := evalnCheckTree_branch_spec hf (x := encode c)
      (by simpa [ofNat_encode] using hceval ▸ Part.mem_some _)
    simp at hok
  · intro hf
    rw [Descriptive.Tree.isBranch_iff]
    intro n e he d hd
    have heq : Code.eval X.oracle (ofNat Code e) e = Part.some d.output :=
      Part.eq_some_iff.2 (Code.evaln_sound hd (by simp))
    have hne := hf (ofNat Code e)
    rw [encode_ofNat] at hne
    simp only [Descriptive.Tree.initialSegment_def, List.getElem_ofFn, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq]
    intro hdeq
    exact hne (by simpa [hdeq] using heq)

/-- `dnc2Tree X` is an infinite binary tree. -/
theorem infinite_dnc2Tree (X : Set ℕ) : (dnc2Tree X : Set (List Bool)).Infinite := by
  obtain ⟨f, hf⟩ := exists_isDNC2 X
  have hbranch := isBranch_dnc2Tree_iff.2 hf
  exact Descriptive.Tree.infinite_iff_forall_exists_length.2 fun n =>
    ⟨Descriptive.Tree.initialSegment f n, Descriptive.Tree.isBranch_iff.1 hbranch n,
      Descriptive.Tree.length_initialSegment f n⟩

/-- Membership in `dnc2Tree X` is `Σ⁰₀(X)`. -/
theorem isSigma_zero_mem_dnc2Tree (X : Set ℕ) :
    IsSigma X 0 (· ∈ (dnc2Tree X : Set (List Bool))) :=
  isSigma_zero_mem_evalnCheckTree X (Primrec.ofNat Code)
    (Primrec₂.mk (Primrec.not.comp (Primrec.beq.comp Primrec.fst
      ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).comp Primrec.snd))))

/-- The encoded node set of `dnc2Tree X` is Turing reducible to `X`. -/
theorem turingReducible_encode_dnc2Tree (X : Set ℕ) :
    TuringReducible (Encodable.encode '' (dnc2Tree X : Set (List Bool))).oracle X.oracle :=
  isSigma_zero_mem_iff_turingReducible_encode_image.1 (isSigma_zero_mem_dnc2Tree X)

/-- **Relativized Kleene tree**: for every oracle `X`, there is an infinite `X`-computable binary
tree with no `X`-computable infinite branch [S, I.8.8, VIII.2.15; DM, 2.8.15]. -/
theorem exists_infinite_binaryTree_no_computable_branch (X : Set ℕ) :
    ∃ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite ∧
      TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch T f →
        ¬ TuringReducible ({n | f n = true}).oracle X.oracle := by
  refine ⟨dnc2Tree X, infinite_dnc2Tree X, turingReducible_encode_dnc2Tree X, fun f hf hred => ?_⟩
  exact (isBranch_dnc2Tree_iff.1 hf).not_computableIn (computableIn_bool_iff_turingReducible.2 hred)

/-! ### PA degrees over an oracle and equivalences -/

/-- `P` has **PA degree over `X`**: `P` computes an infinite branch through every infinite
`X`-computable binary tree [DM, §2.8, §3.6]. -/
def IsPAOver (P X : Set ℕ) : Prop :=
  ∀ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite →
    TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle →
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧
      TuringReducible ({n | f n = true}).oracle P.oracle

/-- Unfolding `IsPAOver`. -/
theorem isPAOver_def {P X : Set ℕ} :
    IsPAOver P X ↔ ∀ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite →
      TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle →
      ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧
        TuringReducible ({n | f n = true}).oracle P.oracle :=
  Iff.rfl

/-- `IsPAOver` is upward closed in the computing oracle under Turing reducibility. -/
theorem IsPAOver.mono_left {P Q X : Set ℕ} (hPX : IsPAOver P X)
    (hPQ : TuringReducible P.oracle Q.oracle) : IsPAOver Q X := fun T hT hTX =>
  let ⟨f, hfT, hfP⟩ := hPX T hT hTX
  ⟨f, hfT, hfP.trans hPQ⟩

/-- `IsPAOver` is downward closed in the base oracle under Turing reducibility. -/
theorem IsPAOver.mono_right {P X Y : Set ℕ} (hPX : IsPAOver P X)
    (hYX : TuringReducible Y.oracle X.oracle) : IsPAOver P Y := fun T hT hTY =>
  hPX T hT (hTY.trans hYX)

/-- No set has PA degree over a set that computes it. -/
theorem IsPAOver.not_turingReducible {P X : Set ℕ} (hP : IsPAOver P X) :
    ¬ TuringReducible P.oracle X.oracle := by
  intro hPX
  obtain ⟨f, hfT, hfP⟩ := hP (dnc2Tree X) (infinite_dnc2Tree X) (turingReducible_encode_dnc2Tree X)
  exact (isBranch_dnc2Tree_iff.1 hfT).not_computableIn
    (computableIn_bool_iff_turingReducible.2 (hfP.trans hPX))

private def firstWitness {α : Type*} (b₀ b₁ : α → ℕ → Bool) (a : α) : Part Bool :=
  Nat.rfindOpt fun k => cond (b₀ a k) (some false) (cond (b₁ a k) (some true) none)

private theorem recursiveIn_firstWitness {α : Type*} [Primcodable α] {X : Set ℕ}
    {b₀ b₁ : α → ℕ → Bool} (hb₀ : ComputableIn₂ {X.oracle} b₀)
    (hb₁ : ComputableIn₂ {X.oracle} b₁) :
    RecursiveIn {X.oracle} (firstWitness b₀ b₁) :=
  RecursiveIn.rfindOpt <|
    hb₀.cond (ComputableIn.const (some false))
      (hb₁.cond (ComputableIn.const (some true)) (ComputableIn.const none))

private theorem firstWitness_dom {α : Type*} {b₀ b₁ : α → ℕ → Bool} {a : α}
    (h : (∃ m, b₀ a m = true) ∨ (∃ m, b₁ a m = true)) : (firstWitness b₀ b₁ a).Dom :=
  Nat.rfindOpt_dom.2 <| by
    rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, false, by simp [hm]⟩
    · cases h0 : b₀ a m
      · exact ⟨m, true, by simp [h0, hm]⟩
      · exact ⟨m, false, by simp [h0]⟩

private theorem mem_firstWitness_false {α : Type*} {b₀ b₁ : α → ℕ → Bool} {a : α}
    (h : false ∈ firstWitness b₀ b₁ a) : ∃ k, b₀ a k = true := by
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec h
  cases h0 : b₀ a k
  · cases h1 : b₁ a k <;> simp [h0, h1] at hk
  · exact ⟨k, h0⟩

private theorem mem_firstWitness_true {α : Type*} {b₀ b₁ : α → ℕ → Bool} {a : α}
    (h : true ∈ firstWitness b₀ b₁ a) : ∃ k, b₁ a k = true := by
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec h
  cases h0 : b₀ a k
  · cases h1 : b₁ a k
    · simp [h0, h1] at hk
    · exact ⟨k, h1⟩
  · simp [h0] at hk

private theorem exists_dncBranchSearch_code {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ c : Code, ∀ σ : List Bool, (Descriptive.Tree.subAt T σ : Set (List Bool)).Infinite →
      ∀ b : Bool,
        (0 ∈ Code.eval X.oracle c (encode σ) → b = true) ∧
        (1 ∈ Code.eval X.oracle c (encode σ) → b = false) →
        (Descriptive.Tree.subAt T (σ ++ [b]) : Set (List Bool)).Infinite := by
  classical
  have hTσ : IsSigma X 0 (· ∈ (T : Set (List Bool))) :=
    isSigma_zero_mem_iff_turingReducible_encode_image.2 hTX
  have hlen : IsSigma X 0 fun q : List Bool × ℕ =>
      ∃ τ : List Bool, τ.length = q.2 ∧ q.1 ++ τ ∈ T :=
    (hTσ.preimage
      (Primrec.list_append.comp Primrec.fst Primrec.snd).computableIn).exists_boolList_length
  obtain ⟨ext, hext_comp, hext⟩ := isSigma_zero_iff.1 hlen
  let dec : ℕ → List Bool := fun n => (decode (α := List Bool) n).getD []
  have hdec : Computable dec := Computable.decode.option_getD (Computable.const [])
  let side (b : Bool) : ℕ → ℕ → Bool := fun n m => !ext (dec n ++ [b], m)
  have hside (b : Bool) : ComputableIn₂ {X.oracle} (side b) :=
    Primrec.not.computableIn.comp (hext_comp.comp
      (((Primrec.list_concat.comp Primrec.id (Primrec.const b)).computableIn.comp
        (hdec.computableIn.comp ComputableIn.fst)).pair ComputableIn.snd))
  have hφ : RecursiveIn {X.oracle} (firstWitness (side false) (side true)) :=
    recursiveIn_firstWitness (hside false) (hside true)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (RecursiveIn.iff_nat_map_encode.1 hφ)
  refine ⟨c, fun σ hσ b hb => ?_⟩
  rw [hc] at hb
  by_contra hfin
  obtain ⟨b', hb'⟩ := Descriptive.Tree.exists_infinite_subAt_concat hσ
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
  rw [Descriptive.Tree.infinite_iff_forall_exists_length] at hfin
  push Not at hfin
  obtain ⟨m, hm⟩ := hfin
  have hext_false : ext (σ ++ [b], m) = false := Bool.eq_false_iff.2 fun ht =>
    let ⟨τ, hlenτ, hmemτ⟩ := (hext (σ ++ [b], m)).1 ht
    hm τ ((Descriptive.Tree.mem_subAt T (σ ++ [b]) τ).2 hmemτ) hlenτ
  have hdom : (firstWitness (side false) (side true) (encode σ)).Dom := firstWitness_dom <| by
    cases b
    · exact Or.inl ⟨m, by simp [side, dec, hext_false]⟩
    · exact Or.inr ⟨m, by simp [side, dec, hext_false]⟩
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 hdom
  have hinf_other (k : ℕ) : ext (σ ++ [!b], k) = true := (hext (σ ++ [!b], k)).2 (by
    have := (Descriptive.Tree.infinite_iff_forall_exists_length.1 hb') k
    simpa [Descriptive.Tree.mem_subAt, and_comm] using this)
  cases b <;> cases hw_val : w
  · exact Bool.noConfusion (hb.1 ((Part.mem_map_iff _).2 ⟨false, hw_val ▸ hw, encode_false⟩))
  · obtain ⟨k, hk⟩ := mem_firstWitness_true (hw_val ▸ hw)
    simp only [side, dec, encodek, Option.getD_some, Bool.not_eq_true'] at hk
    simpa [hk] using hinf_other k
  · obtain ⟨k, hk⟩ := mem_firstWitness_false (hw_val ▸ hw)
    simp only [side, dec, encodek, Option.getD_some, Bool.not_eq_true'] at hk
    simpa [hk] using hinf_other k
  · exact Bool.noConfusion (hb.2 ((Part.mem_map_iff _).2 ⟨true, hw_val ▸ hw, encode_true⟩))

private theorem exists_isBranch_of_isDNC2 {P X : Set ℕ} {f : ℕ → Bool}
    (hf_comp : ComputableIn {P.oracle} f) (hf_dnc : IsDNC2 X f)
    {T : Descriptive.tree Bool} (hT : (T : Set (List Bool)).Infinite)
    (hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ g : ℕ → Bool, Descriptive.Tree.IsBranch T g ∧
      TuringReducible ({n | g n = true}).oracle P.oracle := by
  obtain ⟨c, hc⟩ := exists_dncBranchSearch_code hTX
  let choice : List Bool → Bool := fun σ => f (c.haltingIndex (encode σ))
  have hchoice : ComputableIn {P.oracle} choice :=
    hf_comp.comp ((Code.primrec₂_haltingIndex.comp (Primrec.const c) Primrec.encode).computableIn)
  have hchoice_ok : ∀ σ, (Descriptive.Tree.subAt T σ : Set (List Bool)).Infinite →
      (Descriptive.Tree.subAt T (σ ++ [choice σ]) : Set (List Bool)).Infinite := by
    intro σ hσ
    have hne := isDNC2_iff.1 hf_dnc (c.fixInput (encode σ))
    have hcode : encode (c.fixInput (encode σ)) = c.haltingIndex (encode σ) := by
      rw [← Code.ofNat_haltingIndex, encode_ofNat]
    rw [Code.eval_fixInput, hcode] at hne
    refine hc σ hσ (choice σ) ⟨fun h0 => ?_, fun h1 => ?_⟩
    · cases h : choice σ
      · exact False.elim (hne ((Part.eq_some_iff.2 h0).trans (by simp [choice, h])))
      · rfl
    · cases h : choice σ
      · rfl
      · exact False.elim (hne ((Part.eq_some_iff.2 h1).trans (by simp [choice, h])))
  let p : ℕ → List Bool := Nat.rec [] fun _ σ => σ ++ [choice σ]
  have hp_comp : ComputableIn {P.oracle} p :=
    ComputableIn.nat_rec (h := fun (_ : ℕ) (q : ℕ × List Bool) => q.2 ++ [choice q.2])
      ComputableIn.id (ComputableIn.const [])
      (Primrec.list_concat.computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.snd).pair
          (hchoice.comp (ComputableIn.snd.comp ComputableIn.snd))))
  let g : ℕ → Bool := fun n => choice (p n)
  have hinv : ∀ n, (Descriptive.Tree.subAt T (p n) : Set (List Bool)).Infinite ∧
      p n = Descriptive.Tree.initialSegment g n := by
    intro n
    induction n with
    | zero => exact ⟨by simpa [p] using hT, (Descriptive.Tree.initialSegment_zero g).symm⟩
    | succ n ih =>
      exact ⟨hchoice_ok (p n) ih.1,
        by simp [p, ih.2, g, Descriptive.Tree.initialSegment_succ]⟩
  refine ⟨g, Descriptive.Tree.isBranch_iff.2 fun n => ?_,
    computableIn_bool_iff_turingReducible.1 (hchoice.comp hp_comp)⟩
  obtain ⟨τ, hτ⟩ := (hinv n).1.nonempty
  rw [← (hinv n).2]
  exact Descriptive.Tree.mem_of_append ((Descriptive.Tree.mem_subAt T (p n) τ).1 hτ)

/-- `P` has PA degree over `X` if and only if `P` computes a 2-valued `X`-DNC function
[DM, Thm. 2.8.25]. -/
theorem isPAOver_iff_exists_computableIn_isDNC2 {P X : Set ℕ} :
    IsPAOver P X ↔ ∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f := by
  constructor
  · intro hP
    obtain ⟨f, hfT, hfP⟩ :=
      hP (dnc2Tree X) (infinite_dnc2Tree X) (turingReducible_encode_dnc2Tree X)
    exact ⟨f, computableIn_bool_iff_turingReducible.2 hfP, isBranch_dnc2Tree_iff.1 hfT⟩
  · rintro ⟨f, hf_comp, hf_dnc⟩ T hT hTX
    exact exists_isBranch_of_isDNC2 hf_comp hf_dnc hT hTX

private theorem isPAOver_imp_forall_recursiveIn_exists_extension {P X : Set ℕ} (hP : IsPAOver P X)
    {φ : ℕ →. Bool} (hφ : RecursiveIn {X.oracle} φ) :
    ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧ ∀ x b, b ∈ φ x → g x = b := by
  classical
  have hnat : Nat.RecursiveIn {X.oracle} fun n => (φ n).map encode :=
    RecursiveIn.iff_nat_map_encode.1 hφ
  obtain ⟨c, hc⟩ := Code.exists_code.1 hnat
  let T := evalnCheckTree X (fun _ => c) fun y b => y == encode b
  have hTinf : (T : Set (List Bool)).Infinite := by
    let g₀ : ℕ → Bool := fun x => if h : (φ x).Dom then (φ x).get h else false
    refine Descriptive.Tree.infinite_iff_forall_exists_length.2 fun n =>
      ⟨Descriptive.Tree.initialSegment g₀ n, ?_, Descriptive.Tree.length_initialSegment g₀ n⟩
    intro x hx d hd
    have hmem : d.output ∈ Code.eval X.oracle c x := Code.evaln_sound hd (by simp)
    rw [hc] at hmem
    obtain ⟨b, hbφ, hbout⟩ := (Part.mem_map_iff _).1 hmem
    have hdom : (φ x).Dom := Part.dom_iff_mem.2 ⟨b, hbφ⟩
    have hg₀ : g₀ x = b := by
      simp only [g₀, dite_eq_left hdom]
      exact Part.get_eq_of_mem hbφ hdom
    simp only [Descriptive.Tree.initialSegment_def, List.getElem_ofFn, hg₀, hbout, beq_self_eq_true]
  have hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle :=
    isSigma_zero_mem_iff_turingReducible_encode_image.1
      (isSigma_zero_mem_evalnCheckTree X (Primrec.const c)
        (Primrec₂.mk (Primrec.beq.comp Primrec.fst (Primrec.encode.comp Primrec.snd))))
  obtain ⟨g, hgT, hgP⟩ := hP T hTinf hTX
  refine ⟨g, computableIn_bool_iff_turingReducible.2 hgP, fun x b hb => ?_⟩
  have hmem : encode b ∈ Code.eval X.oracle c x := hc ▸ (Part.mem_map_iff _).2 ⟨b, hb, rfl⟩
  exact encode_injective (beq_iff_eq.1 (evalnCheckTree_branch_spec hgT hmem)).symm

/-- `P` has PA degree over `X` if and only if `P` computes a total extension of every 2-valued
partial `X`-computable function [DM, Prop. 2.8.14, Thm. 2.8.25]. -/
theorem isPAOver_iff_forall_recursiveIn_exists_extension {P X : Set ℕ} :
    IsPAOver P X ↔ ∀ φ : ℕ →. Bool, RecursiveIn {X.oracle} φ →
      ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧ ∀ x b, b ∈ φ x → g x = b := by
  refine ⟨fun hP _ hφ => isPAOver_imp_forall_recursiveIn_exists_extension hP hφ, fun h => ?_⟩
  let dec : ℕ → Option Bool :=
    fun y => if y = 0 then some true else if y = 1 then some false else none
  have hdec : Partrec fun y : ℕ => (Part.ofOption (dec y)).map encode :=
    (Computable.ofOption (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const (some true))
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
        (Primrec.const (some false)) (Primrec.const none))).to_comp).map
      (Primrec.encode.comp Primrec.snd).to_comp.to₂
  let φ : ℕ →. Bool := fun e => (Code.eval X.oracle (ofNat Code e) e).bind (Part.ofOption ∘ dec)
  have hφ : RecursiveIn {X.oracle} φ := by
    refine RecursiveIn.iff_nat_map_encode.2
      (((Partrec.nat_iff.1 hdec).recursiveIn.comp X.recursiveIn_eval_diag).of_eq fun e => ?_)
    simp [φ, Part.map_bind]
  obtain ⟨g, hg_comp, hg_ext⟩ := h φ hφ
  refine isPAOver_iff_exists_computableIn_isDNC2.2 ⟨g, hg_comp, fun c hc => ?_⟩
  rw [← Code.encodeCode_eq] at hc
  cases hg : g (encode c)
  · have hmem : true ∈ φ (encode c) := by simp [φ, hc, hg, dec]
    exact Bool.noConfusion (hg.symm.trans (hg_ext (encode c) true hmem))
  · have hmem : false ∈ φ (encode c) := by simp [φ, hc, hg, dec]
    exact Bool.noConfusion (hg.symm.trans (hg_ext (encode c) false hmem))

private theorem isPAOver_imp_forall_isPi_one_select {P X : Set ℕ} (hP : IsPAOver P X)
    {p₀ p₁ : ℕ → Prop} (hp₀ : IsPi X 1 p₀) (hp₁ : IsPi X 1 p₁) (hcov : ∀ n, p₀ n ∨ p₁ n) :
    ∃ h : ℕ → Bool, ComputableIn {P.oracle} h ∧ ∀ n, if h n then p₁ n else p₀ n := by
  obtain ⟨b₀, hb₀, heq₀⟩ := isSigma_one_iff.1 (isSigma_not_iff.2 hp₀)
  obtain ⟨b₁, hb₁, heq₁⟩ := isSigma_one_iff.1 (isSigma_not_iff.2 hp₁)
  let φ : ℕ →. Bool := firstWitness (Function.curry b₁) (Function.curry b₀)
  have hφ : RecursiveIn {X.oracle} φ := recursiveIn_firstWitness hb₁ hb₀
  obtain ⟨h, hh_comp, hh_ext⟩ := isPAOver_imp_forall_recursiveIn_exists_extension hP hφ
  refine ⟨h, hh_comp, fun n => ?_⟩
  cases hn : h n
  · by_contra hnp0
    obtain ⟨m, hm⟩ := (heq₀ n).1 hnp0
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 (firstWitness_dom (b₀ := Function.curry b₁)
      (b₁ := Function.curry b₀) (a := n) (Or.inr ⟨m, hm⟩))
    cases w
    · obtain ⟨k, hk⟩ := mem_firstWitness_false hw
      exact (heq₁ n).2 ⟨k, hk⟩ ((hcov n).resolve_left hnp0)
    · exact Bool.noConfusion (hn.symm.trans (hh_ext n true hw))
  · by_contra hnp1
    obtain ⟨m, hm⟩ := (heq₁ n).1 hnp1
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 (firstWitness_dom (b₀ := Function.curry b₁)
      (b₁ := Function.curry b₀) (a := n) (Or.inl ⟨m, hm⟩))
    cases w
    · exact Bool.noConfusion (hn.symm.trans (hh_ext n false hw))
    · obtain ⟨k, hk⟩ := mem_firstWitness_true hw
      exact (heq₀ n).2 ⟨k, hk⟩ ((hcov n).resolve_right hnp1)

/-- `P` has PA degree over `X` if and only if `P` uniformly selects a true disjunct from every
covering pair of `Π⁰₁(X)` predicates [DM, Thm. 2.8.25]. -/
theorem isPAOver_iff_forall_isPi_one_select {P X : Set ℕ} :
    IsPAOver P X ↔ ∀ p₀ p₁ : ℕ → Prop, IsPi X 1 p₀ → IsPi X 1 p₁ → (∀ n, p₀ n ∨ p₁ n) →
      ∃ h : ℕ → Bool, ComputableIn {P.oracle} h ∧ ∀ n, if h n then p₁ n else p₀ n := by
  refine ⟨fun hP _ _ hp₀ hp₁ hcov => isPAOver_imp_forall_isPi_one_select hP hp₀ hp₁ hcov,
    fun hsel => isPAOver_iff_forall_recursiveIn_exists_extension.2 fun φ hφ => ?_⟩
  have hcov : ∀ n, ¬ (true ∈ φ n) ∨ ¬ (false ∈ φ n) := fun n => by
    by_cases ht : true ∈ φ n
    · exact Or.inr fun hf => Bool.noConfusion (Part.mem_unique ht hf)
    · exact Or.inl ht
  have hmem (b : Bool) : IsSigma X 1 fun n => b ∈ φ n :=
    (hφ.isSigma_one_mem_preimage (S := {b})
      (isSigma_zero_iff.2 ⟨(· == b),
        (Primrec.beq.comp Primrec.id (Primrec.const b)).computableIn,
        fun _ => by simp⟩).succ).of_eq fun _ => by simp [PFun.mem_preimage]
  obtain ⟨h, hh_comp, hh⟩ := hsel (fun n => ¬ true ∈ φ n) (fun n => ¬ false ∈ φ n)
    (isPi_not_iff.2 (hmem true)) (isPi_not_iff.2 (hmem false)) hcov
  refine ⟨h, hh_comp, fun x b hb => ?_⟩
  have hx := hh x
  cases b <;> cases hbx : h x <;> simp_all

/-- Every Turing jump `X.jump` has PA degree over `X`. -/
theorem isPAOver_jump (X : Set ℕ) : IsPAOver X.jump X := by
  have hs1 : IsSigma X 1 fun e : ℕ => Code.eval X.oracle (ofNat Code e) e = Part.some 0 :=
    ((RecursiveIn.iff_nat.2 X.recursiveIn_eval_diag).isSigma_one_mem_preimage (S := {0})
      (isSigma_zero_iff.2 ⟨(· == 0),
        (Primrec.beq.comp Primrec.id (Primrec.const 0)).computableIn,
        fun _ => by simp⟩).succ).of_eq fun e =>
      (PFun.mem_preimage _ {0} e).trans (by simp [Part.eq_some_iff])
  have hs0 : IsSigma X.jump 0 fun e : ℕ => Code.eval X.oracle (ofNat Code e) e = Part.some 0 :=
    isDelta_one_iff_isSigma_zero.1 (isDelta_two_iff_isDelta_one_jump.1 hs1.delta_succ)
  obtain ⟨f, hf_comp, hf⟩ := isSigma_zero_iff.1 hs0
  exact isPAOver_iff_exists_computableIn_isDNC2.2
    ⟨f, hf_comp, isDNC2_of_forall_iff_eval_eq_zero hf⟩

/-- For every oracle `X`, there exists a set `P` of PA degree over `X` satisfying
`(P.join X).jump ≤_T X.jump`. -/
theorem exists_isPAOver_jump_join_turingReducible_jump (X : Set ℕ) :
    ∃ P : Set ℕ, IsPAOver P X ∧ TuringReducible (P.join X).jump.oracle X.jump.oracle := by
  obtain ⟨f, hfT, hfj⟩ :=
    low_basis_theorem X (dnc2Tree X) (infinite_dnc2Tree X) (turingReducible_encode_dnc2Tree X)
  refine ⟨{n | f n = true}, ?_, hfj⟩
  exact isPAOver_iff_exists_computableIn_isDNC2.2
    ⟨f, computableIn_bool_iff_turingReducible.2 .rfl, isBranch_dnc2Tree_iff.1 hfT⟩

/-- Existence of a low PA degree over `∅`. -/
theorem exists_low_isPAOver_empty : ∃ P : Set ℕ, P.Low ∧ IsPAOver P ∅ := by
  obtain ⟨P, hPA, hlow⟩ := exists_isPAOver_jump_join_turingReducible_jump ∅
  exact ⟨P, Set.low_iff_jump_turingReducible.2
    ((Set.turingReducible_jump_jump Set.turingReducible_join_left).trans hlow), hPA⟩

end TauCeti.SecondOrderArithmetic
