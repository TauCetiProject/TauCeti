/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.SingleOracle.Stage.Relative
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree

/-!
# PA degrees, 2-valued DNC functions, and Scott set characterizations

A set `P : Set ℕ` has **PA degree over `X`** (`IsPAOver P X`) when `P` computes an infinite path
through every infinite `X`-computable binary tree. A total Boolean sequence `f : ℕ → Bool` is a
**2-valued diagonally non-computable function relative to `X`** (`IsDNC2 X f`) when for every
oracle program `c`, the diagonal evaluation `Code.eval X.oracle c c.encodeCode` does not converge
to `(f c.encodeCode).toNat`.

This file defines `IsPAOver` and `IsDNC2`, records their monotonicity, non-computability, and jump
witnesses, and proves the Jockusch–Soare–Simpson characterizations of `IsPAOver P X` via:

* computing a `DNC₂(X)` function (`isPAOver_iff_exists_computableIn_DNC2`);
* uniformly extending `0`/`1`-valued partial `X`-computable functions
  (`isPAOver_iff_exists_uniform_extension`);
* extending every `Bool`-valued partial `X`-computable function
  (`isPAOver_iff_forall_exists_extension`);
* uniformly selecting a true `Π⁰₁(X)` disjunct (`isPAOver_iff_exists_uniform_selector` and
  `isPAOver_iff_forall_exists_selector_of_isPi_one`);
* separating every disjoint pair of `Σ⁰₁(X)` sets (`isPAOver_iff_forall_exists_separating`).

It then deduces the corresponding characterizations of Scott sets as Turing ideals closed under PA
degrees, `DNC₂` functions, or separating sets for disjoint `Σ⁰₁` pairs.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsPAOver`: `P` has PA degree over `X`.
* `TauCeti.SecondOrderArithmetic.IsDNC2`: `f : ℕ → Bool` is 2-valued diagonally non-computable
  relative to `X`.

## Main results

* `TauCeti.SecondOrderArithmetic.isPAOver_jump`,
  `TauCeti.SecondOrderArithmetic.exists_computableIn_jump_isDNC2`: the jump `X'` is PA over `X`
  and computes a `DNC₂(X)` function.
* `TauCeti.SecondOrderArithmetic.IsPAOver.not_turingReducible`,
  `TauCeti.SecondOrderArithmetic.IsDNC2.not_computableIn`: no `X`-computable set is PA over `X`,
  and no `DNC₂(X)` function is computable in `X`.
* `TauCeti.SecondOrderArithmetic.isPAOver_iff_exists_computableIn_DNC2`: `P` is PA over `X` iff
  `P` computes a `DNC₂(X)` function.
* `TauCeti.SecondOrderArithmetic.isPAOver_iff_exists_uniform_extension`,
  `TauCeti.SecondOrderArithmetic.isPAOver_iff_forall_exists_extension`: extension
  characterizations of PA degrees.
* `TauCeti.SecondOrderArithmetic.isPAOver_iff_exists_uniform_selector`,
  `TauCeti.SecondOrderArithmetic.isPAOver_iff_forall_exists_selector_of_isPi_one`,
  `TauCeti.SecondOrderArithmetic.isPAOver_iff_forall_exists_separating`: `Π⁰₁` disjunct selection
  and `Σ⁰₁` separation characterizations of PA degrees.
* `TauCeti.SecondOrderArithmetic.isScottSet_iff_forall_exists_isPAOver`,
  `TauCeti.SecondOrderArithmetic.isScottSet_iff_forall_exists_isDNC2`,
  `TauCeti.SecondOrderArithmetic.isScottSet_iff_forall_exists_separating`: characterizations of
  Scott sets.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Proposition 2.8.14, Theorem 2.8.25, and Section 4.6.3.
* C. G. Jockusch, *Degrees of functions with no fixed points*, in *Logic, Methodology and
  Philosophy of Science VIII*, Stud. Logic Found. Math. 126, North-Holland, 1989, 191–201.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §VIII.2.
-/

public section

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy
open scoped Computability

namespace TauCeti.SecondOrderArithmetic

/-! ### PA degrees and 2-valued DNC functions -/

/-- `P` has **PA degree over `X`**: `P` computes an infinite path through every infinite
`X`-computable binary tree. -/
def IsPAOver (P X : Set ℕ) : Prop :=
  ∀ T : Set (List Bool), IsInfiniteBinaryTree T →
    TuringReducible (encodeTree T).oracle X.oracle →
    ∃ f : ℕ → Bool, IsPath f T ∧ TuringReducible (pathSet f).oracle P.oracle

/-- Unfolding characterization of `IsPAOver`. -/
theorem isPAOver_iff {P X : Set ℕ} :
    IsPAOver P X ↔ ∀ T : Set (List Bool), IsInfiniteBinaryTree T →
      TuringReducible (encodeTree T).oracle X.oracle →
      ∃ f : ℕ → Bool, IsPath f T ∧ TuringReducible (pathSet f).oracle P.oracle :=
  Iff.rfl

/-- `IsPAOver` is upward closed in the first argument and downward closed in the second. -/
theorem IsPAOver.mono {P Q X Y : Set ℕ} (hPX : IsPAOver P X)
    (hPQ : TuringReducible P.oracle Q.oracle) (hYX : TuringReducible Y.oracle X.oracle) :
    IsPAOver Q Y := fun T hT hTY =>
  let ⟨f, hf, hfP⟩ := hPX T hT (hTY.trans hYX)
  ⟨f, hf, hfP.trans hPQ⟩

/-- The Turing jump `X'` has PA degree over `X` (by the relativized Kleene basis theorem). -/
theorem isPAOver_jump (X : Set ℕ) : IsPAOver X.jump X :=
  fun _ hT hTc => hT.exists_isPath_turingReducible_jump hTc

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
the coded sets `pathSet f` of `DNC₂(X)` functions `f : ℕ → Bool`. -/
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
  rw [isDNC2_iff]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, Set.disjoint_left.2 fun i hif hi1 => ?_⟩
    · rw [mem_pathSet_iff]
      cases hfi : f i
      · exact False.elim (h (Code.ofNatCode i) (by simpa [hfi, Part.eq_some_iff] using hi))
      · rfl
    · rw [mem_pathSet_iff] at hif
      exact h (Code.ofNatCode i) (by simpa [hif, Part.eq_some_iff] using hi1)
  · rintro ⟨hsub, hdisj⟩ c hc
    cases hfc : f c.encodeCode with
    | false =>
      have hmem : c.encodeCode ∈ pathSet f := hsub (by simpa [hfc, Part.eq_some_iff] using hc)
      rw [mem_pathSet_iff, hfc] at hmem
      cases hmem
    | true =>
      have hmem : c.encodeCode ∈ pathSet f := mem_pathSet_iff.2 hfc
      exact Set.disjoint_left.1 hdisj hmem (by simpa [hfc, Part.eq_some_iff] using hc)

/-- No `DNC₂(X)` function is computable in `X`. -/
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

/-- Every set of PA degree over `X` computes a `DNC₂(X)` function. -/
theorem IsPAOver.exists_computableIn_isDNC2 {P X : Set ℕ} (hPX : IsPAOver P X) :
    ∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f := by
  obtain ⟨T, hinf, hred, hbr⟩ :=
    exists_turingReducible_infinite_tree_bool_isBranch_iff_eval_ne X
  obtain ⟨f, hf, hfP⟩ := hPX (T : Set (List Bool))
    (isInfiniteTree_iff.2 ⟨isTree_def.2 T.prop, hinf⟩) (by rwa [encodeTree_def])
  refine ⟨f, (turingReducible_pathSet_iff_computableIn f P).1 hfP, ?_⟩
  exact isDNC2_iff.2 ((hbr f).1 ((isPath_iff_isBranch (isTree_def.2 T.prop)).1 hf))

/-- The Turing jump `X'` computes a `DNC₂(X)` function. -/
theorem exists_computableIn_jump_isDNC2 (X : Set ℕ) :
    ∃ f : ℕ → Bool, ComputableIn {X.jump.oracle} f ∧ IsDNC2 X f :=
  (isPAOver_jump X).exists_computableIn_isDNC2

/-- No set Turing reducible to `X` has PA degree over `X`. -/
theorem IsPAOver.not_turingReducible {P X : Set ℕ} (hPX : IsPAOver P X) :
    ¬ TuringReducible P.oracle X.oracle := by
  intro h
  obtain ⟨f, hf, hdnc⟩ := (hPX.mono h (TuringReducible.refl _)).exists_computableIn_isDNC2
  exact hdnc.not_computableIn hf

/-! ### Equivalences characterizing `IsPAOver` -/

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
  have hne := hdnc (c.fixInput n)
  rw [Code.eval_fixInput, Part.eq_some_iff.2 hb] at hne
  have henc : (c.fixInput n).encodeCode = c.haltingIndex n := by
    rw [← Code.encodeCode_eq, ← Code.ofNat_haltingIndex c n, Denumerable.encode_ofNat]
  rw [henc] at hne
  cases b <;> cases hfn : f (c.haltingIndex n) <;> simp_all

/-- A `P`-computable `DNC₂(X)` function extends every `Bool`-valued partial `X`-computable
function to a `P`-computable total function. -/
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

private theorem exists_uniform_selector_of_isDNC2 {P X : Set ℕ} {f : ℕ → Bool}
    (hf : ComputableIn {P.oracle} f) (hdnc : IsDNC2 X f) :
    ∃ h : Code × Code × ℕ → Bool, ComputableIn {P.oracle} h ∧
      ∀ c₀ c₁ n, (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
        (h (c₀, c₁, n) = false → ¬ (Code.eval X.oracle c₀ n).Dom) ∧
        (h (c₀, c₁, n) = true → ¬ (Code.eval X.oracle c₁ n).Dom) := by
  let step : Code × Code × ℕ → ℕ → Option Bool := fun p s =>
    bif (Code.evalStage (Code.setAnswers X) s p.1 p.2.2).isSome then some true
    else bif (Code.evalStage (Code.setAnswers X) s p.2.1 p.2.2).isSome then some false else none
  have hX : ComputableIn₂ {X.oracle} (fun (_ : Unit) z => Code.setAnswers X z) :=
    ((Primrec.option_some.computableIn.comp X.computableIn_indicator).of_eq fun z =>
      congrArg Part.some (Code.setAnswers_apply X z).symm).comp ComputableIn.snd
  have hev (sel : Code × Code × ℕ → Code) (hsel : Primrec sel) :
      ComputableIn {X.oracle} fun q : (Code × Code × ℕ) × ℕ =>
        (Code.evalStage (Code.setAnswers X) q.2 (sel q.1) q.1.2.2).isSome :=
    Primrec.option_isSome.computableIn.comp <| (Code.computableIn_evalStage hX).comp <|
      (ComputableIn.const ()).pair <| ComputableIn.snd.pair <|
        (hsel.comp Primrec.fst).computableIn.pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).computableIn
  have hstep : ComputableIn₂ {X.oracle} step :=
    (Primrec.cond Primrec.fst (Primrec.const (some true))
      (Primrec.cond Primrec.snd (Primrec.const (some false))
        (Primrec.const (none : Option Bool)))).computableIn.comp
      ((hev (fun p => p.1) Primrec.fst).pair (hev (fun p => p.2.1) (Primrec.fst.comp Primrec.snd)))
  obtain ⟨h, hh, hhext⟩ := hdnc.exists_extension hf (RecursiveIn.rfindOpt hstep)
  have hσ : ∀ z y, Code.setAnswers X z = some y ↔ y ∈ X.oracle z := fun _ _ => by
    simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm]
  have hnone {c : Code} {n s : ℕ} (hnd : ¬ (Code.eval X.oracle c n).Dom) :
      Code.evalStage (Code.setAnswers X) s c n = none := by
    cases hc : Code.evalStage (Code.setAnswers X) s c n with
    | none => rfl
    | some d => exact (hnd (Part.dom_iff_mem.2
        ⟨d.output, Code.evalStage_sound hc fun z _ y hy => (hσ z y).1 hy⟩)).elim
  have hforce (c₀ c₁ : Code) (n : ℕ) {val : Bool} (hsome : ∃ s, step (c₀, c₁, n) s = some val)
      (honly : ∀ s b, step (c₀, c₁, n) s = some b → b = val) : h (c₀, c₁, n) = val := by
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 (Nat.rfindOpt_dom.2 (let ⟨s, hs⟩ := hsome; ⟨s, val, hs⟩))
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hb
    exact hhext _ _ ((honly s b hs) ▸ hb)
  refine ⟨h, hh, fun c₀ c₁ n hdisj => ⟨fun hfalse hdom₀ => ?_, fun htrue hdom₁ => ?_⟩⟩
  · obtain ⟨s₀, _, hd₀, -⟩ := (Code.mem_eval_iff_exists_evalStage hσ).1
      (Part.dom_iff_mem.1 hdom₀).choose_spec
    exact Bool.false_ne_true (hfalse.symm.trans <|
      hforce c₀ c₁ n (val := true) ⟨s₀, by simp [step, hd₀]⟩ fun s b hs => by
        dsimp only [step] at hs; rw [hnone (hdisj.resolve_left (not_not.2 hdom₀))] at hs
        cases h0 : Code.evalStage (Code.setAnswers X) s c₀ n with
        | none => simp [h0] at hs
        | some _ => simpa [h0] using hs)
  · obtain ⟨s₁, _, hd₁, -⟩ := (Code.mem_eval_iff_exists_evalStage hσ).1
      (Part.dom_iff_mem.1 hdom₁).choose_spec
    have h0 := fun s => hnone (s := s) (hdisj.resolve_right (not_not.2 hdom₁))
    exact Bool.false_ne_true ((hforce c₀ c₁ n (val := false) ⟨s₁, by simp [step, h0 s₁, hd₁]⟩
      fun s b hs => by
        dsimp only [step] at hs; rw [h0 s] at hs
        cases h1 : Code.evalStage (Code.setAnswers X) s c₁ n with
        | none => simp [h1] at hs
        | some _ => simpa [h1] using hs).symm.trans htrue)

private theorem isPAOver_of_exists_uniform_selector {P X : Set ℕ}
    (h : Code × Code × ℕ → Bool) (hh : ComputableIn {P.oracle} h)
    (hspec : ∀ c₀ c₁ n, (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
      (h (c₀, c₁, n) = false → ¬ (Code.eval X.oracle c₀ n).Dom) ∧
      (h (c₀, c₁, n) = true → ¬ (Code.eval X.oracle c₁ n).Dom)) :
    IsPAOver P X := by
  intro T hT hTc
  have hpi : IsPi X 1 (IsExtendable T) := isPi_one_isExtendable hTc
  have hsig (b : Bool) : IsSigma X 1 (fun σ : List Bool => ¬ IsExtendable T (σ ++ [b])) :=
    isSigma_not_iff.2 (hpi.preimage (Primrec.list_concat.comp Primrec.id
      (Primrec.const b)).computableIn)
  obtain ⟨c₀, hc₀⟩ := isSigma_one_iff_exists_code.1 (hsig false)
  obtain ⟨c₁, hc₁⟩ := isSigma_one_iff_exists_code.1 (hsig true)
  let nextBit : List Bool → Bool := fun σ => h (c₀, c₁, Encodable.encode σ)
  let pref : ℕ → List Bool := Nat.rec [] fun _ σ => σ ++ [nextBit σ]
  let f : ℕ → Bool := fun n => nextBit (pref n)
  have hpref_ext : ∀ n, IsExtendable T (pref n) := fun n => by
    induction n with
    | zero => exact hT.isExtendable_nil (isFinitelyBranching_of_finite T)
    | succ n ih =>
      have hdisj : ¬ (Code.eval X.oracle c₀ (Encodable.encode (pref n))).Dom ∨
          ¬ (Code.eval X.oracle c₁ (Encodable.encode (pref n))).Dom :=
        (hT.isTree.isExtendable_append_singleton_or ih).imp
          (fun h0 hd => (hc₀ (pref n)).2 hd h0) (fun h1 hd => (hc₁ (pref n)).2 hd h1)
      have ⟨hs0, hs1⟩ := hspec c₀ c₁ (Encodable.encode (pref n)) hdisj
      dsimp only [pref]
      cases hb : nextBit (pref n) with
      | false => exact not_not.1 fun hnot => hs0 hb ((hc₀ (pref n)).1 hnot)
      | true => exact not_not.1 fun hnot => hs1 hb ((hc₁ (pref n)).1 hnot)
  have hpref_seg : ∀ n, pref n = Descriptive.Tree.initialSegment f n := fun n => by
    induction n with
    | zero => exact (Descriptive.Tree.initialSegment_zero f).symm
    | succ n ih => rw [Descriptive.Tree.initialSegment_succ, ← ih]
  have hnext : ComputableIn {P.oracle} nextBit :=
    hh.comp ((ComputableIn.const c₀).pair
      ((ComputableIn.const c₁).pair Primrec.encode.computableIn))
  have hstep : ComputableIn₂ {P.oracle} fun (_ : ℕ) (p : ℕ × List Bool) =>
      p.2 ++ [nextBit p.2] :=
    Primrec.list_concat.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair
        (hnext.comp (ComputableIn.snd.comp ComputableIn.snd)))
  have hpref : ComputableIn {P.oracle} pref :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const ([] : List Bool)) hstep
  exact ⟨f, isPath_iff.2 fun n => hpref_seg n ▸ (hpref_ext n).mem,
    (turingReducible_pathSet_iff_computableIn f P).2 (hnext.comp hpref)⟩

/-- `P` has PA degree over `X` if and only if `P` computes a 2-valued `X`-DNC function
(Dzhafarov–Mummert, Theorem 2.8.25). -/
theorem isPAOver_iff_exists_computableIn_DNC2 (P X : Set ℕ) :
    IsPAOver P X ↔ ∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f :=
  ⟨IsPAOver.exists_computableIn_isDNC2, fun ⟨_, hf, hdnc⟩ =>
    let ⟨h, hh, hspec⟩ := exists_uniform_selector_of_isDNC2 hf hdnc
    isPAOver_of_exists_uniform_selector h hh hspec⟩

/-- If `P` has PA degree over `X`, then every `Bool`-valued partial `X`-computable function
extends to a total `P`-computable function. -/
theorem IsPAOver.exists_extension {α : Type*} [Primcodable α] {P X : Set ℕ} (hPX : IsPAOver P X)
    {ψ : α →. Bool} (hψ : RecursiveIn {X.oracle} ψ) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧ ∀ a b, b ∈ ψ a → g a = b :=
  let ⟨_, hf, hdnc⟩ := hPX.exists_computableIn_isDNC2
  hdnc.exists_extension hf hψ

/-- `P` has PA degree over `X` if and only if there is a `P`-computable total function extending
the `0`/`1`-valued partial evaluations of all `X`-oracle programs. -/
theorem isPAOver_iff_exists_uniform_extension (P X : Set ℕ) :
    IsPAOver P X ↔ ∃ g : Code × ℕ → Bool, ComputableIn {P.oracle} g ∧
      ∀ (c : Code) (n : ℕ) (b : Bool), b.toNat ∈ Code.eval X.oracle c n → g (c, n) = b := by
  constructor
  · intro hPX
    obtain ⟨f, hf, hdnc⟩ := hPX.exists_computableIn_isDNC2
    exact hdnc.exists_uniform_extension hf
  · rintro ⟨g, hg, hext⟩
    refine (isPAOver_iff_exists_computableIn_DNC2 P X).2
      ⟨fun n => !(g (Code.ofNatCode n, n)),
        Primrec.not.computableIn.comp
          (hg.comp ((Code.ofNatCode_eq ▸ Primrec.ofNat Code).pair Primrec.id).computableIn),
        isDNC2_iff.2 fun c hc => ?_⟩
    rw [Code.ofNatCode_encodeCode] at hc
    exact Bool.not_ne_self _ (hext c c.encodeCode (!(g (c, c.encodeCode)))
      (hc ▸ Part.mem_some _)).symm

/-- `P` has PA degree over `X` if and only if every `Bool`-valued partial `X`-computable
function on `ℕ` extends to a total `P`-computable function. -/
theorem isPAOver_iff_forall_exists_extension (P X : Set ℕ) :
    IsPAOver P X ↔ ∀ ψ : ℕ →. Bool, RecursiveIn {X.oracle} ψ →
      ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧ ∀ n b, b ∈ ψ n → g n = b := by
  constructor
  · intro hPX ψ hψ
    exact hPX.exists_extension hψ
  · intro hall
    let ψ : ℕ →. Bool := fun n =>
      (Code.eval X.oracle (Code.ofNatCode n) n).map fun v => decide (v = 0)
    have hψ : RecursiveIn {X.oracle} ψ := by
      have hprim : Nat.Primrec fun v : ℕ => Encodable.encode (decide (v = 0)) :=
        Primrec.nat_iff.1 <|
          Primrec.encode.comp (Primrec.eq.decide.comp Primrec.id (Primrec.const 0))
      refine (Nat.RecursiveIn.map_primrec (Code.ofNatCode_eq ▸ X.recursiveIn_eval_diag) hprim).of_eq
        fun n => ?_
      simp [ψ, Part.map_map, Function.comp_def]
    obtain ⟨g, hg, hge⟩ := hall ψ hψ
    refine (isPAOver_iff_exists_computableIn_DNC2 P X).2 ⟨g, hg, isDNC2_iff.2 fun c hc => ?_⟩
    have hmem : decide ((g c.encodeCode).toNat = 0) ∈ ψ c.encodeCode :=
      (Part.mem_map_iff _).2 ⟨(g c.encodeCode).toNat, by
        rw [Code.ofNatCode_encodeCode, hc]; exact Part.mem_some _, rfl⟩
    have heq := hge c.encodeCode _ hmem
    cases hb : g c.encodeCode <;> simp [hb] at heq

/-- `P` has PA degree over `X` if and only if there is a `P`-computable function uniformly
selecting a diverging program from any pair of `X`-oracle programs not both halting on the same
input. -/
theorem isPAOver_iff_exists_uniform_selector (P X : Set ℕ) :
    IsPAOver P X ↔ ∃ h : Code × Code × ℕ → Bool, ComputableIn {P.oracle} h ∧
      ∀ c₀ c₁ n, (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
        (h (c₀, c₁, n) = false → ¬ (Code.eval X.oracle c₀ n).Dom) ∧
        (h (c₀, c₁, n) = true → ¬ (Code.eval X.oracle c₁ n).Dom) :=
  ⟨fun hPX =>
    let ⟨_, hf, hdnc⟩ := hPX.exists_computableIn_isDNC2
    exists_uniform_selector_of_isDNC2 hf hdnc,
   fun ⟨h, hh, hspec⟩ => isPAOver_of_exists_uniform_selector h hh hspec⟩

/-- If `P` has PA degree over `X`, then for any two `Π⁰₁(X)` predicates whose disjunction holds
everywhere, there is a `P`-computable Boolean selector picking a true disjunct at each input. -/
theorem IsPAOver.exists_selector_of_isPi_one {α : Type*} [Primcodable α] {P X : Set ℕ}
    (hPX : IsPAOver P X) {φ₀ φ₁ : α → Prop} (h₀ : IsPi X 1 φ₀) (h₁ : IsPi X 1 φ₁)
    (hdisj : ∀ a, φ₀ a ∨ φ₁ a) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧
      ∀ a, (g a = false → φ₀ a) ∧ (g a = true → φ₁ a) := by
  obtain ⟨h, hh, hspec⟩ := (isPAOver_iff_exists_uniform_selector P X).1 hPX
  obtain ⟨c₀, hc₀⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 h₀)
  obtain ⟨c₁, hc₁⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 h₁)
  refine ⟨fun a => h (c₀, c₁, Encodable.encode a),
    hh.comp ((ComputableIn.const c₀).pair
      ((ComputableIn.const c₁).pair Primrec.encode.computableIn)), fun a => ?_⟩
  have hd : ¬ (Code.eval X.oracle c₀ (Encodable.encode a)).Dom ∨
      ¬ (Code.eval X.oracle c₁ (Encodable.encode a)).Dom := by
    rcases hdisj a with h0 | h1
    · exact Or.inl fun hd => ((hc₀ a).2 hd) h0
    · exact Or.inr fun hd => ((hc₁ a).2 hd) h1
  have ⟨hs0, hs1⟩ := hspec c₀ c₁ (Encodable.encode a) hd
  exact ⟨fun hf => not_not.1 fun hna => hs0 hf ((hc₀ a).1 hna),
    fun ht => not_not.1 fun hna => hs1 ht ((hc₁ a).1 hna)⟩

/-- `P` has PA degree over `X` if and only if every disjoint pair of `Σ⁰₁(X)` sets admits a
`P`-computable separating set. -/
theorem isPAOver_iff_forall_exists_separating (P X : Set ℕ) :
    IsPAOver P X ↔ ∀ A B : Set ℕ, IsSigma X 1 (· ∈ A) → IsSigma X 1 (· ∈ B) → Disjoint A B →
      ∃ S : Set ℕ, TuringReducible S.oracle P.oracle ∧ A ⊆ S ∧ Disjoint S B := by
  constructor
  · intro hPX A B hA hB hAB
    obtain ⟨T, hinf, hred, hbr⟩ :=
      exists_infinite_tree_bool_isBranch_iff_separates_of_isSigma_one hA hB hAB
    obtain ⟨f, hf, hfP⟩ := hPX (T : Set (List Bool))
      (isInfiniteTree_iff.2 ⟨isTree_def.2 T.prop, hinf⟩) (by rwa [encodeTree_def])
    have ⟨hsub, hdisj⟩ := (hbr f).1 ((isPath_iff_isBranch (isTree_def.2 T.prop)).1 hf)
    exact ⟨pathSet f, hfP, by rwa [pathSet_def], by rwa [pathSet_def]⟩
  · intro hsep
    obtain ⟨A, B, hA, hB, hAB, hiff⟩ := exists_disjoint_isSigma_one_isDNC2_iff_separates X
    obtain ⟨Y, hYP, hAY, hYB⟩ := hsep A B hA hB hAB
    classical
    let f : ℕ → Bool := fun n => decide (n ∈ Y)
    have hpf : pathSet f = Y := Set.ext fun n => by simp [f, mem_pathSet_iff]
    refine (isPAOver_iff_exists_computableIn_DNC2 P X).2
      ⟨f, (turingReducible_pathSet_iff_computableIn f P).1 (hpf ▸ hYP),
        (hiff f).2 (hpf.symm ▸ ⟨hAY, hYB⟩)⟩

/-- `P` has PA degree over `X` if and only if every everywhere-true disjunction of two `Π⁰₁(X)`
predicates on `ℕ` admits a `P`-computable selector picking a true disjunct. -/
theorem isPAOver_iff_forall_exists_selector_of_isPi_one (P X : Set ℕ) :
    IsPAOver P X ↔ ∀ φ₀ φ₁ : ℕ → Prop, IsPi X 1 φ₀ → IsPi X 1 φ₁ → (∀ n, φ₀ n ∨ φ₁ n) →
      ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧
        ∀ n, (g n = false → φ₀ n) ∧ (g n = true → φ₁ n) := by
  constructor
  · intro hPX φ₀ φ₁ h₀ h₁ hd
    exact hPX.exists_selector_of_isPi_one h₀ h₁ hd
  · intro hsel
    refine (isPAOver_iff_forall_exists_separating P X).2 fun A B hA hB hAB => ?_
    obtain ⟨g, hg, hgs⟩ := hsel (· ∉ A) (· ∉ B) (isPi_not_iff.2 hA) (isPi_not_iff.2 hB)
      fun n => (em (n ∈ A)).elim (fun hnA => Or.inr fun hnB => Set.disjoint_left.1 hAB hnA hnB)
        Or.inl
    refine ⟨pathSet g, (turingReducible_pathSet_iff_computableIn g P).2 hg, ?_, ?_⟩
    · intro n hnA
      rw [mem_pathSet_iff]
      by_contra hng
      exact (hgs n).1 (Bool.eq_false_iff.2 hng) hnA
    · exact Set.disjoint_left.2 fun n hnS hnB => (hgs n).2 (mem_pathSet_iff.1 hnS) hnB

/-! ### Characterizations of Scott sets -/

/-- A collection of sets is a Scott set if and only if it is a Turing ideal containing a PA
degree over each of its members. -/
theorem isScottSet_iff_forall_exists_isPAOver {S : Set (Set ℕ)} :
    IsScottSet S ↔ IsTuringIdeal S ∧ ∀ X ∈ S, ∃ P ∈ S, IsPAOver P X := by
  constructor
  · intro hS
    refine ⟨hS.toIsTuringIdeal, fun X hX => ?_⟩
    obtain ⟨T, hinf, hred, hbr⟩ :=
      exists_turingReducible_infinite_tree_bool_isBranch_iff_eval_ne X
    obtain ⟨f, hf, hfS⟩ := hS.exists_isBranch hinf
      (hS.mem_of_turingReducible hX (by rwa [encodeTree_def]))
    refine ⟨pathSet f, hfS, (isPAOver_iff_exists_computableIn_DNC2 (pathSet f) X).2
      ⟨f, (turingReducible_pathSet_iff_computableIn f (pathSet f)).1 (TuringReducible.refl _),
        isDNC2_iff.2 ((hbr f).1 hf)⟩⟩
  · rintro ⟨hId, hPA⟩
    refine isScottSet_iff.2 ⟨hId, fun {T} hT hTS => ?_⟩
    obtain ⟨P, hPS, hP⟩ := hPA (encodeTree T) hTS
    obtain ⟨f, hf, hfP⟩ := hP T hT (TuringReducible.refl _)
    exact ⟨f, hf, hId.mem_of_turingReducible hPS hfP⟩

/-- A collection of sets is a Scott set if and only if it is a Turing ideal containing the coded
set of a `DNC₂(X)` function for each of its members `X`. -/
theorem isScottSet_iff_forall_exists_isDNC2 {S : Set (Set ℕ)} :
    IsScottSet S ↔ IsTuringIdeal S ∧ ∀ X ∈ S, ∃ f : ℕ → Bool, IsDNC2 X f ∧ pathSet f ∈ S := by
  rw [isScottSet_iff_forall_exists_isPAOver]
  refine and_congr_right fun hId => forall₂_congr fun X _ => ?_
  constructor
  · rintro ⟨P, hPS, hPA⟩
    obtain ⟨f, hf, hdnc⟩ := hPA.exists_computableIn_isDNC2
    exact ⟨f, hdnc, hId.mem_of_turingReducible hPS
      ((turingReducible_pathSet_iff_computableIn f P).2 hf)⟩
  · rintro ⟨f, hdnc, hfS⟩
    exact ⟨pathSet f, hfS, (isPAOver_iff_exists_computableIn_DNC2 (pathSet f) X).2
      ⟨f, (turingReducible_pathSet_iff_computableIn f (pathSet f)).1 (TuringReducible.refl _),
        hdnc⟩⟩

/-- A collection of sets is a Scott set if and only if it is a Turing ideal closed under
separating disjoint pairs of `Σ⁰₁(X)` sets for every `X` in the ideal. -/
theorem isScottSet_iff_forall_exists_separating {S : Set (Set ℕ)} :
    IsScottSet S ↔ IsTuringIdeal S ∧
      ∀ X ∈ S, ∀ A B : Set ℕ, IsSigma X 1 (· ∈ A) → IsSigma X 1 (· ∈ B) → Disjoint A B →
        ∃ Y ∈ S, A ⊆ Y ∧ Disjoint Y B := by
  constructor
  · intro hS
    obtain ⟨hId, hPA⟩ := isScottSet_iff_forall_exists_isPAOver.1 hS
    refine ⟨hId, fun X hX A B hA hB hAB => ?_⟩
    obtain ⟨P, hPS, hP⟩ := hPA X hX
    obtain ⟨Y, hYP, hAY, hYB⟩ := (isPAOver_iff_forall_exists_separating P X).1 hP A B hA hB hAB
    exact ⟨Y, hId.mem_of_turingReducible hPS hYP, hAY, hYB⟩
  · rintro ⟨hId, hsep⟩
    refine isScottSet_iff_forall_exists_isDNC2.2 ⟨hId, fun X hX => ?_⟩
    obtain ⟨A, B, hA, hB, hAB, hiff⟩ := exists_disjoint_isSigma_one_isDNC2_iff_separates X
    obtain ⟨Y, hYS, hAY, hYB⟩ := hsep X hX A B hA hB hAB
    classical
    let f : ℕ → Bool := fun n => decide (n ∈ Y)
    have hpf : pathSet f = Y := Set.ext fun n => by simp [f, mem_pathSet_iff]
    exact ⟨f, (hiff f).2 (hpf.symm ▸ ⟨hAY, hYB⟩), hpf.symm ▸ hYS⟩

end TauCeti.SecondOrderArithmetic
