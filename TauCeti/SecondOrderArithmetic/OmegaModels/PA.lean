/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.SecondOrderArithmetic.OmegaModels.DNC
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.Computability.SingleOracle.Race
import TauCeti.Computability.SingleOracle.Relative
import TauCeti.Computability.SingleOracle.Stage.Relative
import TauCeti.Computability.Staged.Race.Relative
import TauCeti.SecondOrderArithmetic.OmegaModels.KleeneTree

/-!
# PA degrees, 2-valued DNC functions, and Scott set characterizations

A set `P : Set ℕ` has **PA degree over `X`** (`IsPAOver P X`) when `P` computes an infinite path
through every infinite `X`-computable binary tree. A total Boolean sequence `f : ℕ → Bool` is a
**2-valued diagonally non-computable function relative to `X`** (`IsDNC2 X f`, defined in
`TauCeti.SecondOrderArithmetic.OmegaModels.DNC` and re-exported here) when for every oracle
program `c`, the diagonal evaluation `Code.eval X.oracle c c.encodeCode` does not converge to
`(f c.encodeCode).toNat`.

This file defines `IsPAOver`, records monotonicity of `IsPAOver`, the strict degree comparison
(`X ≤ᵀ P` and `P ≰ᵀ X`), and jump witnesses for both `IsPAOver` and `IsDNC2`, and proves the
Jockusch–Soare–Simpson characterizations of `IsPAOver P X` via:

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

## Main results

* `TauCeti.SecondOrderArithmetic.isPAOver_jump`,
  `TauCeti.SecondOrderArithmetic.exists_computableIn_jump_isDNC2`: the jump `X'` is PA over `X`
  and computes a `DNC₂(X)` function.
* `TauCeti.SecondOrderArithmetic.IsPAOver.turingReducible`,
  `TauCeti.SecondOrderArithmetic.IsPAOver.not_turingReducible`,
  `TauCeti.SecondOrderArithmetic.IsPAOver.exists_between`: every set of PA degree over `X`
  computes `X`, no `X`-computable set is PA over `X`, and PA degrees are dense.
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

## Implementation notes

The selector-based greedy prefix construction in `isPAOver_of_exists_uniform_selector` adapts
`IsInfiniteTree.isExtendable_leftmostPrefix` from
`TauCeti/SecondOrderArithmetic/OmegaModels/Tree.lean` and reuses
`ComputableIn.nat_rec_append_singleton` from `TauCeti/Computability/RecursiveIn.lean`.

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
@[simp]
theorem isPAOver_jump (X : Set ℕ) : IsPAOver X.jump X :=
  fun _ hT hTc => hT.exists_isPath_turingReducible_jump hTc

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

private theorem exists_uniform_selector_of_isDNC2 {P X : Set ℕ} {f : ℕ → Bool}
    (hf : ComputableIn {P.oracle} f) (hdnc : IsDNC2 X f) :
    ∃ h : Code × Code × ℕ → Bool, ComputableIn {P.oracle} h ∧
      ∀ c₀ c₁ n, (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
        (h (c₀, c₁, n) = false → ¬ (Code.eval X.oracle c₀ n).Dom) ∧
        (h (c₀, c₁, n) = true → ¬ (Code.eval X.oracle c₁ n).Dom) := by
  let step : Code × Code × ℕ → ℕ → Option Bool := fun p s =>
    (Code.raceStage (Code.setAnswers X) s p.1 p.2.1 p.2.2).map Sum.isLeft
  have hX : ComputableIn₂ {X.oracle} (fun (_ : Unit) z => Code.setAnswers X z) :=
    ((Primrec.option_some.computableIn.comp X.computableIn_indicator).of_eq fun z =>
      congrArg Part.some (Code.setAnswers_apply X z).symm).comp ComputableIn.snd
  have hev (sel : Code × Code × ℕ → Code) (hsel : Primrec sel) :
      ComputableIn₂ {X.oracle} fun p s => Code.evalStage (Code.setAnswers X) s (sel p) p.2.2 :=
    (Code.computableIn_evalStage hX).comp <|
      (ComputableIn.const ()).pair <| ComputableIn.snd.pair <|
        (hsel.comp Primrec.fst).computableIn.pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).computableIn
  have hrace : ComputableIn₂ {X.oracle} fun (p : Code × Code × ℕ) s =>
      Code.raceStage (Code.setAnswers X) s p.1 p.2.1 p.2.2 :=
    (Staged.computableIn₂_race (hev (fun p => p.1) Primrec.fst)
      (hev (fun p => p.2.1) (Primrec.fst.comp Primrec.snd))).of_eq fun ⟨p, s⟩ =>
      congrArg Part.some (Code.raceStage_def _ _ _ _ _).symm
  have hmap : Primrec (Option.map (@Sum.isLeft Code.Halt Code.Halt)) :=
    Primrec.option_map Primrec.id <|
      (Primrec.sumCasesOn Primrec.snd (Primrec₂.const true) (Primrec₂.const false)).of_eq
        fun ⟨_, z⟩ => by cases z <;> rfl
  have hstep : ComputableIn₂ {X.oracle} step := hmap.computableIn.comp hrace
  obtain ⟨h, hh, hhext⟩ := hdnc.exists_extension hf (RecursiveIn.rfindOpt hstep)
  have hσ : ∀ z y, Code.setAnswers X z = some y ↔ y ∈ X.oracle z := fun _ _ => by
    simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm]
  refine ⟨h, hh, fun c₀ c₁ n hdisj => ?_⟩
  by_cases hdom : (Code.eval X.oracle c₀ n).Dom ∨ (Code.eval X.oracle c₁ n).Dom
  · obtain ⟨s₀, z₀, hz₀⟩ := (Code.exists_raceStage_eq_some_iff hσ).2 hdom
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1
      ((Nat.rfindOpt_dom (f := step (c₀, c₁, n))).2 ⟨s₀, z₀.isLeft, by simp [step, hz₀]⟩)
    have hhb : h (c₀, c₁, n) = b := hhext _ _ hb
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hb
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hs
    have hsound := Code.raceStage_sound (fun q _ y hy => (hσ q y).1 hy) hz
    cases z with
    | inl a =>
      have hd₀ : (Code.eval X.oracle c₀ n).Dom := Part.dom_iff_mem.2 ⟨a.output, hsound⟩
      exact ⟨fun hf => (Bool.false_ne_true (hf.symm.trans hhb)).elim,
        fun _ => hdisj.resolve_left (not_not.2 hd₀)⟩
    | inr a =>
      have hd₁ : (Code.eval X.oracle c₁ n).Dom := Part.dom_iff_mem.2 ⟨a.output, hsound⟩
      exact ⟨fun _ => hdisj.resolve_right (not_not.2 hd₁),
        fun ht => (Bool.false_ne_true (hhb.symm.trans ht)).elim⟩
  · push Not at hdom
    exact ⟨fun _ => hdom.1, fun _ => hdom.2⟩

private theorem exists_selector_of_uniform_selector {α : Type*} [Primcodable α] {P X : Set ℕ}
    {h : Code × Code × ℕ → Bool} (hh : ComputableIn {P.oracle} h)
    (hspec : ∀ c₀ c₁ n, (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
      (h (c₀, c₁, n) = false → ¬ (Code.eval X.oracle c₀ n).Dom) ∧
      (h (c₀, c₁, n) = true → ¬ (Code.eval X.oracle c₁ n).Dom))
    {φ₀ φ₁ : α → Prop} (h₀ : IsPi X 1 φ₀) (h₁ : IsPi X 1 φ₁) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧
      ∀ a, (φ₀ a ∨ φ₁ a) → (g a = false → φ₀ a) ∧ (g a = true → φ₁ a) := by
  obtain ⟨c₀, hc₀⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 h₀)
  obtain ⟨c₁, hc₁⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 h₁)
  refine ⟨fun a => h (c₀, c₁, Encodable.encode a),
    hh.comp ((ComputableIn.const c₀).pair
      ((ComputableIn.const c₁).pair Primrec.encode.computableIn)), fun a hdisj => ?_⟩
  have hd : ¬ (Code.eval X.oracle c₀ (Encodable.encode a)).Dom ∨
      ¬ (Code.eval X.oracle c₁ (Encodable.encode a)).Dom :=
    hdisj.imp (fun h0 hd => (hc₀ a).2 hd h0) (fun h1 hd => (hc₁ a).2 hd h1)
  have ⟨hs0, hs1⟩ := hspec c₀ c₁ (Encodable.encode a) hd
  exact ⟨fun hf => not_not.1 fun hna => hs0 hf ((hc₀ a).1 hna),
    fun ht => not_not.1 fun hna => hs1 ht ((hc₁ a).1 hna)⟩

-- Adapts `IsInfiniteTree.isExtendable_leftmostPrefix` from
-- `TauCeti/SecondOrderArithmetic/OmegaModels/Tree.lean` and reuses
-- `ComputableIn.nat_rec_append_singleton` from `TauCeti/Computability/RecursiveIn.lean`.
private theorem isPAOver_of_exists_uniform_selector {P X : Set ℕ}
    (h : Code × Code × ℕ → Bool) (hh : ComputableIn {P.oracle} h)
    (hspec : ∀ c₀ c₁ n, (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
      (h (c₀, c₁, n) = false → ¬ (Code.eval X.oracle c₀ n).Dom) ∧
      (h (c₀, c₁, n) = true → ¬ (Code.eval X.oracle c₁ n).Dom)) :
    IsPAOver P X := by
  intro T hT hTc
  have hpi : IsPi X 1 (IsExtendable T) := isPi_one_isExtendable hTc
  have hchild (b : Bool) : IsPi X 1 (fun σ : List Bool => IsExtendable T (σ ++ [b])) :=
    hpi.preimage (Primrec.list_concat.comp Primrec.id (Primrec.const b)).computableIn
  obtain ⟨nextBit, hnext, hnsel⟩ :=
    exists_selector_of_uniform_selector hh hspec (hchild false) (hchild true)
  let pref : ℕ → List Bool := Nat.rec [] fun _ σ => σ ++ [nextBit σ]
  let f : ℕ → Bool := fun n => nextBit (pref n)
  have hpref_ext : ∀ n, IsExtendable T (pref n) := fun n => by
    induction n with
    | zero => exact hT.isExtendable_nil (isFinitelyBranching_of_finite T)
    | succ n ih =>
      have ⟨hs0, hs1⟩ := hnsel (pref n) (hT.isTree.isExtendable_append_singleton_or ih)
      dsimp only [pref]
      cases hb : nextBit (pref n) with
      | false => exact hs0 hb
      | true => exact hs1 hb
  have hpref_seg : ∀ n, pref n = Descriptive.Tree.initialSegment f n := fun n => by
    induction n with
    | zero => exact (Descriptive.Tree.initialSegment_zero f).symm
    | succ n ih => rw [Descriptive.Tree.initialSegment_succ, ← ih]
  have hpref : ComputableIn {P.oracle} pref := hnext.nat_rec_append_singleton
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
      refine RecursiveIn.iff_nat_map_encode.2 <|
        (Nat.RecursiveIn.map_primrec (Code.ofNatCode_eq ▸ X.recursiveIn_eval_diag) hprim).of_eq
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

/-- If `P` has PA degree over `X`, then for any two `Π⁰₁(X)` predicates there is a `P`-computable
Boolean selector picking a true disjunct at every input where their disjunction holds. -/
theorem IsPAOver.exists_selector_of_isPi_one {α : Type*} [Primcodable α] {P X : Set ℕ}
    (hPX : IsPAOver P X) {φ₀ φ₁ : α → Prop} (h₀ : IsPi X 1 φ₀) (h₁ : IsPi X 1 φ₁) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧
      ∀ a, (φ₀ a ∨ φ₁ a) → (g a = false → φ₀ a) ∧ (g a = true → φ₁ a) := by
  obtain ⟨_, hh, hspec⟩ := (isPAOver_iff_exists_uniform_selector P X).1 hPX
  exact exists_selector_of_uniform_selector hh hspec h₀ h₁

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
    obtain ⟨f, hdnc, hfP⟩ := exists_isDNC2_of_forall_exists_separating hsep
    exact (isPAOver_iff_exists_computableIn_DNC2 P X).2
      ⟨f, (turingReducible_pathSet_iff_computableIn f P).1 hfP, hdnc⟩

/-- Every set of PA degree over `X` computes `X` (by separating `X` from `Xᶜ`). -/
theorem IsPAOver.turingReducible {P X : Set ℕ} (hPX : IsPAOver P X) :
    TuringReducible X.oracle P.oracle := by
  have hX : IsSigma X 0 (· ∈ X) :=
    isSigma_zero_mem_iff_turingReducible.2 (TuringReducible.refl _)
  obtain ⟨S, hSP, hXS, hSXc⟩ := (isPAOver_iff_forall_exists_separating P X).1 hPX X Xᶜ
    hX.one_of_zero (isSigma_not_iff.2 (isPi_zero_iff.2 hX)).one_of_zero disjoint_compl_right
  have hSX : S = X := Set.Subset.antisymm (Set.disjoint_compl_right_iff_subset.mp hSXc) hXS
  exact hSX ▸ hSP

/-- `P` has PA degree over `X` if and only if every everywhere-true disjunction of two `Π⁰₁(X)`
predicates on `ℕ` admits a `P`-computable selector picking a true disjunct. -/
theorem isPAOver_iff_forall_exists_selector_of_isPi_one (P X : Set ℕ) :
    IsPAOver P X ↔ ∀ φ₀ φ₁ : ℕ → Prop, IsPi X 1 φ₀ → IsPi X 1 φ₁ → (∀ n, φ₀ n ∨ φ₁ n) →
      ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧
        ∀ n, (g n = false → φ₀ n) ∧ (g n = true → φ₁ n) := by
  constructor
  · intro hPX φ₀ φ₁ h₀ h₁ hd
    obtain ⟨g, hg, hgs⟩ := hPX.exists_selector_of_isPi_one h₀ h₁
    exact ⟨g, hg, fun n => hgs n (hd n)⟩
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

/-! ### Density of PA degrees -/

private def evenBits (w : List Bool) : List Bool :=
  (List.range (w.length / 2)).map fun i => w.getD (2 * i) false

private theorem length_evenBits (w : List Bool) : (evenBits w).length = w.length / 2 := by
  simp [evenBits]

private theorem evenBits_prefix_of_prefix {u v : List Bool} (huv : u <+: v) :
    evenBits u <+: evenBits v := by
  refine List.prefix_iff_getElem?.2 fun i hi => ?_
  have hi' : i < u.length / 2 := by simpa [length_evenBits] using hi
  have hiv : i < v.length / 2 := hi'.trans_le (Nat.div_le_div_right huv.length_le)
  have h2i : 2 * i < u.length := by omega
  simp only [evenBits, List.getElem?_map, List.getElem?_range hiv, List.getElem_map,
    List.getElem_range, Option.map_some, Option.some.injEq, List.getD_eq_getElem?_getD]
  rw [List.prefix_iff_getElem?.1 huv (2 * i) h2i, List.getElem?_eq_getElem h2i]

private theorem evenBits_initialSegment_two_mul (h : ℕ → Bool) (m : ℕ) :
    evenBits (Descriptive.Tree.initialSegment h (2 * m)) =
      Descriptive.Tree.initialSegment (fun i => h (2 * i)) m := by
  apply List.ext_getElem
  · simp [length_evenBits]
  · intro i _ hi₂
    have hi : i < m := by simpa using hi₂
    simp [evenBits, Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD, hi]

private theorem primrec_evenBits : Primrec evenBits :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)))
    (((Primrec.list_getD false).comp Primrec.fst
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂)

/-- Binary tree whose infinite paths interleave a `DNC₂(A)` sequence `f` at even positions with a
`DNC₂(pathSet f ⊕ A)` sequence `g` at odd positions. -/
private def dncPairTree (A : Set ℕ) : Set (List Bool) :=
  {w : List Bool |
    (∀ e < w.length, 2 * e < w.length →
      (Code.evaln (Code.setAnswers A) w.length (Code.ofNatCode e) e).map Code.Halt.output ≠
        some (w.getD (2 * e) false).toNat) ∧
    (∀ e < w.length, 2 * e + 1 < w.length →
      (Code.evaln (Code.prefixJoinAnswers A (evenBits w)) (evenBits w).length
        (Code.ofNatCode e) e).map Code.Halt.output ≠
        some (w.getD (2 * e + 1) false).toNat)}

private theorem isTree_dncPairTree (A : Set ℕ) : IsTree (dncPairTree A) := by
  refine isTree_iff.2 fun w b ⟨h₁, h₂⟩ => ⟨fun e he h2e hsome => ?_, fun e he h2e hsome => ?_⟩
  · obtain ⟨d, hd, hout⟩ := Option.map_eq_some_iff.1 hsome
    have hmono := Code.evaln_mono (k₂ := (w ++ [b]).length) (by simp) hd
    refine h₁ e (by simp; omega) (by simp; omega) ?_
    rw [hmono, Option.map_some, hout]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h2e]
  · obtain ⟨d, hd, hout⟩ := Option.map_eq_some_iff.1 hsome
    have hpre : evenBits w <+: evenBits (w ++ [b]) :=
      evenBits_prefix_of_prefix (List.prefix_append w [b])
    have heq := Code.evaln_eq_some_of_eqOn hd fun z hz =>
      (Code.prefixJoinAnswers_of_prefix hpre
        (lt_of_lt_of_le (Set.mem_Iio.1 hz) ((Code.evaln_use_le hd).trans (by omega)))).symm
    have hmono := Code.evaln_mono hpre.length_le heq
    refine h₂ e (by simp; omega) (by simp; omega) ?_
    rw [hmono, Option.map_some, hout]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h2e]

private theorem isPath_interleave_dncPairTree {A : Set ℕ} {f g : ℕ → Bool}
    (hf : IsDNC2 A f) (hg : IsDNC2 ((pathSet f).join A) g) :
    IsPath (fun n => if n % 2 = 0 then f (n / 2) else g (n / 2)) (dncPairTree A) := by
  let h : ℕ → Bool := fun n => if n % 2 = 0 then f (n / 2) else g (n / 2)
  refine isPath_iff.2 fun m => ⟨fun e _ h2e hsome => ?_, fun e _ h2e hsome => ?_⟩
  · obtain ⟨d, hd, hout⟩ := Option.map_eq_some_iff.1 hsome
    have hval : (Descriptive.Tree.initialSegment h m).getD (2 * e) false = f e := by
      have h2em : 2 * e < m := by simpa using h2e
      simp [h, Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD, h2em]
    have hmem : (f e).toNat ∈ Code.eval A.oracle (Code.ofNatCode e) e :=
      (Code.mem_eval_iff_exists_evaln (σ := Code.setAnswers A) (fun z y => by
        simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm])).2
        ⟨_, d, hd, by rwa [hval] at hout⟩
    exact isDNC2_iff.1 hf (Code.ofNatCode e) (by
      rw [Code.encodeCode_ofNatCode]; exact Part.eq_some_iff.2 hmem)
  · obtain ⟨d, hd, hout⟩ := Option.map_eq_some_iff.1 hsome
    have hval : (Descriptive.Tree.initialSegment h m).getD (2 * e + 1) false = g e := by
      have h2em : 2 * e + 1 < m := by simpa using h2e
      simp [h, Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD, h2em,
        Nat.mul_add_div]
    have hExt : (pathSet f).ExtendsBits (evenBits (Descriptive.Tree.initialSegment h m)) := by
      refine Set.extendsBits_iff_getElem.2 fun i hi => ?_
      have h2im : 2 * i < m := by
        rw [length_evenBits, Descriptive.Tree.length_initialSegment] at hi; omega
      simp [evenBits, h, Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD, h2im]
    have hmem : (g e).toNat ∈ Code.eval ((pathSet f).join A).oracle (Code.ofNatCode e) e :=
      (Code.mem_eval_iff_exists_evaln (σ := Code.setAnswers ((pathSet f).join A)) (fun z y => by
        simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm])).2 ⟨_, d,
        Code.evaln_eq_some_of_eqOn hd fun z hz =>
          (Code.setAnswers_join_eq_prefixJoinAnswers_of_extendsBits hExt
            (lt_of_lt_of_le (Set.mem_Iio.1 hz)
              ((Code.evaln_use_le hd).trans (by dsimp only [h] at *; omega)))).symm,
        by rwa [hval] at hout⟩
    exact isDNC2_iff.1 hg (Code.ofNatCode e) (by
      rw [Code.encodeCode_ofNatCode]; exact Part.eq_some_iff.2 hmem)

private theorem isInfiniteBinaryTree_dncPairTree (A : Set ℕ) :
    IsInfiniteBinaryTree (dncPairTree A) := by
  obtain ⟨f, -, hf⟩ := exists_computableIn_jump_isDNC2 A
  obtain ⟨g, -, hg⟩ := exists_computableIn_jump_isDNC2 ((pathSet f).join A)
  exact isInfiniteTree_iff.2 ⟨isTree_dncPairTree A, (isPath_interleave_dncPairTree hf hg).infinite⟩

private theorem isSigma_zero_evaln_map_ne {α : Type*} [Primcodable α] {A : Set ℕ}
    {σ : α → ℕ → Option ℕ} (hσ : ComputableIn₂ {A.oracle} σ)
    {p : List Bool × ℕ → α} (hp : Primrec p)
    {k : List Bool × ℕ → ℕ} (hk : Primrec k)
    {idx : List Bool × ℕ → ℕ} (hidx : Primrec idx) :
    IsSigma A 0 fun q : List Bool × ℕ =>
      (Code.evaln (σ (p q)) (k q) (Code.ofNatCode q.2) q.2).map Code.Halt.output ≠
        some (q.1.getD (idx q) false).toNat := by
  have hev : ComputableIn {A.oracle} fun q : List Bool × ℕ =>
      (Code.evaln (σ (p q)) (k q) (Code.ofNatCode q.2) q.2).map Code.Halt.output :=
    (Primrec.option_map Primrec.id (Code.Halt.primrec_output.comp Primrec.snd).to₂).computableIn
      |>.comp ((Code.computableIn_evaln_option hσ).comp
        (hp.computableIn.pair (hk.computableIn.pair
          (((Code.ofNatCode_eq ▸ Primrec.ofNat Code).comp Primrec.snd).pair
            Primrec.snd).computableIn)))
  have hrhs : ComputableIn {A.oracle} fun q : List Bool × ℕ =>
      some (q.1.getD (idx q) false).toNat :=
    (Primrec.option_some.comp (Primrec.bool_toNat.comp
      ((Primrec.list_getD false).comp Primrec.fst hidx))).computableIn
  exact isSigma_not_iff.2 <| isPi_zero_iff.2 <| isSigma_zero_iff.2
    ⟨_, Primrec.eq.decide.computableIn.comp (hev.pair hrhs), fun _ => decide_eq_true_iff⟩

private theorem turingReducible_encodeTree_dncPairTree (A : Set ℕ) :
    TuringReducible (encodeTree (dncPairTree A)).oracle A.oracle := by
  have hlen : Primrec fun q : List Bool × ℕ => q.1.length := Primrec.list_length.comp Primrec.fst
  have hA : ComputableIn₂ {A.oracle} (fun (_ : Unit) z => Code.setAnswers A z) :=
    ((Primrec.option_some.computableIn.comp A.computableIn_indicator).of_eq fun z =>
      congrArg Part.some (Code.setAnswers_apply A z).symm).comp ComputableIn.snd
  have hlt (off : ℕ) : IsPi A 0 fun q : List Bool × ℕ => 2 * q.2 + off < q.1.length :=
    isPi_zero_iff.2 <| isSigma_zero_iff.2 ⟨_, (Primrec.nat_lt.decide.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.const off)) hlen).computableIn, fun _ => decide_eq_true_iff⟩
  have hc1 := (IsSigma.imp (hlt 0) (isSigma_zero_evaln_map_ne hA (Primrec.const ()) hlen
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).forall_lt
    Primrec.list_length.computableIn
  have heven : Primrec fun q : List Bool × ℕ => evenBits q.1 :=
    primrec_evenBits.comp Primrec.fst
  have hidx1 : Primrec fun q : List Bool × ℕ => 2 * q.2 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1)
  have hc2 := (IsSigma.imp (hlt 1)
    (isSigma_zero_evaln_map_ne (Code.computableIn₂_prefixJoinAnswers A) heven
      (Primrec.list_length.comp heven) hidx1)).forall_lt
    Primrec.list_length.computableIn
  have hset : Code.setAnswers A = fun z => some (A.indicator 1 z) :=
    funext (Code.setAnswers_apply A)
  exact turingReducible_encodeTree_iff.2
    ((hc1.and hc2).of_eq fun w => by simp [dncPairTree, hset])

private theorem isDNC2_of_isPath_dncPairTree {A : Set ℕ} {h : ℕ → Bool}
    (hh : IsPath h (dncPairTree A)) :
    IsDNC2 A (fun i => h (2 * i)) ∧
      IsDNC2 ((pathSet fun i => h (2 * i)).join A) (fun i => h (2 * i + 1)) := by
  let f : ℕ → Bool := fun i => h (2 * i)
  have hσ (X : Set ℕ) : ∀ z y, Code.setAnswers X z = some y ↔ y ∈ X.oracle z := fun _ _ => by
    simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm]
  constructor
  · refine isDNC2_iff.2 fun c hc => ?_
    obtain ⟨k, d, hd, hout⟩ :=
      (Code.mem_eval_iff_exists_evaln (hσ A)).1 (Part.eq_some_iff.1 hc)
    let e := c.encodeCode
    let m := max k (2 * e + 1)
    have hmono : Code.evaln (Code.setAnswers A) m (Code.ofNatCode e) e = some d := by
      rw [Code.ofNatCode_encodeCode]; exact Code.evaln_mono (le_max_left _ _) hd
    refine (isPath_iff.1 hh m).1 e (by simp [m]; omega) (by simp [m]) ?_
    rw [Descriptive.Tree.length_initialSegment, hmono, Option.map_some, hout]
    simp [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD,
      show 2 * c.encodeCode < m by omega, e]
  · refine isDNC2_iff.2 fun c hc => ?_
    obtain ⟨k, d, hd, hout⟩ :=
      (Code.mem_eval_iff_exists_evaln (hσ ((pathSet f).join A))).1 (Part.eq_some_iff.1 hc)
    let e := c.encodeCode
    let r := max k (e + 1)
    have hExt : (pathSet f).ExtendsBits (Descriptive.Tree.initialSegment f r) :=
      Set.extendsBits_iff_getElem.2 fun i _ => by simp [Descriptive.Tree.initialSegment_def]
    have hmono : Code.evaln (Code.setAnswers ((pathSet f).join A)) r (Code.ofNatCode e) e =
        some d := by
      rw [Code.ofNatCode_encodeCode]; exact Code.evaln_mono (le_max_left _ _) hd
    have heq : Code.evaln (Code.prefixJoinAnswers A (Descriptive.Tree.initialSegment f r)) r
        (Code.ofNatCode e) e = some d :=
      Code.evaln_eq_some_of_eqOn hmono fun z hz =>
        Code.setAnswers_join_eq_prefixJoinAnswers_of_extendsBits hExt
          (by rw [Descriptive.Tree.length_initialSegment]
              exact lt_of_lt_of_le (Set.mem_Iio.1 hz)
                ((Code.evaln_use_le hmono).trans (by omega)))
    refine (isPath_iff.1 hh (2 * r)).2 e (by simp [r]; omega) (by simp [r]; omega) ?_
    rw [evenBits_initialSegment_two_mul, Descriptive.Tree.length_initialSegment, heq,
      Option.map_some, hout]
    simp [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD,
      show 2 * e + 1 < 2 * r by omega, e]

/-- **Density of PA degrees** (Simpson, §VIII.2; Dzhafarov–Mummert, Proposition 4.5.5): if `D` has
PA degree over `A`, then there exists an intermediate set `B` such that `B` has PA degree over `A`
and `D` has PA degree over `B`. -/
theorem IsPAOver.exists_between {D A : Set ℕ} (hDA : IsPAOver D A) :
    ∃ B : Set ℕ, IsPAOver B A ∧ IsPAOver D B := by
  obtain ⟨h, hh, hhD⟩ := hDA (dncPairTree A) (isInfiniteBinaryTree_dncPairTree A)
    (turingReducible_encodeTree_dncPairTree A)
  obtain ⟨hf, hg⟩ := isDNC2_of_isPath_dncPairTree hh
  have hhcomp : ComputableIn {D.oracle} h :=
    (turingReducible_pathSet_iff_computableIn h D).1 hhD
  let f : ℕ → Bool := fun i => h (2 * i)
  let B : Set ℕ := (pathSet f).join A
  have hfB : ComputableIn {B.oracle} f :=
    (turingReducible_pathSet_iff_computableIn f B).1 Set.turingReducible_join_left
  have hgD : ComputableIn {D.oracle} (fun i => h (2 * i + 1)) :=
    hhcomp.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)).computableIn
  exact ⟨B, (isPAOver_iff_exists_computableIn_DNC2 B A).2 ⟨f, hfB, hf⟩,
    (isPAOver_iff_exists_computableIn_DNC2 D B).2 ⟨_, hgD, hg⟩⟩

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
    exact exists_isDNC2_of_forall_exists_separating (hsep X hX)

end TauCeti.SecondOrderArithmetic
