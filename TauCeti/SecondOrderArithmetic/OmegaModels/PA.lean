/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.SecondOrderArithmetic.OmegaModels.DNC
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Jump.Decide
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.Computability.SingleOracle.Race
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
  `TauCeti.SecondOrderArithmetic.IsPAOver.not_turingReducible`: every set of PA degree over `X`
  computes `X`, and no `X`-computable set is PA over `X`.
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
* `TauCeti.SecondOrderArithmetic.exists_computableIn_initialSegment_of_isPi_one_selector`:
  building a computable sequence preserving a `Π⁰₁` predicate via a binary selector.
* `TauCeti.SecondOrderArithmetic.exists_isPAOver_jump_join_not_isPAOver`: given `A` not of PA
  degree over `∅`, an `A''`-computable finite-extension construction — using an `A'`-computable
  avoidance step followed by coding one bit of `A''` at each stage — produces a set `X` with
  `(X ⊕ A)'` PA over `A'` and `X ⊕ A` not PA over `∅`.

## Implementation notes

The selector-based greedy prefix construction in `isPAOver_of_exists_uniform_selector` reuses
`exists_computableIn_initialSegment_of_step` from
`TauCeti/SecondOrderArithmetic/OmegaModels/Tree.lean`.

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

/-- Given a `Π⁰₁(X)` predicate `Q` on binary strings that holds at `[]` and passes from every
satisfying string to at least one of its two immediate extensions, any `P`-computable
`Π⁰₁(X)` binary selector yields a `P`-computable sequence `f : ℕ → Bool` all of whose initial
segments satisfy `Q`. -/
theorem exists_computableIn_initialSegment_of_isPi_one_selector {P X : Set ℕ}
    {Q : List Bool → Prop}
    (hsel : ∀ {φ₀ φ₁ : List Bool → Prop}, IsPi X 1 φ₀ → IsPi X 1 φ₁ →
      ∃ g : List Bool → Bool, ComputableIn {P.oracle} g ∧
        ∀ σ, (φ₀ σ ∨ φ₁ σ) → (g σ = false → φ₀ σ) ∧ (g σ = true → φ₁ σ))
    (hQ : IsPi X 1 Q) (hnil : Q [])
    (hchild : ∀ ⦃σ : List Bool⦄, Q σ → Q (σ ++ [false]) ∨ Q (σ ++ [true])) :
    ∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧
      ∀ n, Q (Descriptive.Tree.initialSegment f n) := by
  have hstep (b : Bool) : IsPi X 1 fun σ : List Bool => Q (σ ++ [b]) :=
    hQ.preimage (Primrec.list_concat.comp Primrec.id (Primrec.const b)).computableIn
  obtain ⟨nextBit, hnext, hnsel⟩ := hsel (hstep false) (hstep true)
  exact exists_computableIn_initialSegment_of_step hnext hnil fun σ hσ => by
    have ⟨hs0, hs1⟩ := hnsel σ (hchild hσ)
    cases hb : nextBit σ with
    | false => exact hs0 hb
    | true => exact hs1 hb

private theorem isPAOver_of_exists_uniform_selector {P X : Set ℕ}
    (h : Code × Code × ℕ → Bool) (hh : ComputableIn {P.oracle} h)
    (hspec : ∀ c₀ c₁ n, (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
      (h (c₀, c₁, n) = false → ¬ (Code.eval X.oracle c₀ n).Dom) ∧
      (h (c₀, c₁, n) = true → ¬ (Code.eval X.oracle c₁ n).Dom)) :
    IsPAOver P X := by
  intro T hT hTc
  obtain ⟨f, hf, hQ⟩ := exists_computableIn_initialSegment_of_isPi_one_selector
    (fun h₀ h₁ => exists_selector_of_uniform_selector hh hspec h₀ h₁)
    (isPi_one_isExtendable hTc)
    (hT.isExtendable_nil (isFinitelyBranching_of_finite T))
    (fun _ => hT.isTree.isExtendable_append_singleton_or)
  exact ⟨f, isPath_iff.2 fun n => (hQ n).mem, (turingReducible_pathSet_iff_computableIn f P).2 hf⟩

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

/-! ### Jump-PA extensions avoiding PA degrees over `∅` -/

/-- Prefix-guarded bounded evaluation of `e` on input `n` against the interleaved finite oracle
`A.joinBits τ` within fuel `t`, returning `none` unless `σ <+: τ`. -/
private noncomputable def dncGuardedEval (A : Set ℕ)
    (q : (Code × List Bool × ℕ) × (List Bool × ℕ)) : Option Code.Halt :=
  cond (decide (q.1.2.1 <+: q.2.1))
    (Code.evaln (Code.bitAnswers (A.joinBits q.2.1)) q.2.2 q.1.1 q.1.2.2) none

private theorem dncGuardedEval_eq_some_iff (A : Set ℕ) (e : Code) (σ τ : List Bool) (n t : ℕ)
    (d : Code.Halt) :
    dncGuardedEval A ((e, σ, n), (τ, t)) = some d ↔
      σ <+: τ ∧ Code.evaln (Code.bitAnswers (A.joinBits τ)) t e n = some d := by
  by_cases hp : σ <+: τ <;> simp [dncGuardedEval, hp]

private theorem computableIn_dncGuardedEval (A : Set ℕ) :
    ComputableIn {A.oracle} (dncGuardedEval A) := by
  have hpref : Primrec fun q : (Code × List Bool × ℕ) × (List Bool × ℕ) =>
      decide (q.1.2.1 <+: q.2.1) :=
    (List.primrecRel_isPrefix.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)).decide
  have hargs : ComputableIn {A.oracle} fun q : (Code × List Bool × ℕ) × (List Bool × ℕ) =>
      (A.joinBits q.2.1, q.2.2, q.1.1, q.1.2.2) :=
    (A.computableIn_joinBits.comp (ComputableIn.fst.comp ComputableIn.snd)).pair <|
      ((Primrec.snd.comp Primrec.snd).pair <|
        (Primrec.fst.comp Primrec.fst).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).computableIn
  have hrun : ComputableIn {A.oracle} fun q : (Code × List Bool × ℕ) × (List Bool × ℕ) =>
      Code.evaln (Code.bitAnswers (A.joinBits q.2.1)) q.2.2 q.1.1 q.1.2.2 :=
    Code.primrec_evaln_bitAnswers.computableIn.comp hargs
  have hcond : Primrec fun r : Bool × Option Code.Halt => cond r.1 r.2 none :=
    Primrec.cond Primrec.fst Primrec.snd (Primrec.const none)
  exact ComputableIn.comp
    (f := fun x : Bool × Option Code.Halt => cond x.1 x.2 none)
    (g := fun q : (Code × List Bool × ℕ) × (List Bool × ℕ) =>
      (decide (q.1.2.1 <+: q.2.1),
        Code.evaln (Code.bitAnswers (A.joinBits q.2.1)) q.2.2 q.1.1 q.1.2.2))
    hcond.computableIn (hpref.computableIn.pair hrun)

private def dncAvoidTest (r : (Code × List Bool) × (List Bool × Code × ℕ)) (d : Code.Halt) : Bool :=
  decide (2 ≤ d.output) ||
    decide (Code.AgreesAt (fun _ => some 0) r.2.2.2 r.2.2.1 (fun _ => d.output) r.2.2.1.encodeCode)

private theorem primrec₂_dncAvoidTest : Primrec₂ dncAvoidTest := by
  have henc : Primrec Code.encodeCode := by
    simpa [Code.encodeCode_eq] using (Primrec.encode : Primrec (Encodable.encode : Code → ℕ))
  have h1 : Primrec fun s :
      ((Code × List Bool) × (List Bool × Code × ℕ)) × Code.Halt => decide (2 ≤ s.2.output) :=
    Primrec.nat_le.decide.comp (Primrec.const 2) (Code.Halt.primrec_output.comp Primrec.snd)
  have h2 : Primrec fun s :
      ((Code × List Bool) × (List Bool × Code × ℕ)) × Code.Halt =>
      decide (Code.AgreesAt (fun _ => some 0) s.1.2.2.2 s.1.2.2.1
        (fun _ => s.2.output) s.1.2.2.1.encodeCode) :=
    (Code.primrecPred_agreesAt (α := ℕ) (σ := fun _ _ => some 0) (g := fun y _ => y)
      (Primrec₂.const (some 0)) Primrec.fst).decide.comp <|
      ((Code.Halt.primrec_output.comp Primrec.snd).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).pair
      (henc.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  exact (Primrec.or.comp h1 h2).of_eq fun _ => rfl

private theorem dncAvoidTest_eq_true_iff (r : (Code × List Bool) × (List Bool × Code × ℕ))
    (d : Code.Halt) :
    dncAvoidTest r d = true ↔
      2 ≤ d.output ∨
        Code.AgreesAt (fun _ => some 0) r.2.2.2 r.2.2.1 (fun _ => d.output) r.2.2.1.encodeCode := by
  simp [dncAvoidTest, Bool.or_eq_true, decide_eq_true_eq]

/-- Search probe for breaking a candidate `DNC₂(∅)` program `e` on a finite extension `τ` of `σ`:
succeeds when `e` outputs either a non-Boolean value `≥ 2` or agrees with `Code.eval ∅.oracle c` on
`c.encodeCode` within fuel `t`. -/
private noncomputable def dncAvoidProbe (A : Set ℕ) (p : Code × List Bool) (u : ℕ) :
    Option (List Bool) :=
  (Encodable.decode (α := List Bool × Code × ℕ) u).bind fun q =>
    (dncGuardedEval A ((p.1, p.2, q.2.1.encodeCode), (q.1, q.2.2))).bind fun d =>
      cond (dncAvoidTest (p, q) d) (some q.1) none

private theorem dncAvoidProbe_eq_some_iff (A : Set ℕ) (e : Code) (σ τ : List Bool) (u : ℕ) :
    dncAvoidProbe A (e, σ) u = some τ ↔
      ∃ (c : Code) (t : ℕ) (d : Code.Halt),
        Encodable.decode (α := List Bool × Code × ℕ) u = some (τ, c, t) ∧
        σ <+: τ ∧
        Code.evaln (Code.bitAnswers (A.joinBits τ)) t e c.encodeCode = some d ∧
        (2 ≤ d.output ∨
          Code.AgreesAt (fun _ => some 0) t c (fun _ => d.output) c.encodeCode) := by
  simp only [dncAvoidProbe, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨τ', c, t⟩, hdec, d, hguard, hd⟩
    obtain ⟨hp, hrun⟩ := (dncGuardedEval_eq_some_iff _ _ _ _ _ _ _).1 hguard
    by_cases ht : dncAvoidTest ((e, σ), (τ', c, t)) d = true
    · rw [ht, Bool.cond_true] at hd
      obtain rfl : τ' = τ := Option.some.inj hd
      exact ⟨c, t, d, hdec, hp, hrun, (dncAvoidTest_eq_true_iff _ _).1 ht⟩
    · simp [Bool.eq_false_iff.2 ht] at hd
  · rintro ⟨c, t, d, hdec, hp, hrun, hor⟩
    refine ⟨(τ, c, t), hdec, d, (dncGuardedEval_eq_some_iff _ _ _ _ _ _ _).2 ⟨hp, hrun⟩, ?_⟩
    simp [(dncAvoidTest_eq_true_iff ((e, σ), (τ, c, t)) d).2 hor]

private theorem computableIn₂_dncAvoidProbe (A : Set ℕ) :
    ComputableIn₂ {A.oracle} (dncAvoidProbe A) := by
  have henc : Primrec Code.encodeCode := by
    simpa [Code.encodeCode_eq] using (Primrec.encode : Primrec (Encodable.encode : Code → ℕ))
  have hdec : ComputableIn {A.oracle} fun r : (Code × List Bool) × ℕ =>
      Encodable.decode (α := List Bool × Code × ℕ) r.2 :=
    ComputableIn.comp
      (f := fun u : ℕ => Encodable.decode (α := List Bool × Code × ℕ) u)
      (g := Prod.snd) Primrec.decode.computableIn ComputableIn.snd
  have hgArgs : Primrec fun s : ((Code × List Bool) × ℕ) × (List Bool × Code × ℕ) =>
      ((s.1.1.1, s.1.1.2, s.2.2.1.encodeCode), (s.2.1, s.2.2.2)) :=
    ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair <|
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
        (henc.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair <|
      (Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hguard : ComputableIn₂ {A.oracle}
      fun (r : (Code × List Bool) × ℕ) (q : List Bool × Code × ℕ) =>
      dncGuardedEval A ((r.1.1, r.1.2, q.2.1.encodeCode), (q.1, q.2.2)) :=
    (computableIn_dncGuardedEval A).comp hgArgs.computableIn
  have hinner : Primrec₂
      fun (s : ((Code × List Bool) × ℕ) × (List Bool × Code × ℕ)) (d : Code.Halt) =>
      cond (dncAvoidTest (s.1.1, s.2) d) (some s.2.1) none :=
    Primrec.cond
      (primrec₂_dncAvoidTest.comp
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.fst)))
        Primrec.snd)
      (Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const none)
  exact hdec.option_bind (hguard.option_bind hinner.computableIn)

private noncomputable def dncAvoidSearch (A : Set ℕ) (p : Code × List Bool) : Part (List Bool) :=
  Nat.rfindOpt (dncAvoidProbe A p)

private theorem recursiveIn_dncAvoidSearch (A : Set ℕ) :
    RecursiveIn {A.oracle} (dncAvoidSearch A) :=
  RecursiveIn.rfindOpt (computableIn₂_dncAvoidProbe A)

private noncomputable def dncAvoidStep (A : Set ℕ) (s : ℕ) (σ : List Bool) : List Bool :=
  open Classical in (dncAvoidSearch A (Code.ofNatCode s, σ)).toOption.getD σ

private theorem prefix_dncAvoidStep (A : Set ℕ) (s : ℕ) (σ : List Bool) :
    σ <+: dncAvoidStep A s σ := by
  classical
  unfold dncAvoidStep
  by_cases hdom : (dncAvoidSearch A (Code.ofNatCode s, σ)).Dom
  · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 hdom
    rw [Part.toOption_eq_some_iff.2 hτ, Option.getD_some]
    obtain ⟨u, hu⟩ := Nat.rfindOpt_spec hτ
    obtain ⟨_, _, _, -, hp, -, -⟩ := (dncAvoidProbe_eq_some_iff _ _ _ _ _).1 hu
    exact hp
  · simp [Part.toOption_eq_none_iff.2 hdom]

private theorem computableIn₂_dncAvoidStep (A : Set ℕ) :
    ComputableIn₂ {A.jump.oracle} (dncAvoidStep A) := by
  classical
  have hofNat : Primrec Code.ofNatCode := Code.ofNatCode_eq ▸ Primrec.ofNat Code
  exact Primrec.option_getD.computableIn.comp <|
    (((recursiveIn_dncAvoidSearch A).computableIn_jump_toOption).comp
      ((hofNat.comp Primrec.fst).pair Primrec.snd).computableIn).pair ComputableIn.snd

private theorem isPAOver_jump_join_bitLimit_dncAvoidStage (A : Set ℕ) :
    IsPAOver ((TauCeti.bitLimit (TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump)).join A).jump
      A.jump := by
  set X := TauCeti.bitLimit (TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump)
  set O := (X.join A).jump.oracle
  have hAj : A.jump.oracle ≤ᵀ O :=
    Set.turingReducible_jump_jump Set.turingReducible_join_right
  have hXO : X.oracle ≤ᵀ O :=
    Set.turingReducible_join_left.trans (Set.turingReducible_jump (X.join A))
  have hstepO : ComputableIn₂ {O} (dncAvoidStep A) :=
    RecursiveIn.subst (computableIn₂_dncAvoidStep A) fun _ h =>
      (Set.mem_singleton_iff.1 h) ▸ hAj
  exact (isPAOver_jump A.jump).mono
    (TauCeti.turingReducible_of_bitCodingStage (prefix_dncAvoidStep A) hstepO hXO)
    (TuringReducible.refl _)

private noncomputable def dncEvalProbe (A : Set ℕ) (e : Code) (σ : List Bool)
    (n u : ℕ) : Option Bool :=
  (Encodable.decode (α := List Bool × ℕ) u).bind fun q =>
    (dncGuardedEval A ((e, σ, n), q)).map fun d => decide (d.output = 1)

private theorem computableIn₂_dncEvalProbe (A : Set ℕ) (e : Code) (σ : List Bool) :
    ComputableIn₂ {A.oracle} (dncEvalProbe A e σ) := by
  have hgArgs : Primrec fun r : (ℕ × ℕ) × (List Bool × ℕ) => ((e, σ, r.1.1), r.2) :=
    ((Primrec.const e).pair ((Primrec.const σ).pair (Primrec.fst.comp Primrec.fst))).pair
      Primrec.snd
  have hmap : Primrec fun o : Option Code.Halt => o.map fun d => decide (d.output = 1) :=
    Primrec.option_map Primrec.id
      ((Primrec.eq.decide.comp (Code.Halt.primrec_output.comp Primrec.snd)
        (Primrec.const 1)).to₂)
  exact (Primrec.decode.computableIn.comp ComputableIn.snd).option_bind <|
    hmap.computableIn.comp ((computableIn_dncGuardedEval A).comp hgArgs.computableIn)

private theorem exists_isDNC2_of_not_dom_dncAvoidSearch {A X : Set ℕ} {e : Code} {σ : List Bool}
    {g : ℕ → Bool} (hge : ∀ n, (g n).toNat ∈ Code.eval (X.join A).oracle e n)
    (hX : X.ExtendsBits σ) (hnotdom : ¬ (dncAvoidSearch A (e, σ)).Dom) :
    ∃ h : ℕ → Bool, ComputableIn {A.oracle} h ∧ IsDNC2 ∅ h := by
  classical
  have hdom : ∀ n, (Nat.rfindOpt (dncEvalProbe A e σ n)).Dom := fun n => by
    obtain ⟨δ, t, d, hδ, hd, -⟩ :=
      Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle hX.join_joinBits (hge n)
    let m := max σ.length (A.joinBits σ ++ δ).length
    let τ := (List.range m).map fun z => decide (z ∈ X)
    have hστ : σ <+: τ := hX.prefix_map_range (le_max_left _ _)
    have hpre : A.joinBits σ ++ δ <+: A.joinBits τ :=
      hδ.prefix_of_length_le (Set.extendsBits_map_range X m).join_joinBits (by simp [τ, m]; omega)
    have hrun := Code.evaln_bitAnswers_of_prefix hpre hd
    exact Nat.rfindOpt_dom.2 ⟨Encodable.encode (τ, t), decide (d.output = 1), by
      simp [dncEvalProbe, Encodable.encodek, dncGuardedEval, hστ, hrun]⟩
  let h : ℕ → Bool := fun n => (Nat.rfindOpt (dncEvalProbe A e σ n)).get (hdom n)
  have hhC : ComputableIn {A.oracle} h :=
    (RecursiveIn.rfindOpt (computableIn₂_dncEvalProbe A e σ)).of_eq_tot fun n =>
      Part.get_mem (hdom n)
  refine ⟨h, hhC, isDNC2_iff.2 fun c hc => ?_⟩
  obtain ⟨u, hu⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom c.encodeCode))
  obtain ⟨q, -, hq⟩ := Option.bind_eq_some_iff.1 hu
  obtain ⟨d, hguard, hhb⟩ := Option.map_eq_some_iff.1 hq
  obtain ⟨hσq, hrun⟩ := (dncGuardedEval_eq_some_iff _ _ _ _ _ _ _).1 hguard
  have hno_probe (t : ℕ) (ht : q.2 ≤ t) :
      ¬ (2 ≤ d.output ∨
        Code.AgreesAt (fun _ => some 0) t c (fun _ => d.output) c.encodeCode) := fun hor =>
    hnotdom (Nat.rfindOpt_dom.2 ⟨Encodable.encode (q.1, c, t), q.1,
      (dncAvoidProbe_eq_some_iff _ _ _ _ _).2
        ⟨c, t, d, Encodable.encodek _, hσq, Code.evaln_mono ht hrun, hor⟩⟩)
  have hdlt : d.output < 2 := Nat.lt_of_not_ge fun hge2 => hno_probe q.2 le_rfl (Or.inl hge2)
  have hbeq : (decide (d.output = 1)).toNat = d.output := by
    match _ : d.output, hdlt with | 0, _ => simp | 1, _ => simp
  dsimp only [h] at hc
  rw [← hhb, hbeq] at hc
  obtain ⟨t₁, d₁, hd₁, hd₁out⟩ := Code.exists_evaln_eq_some_of_mem_eval (σ := fun _ => some 0)
    (by simp) (hc ▸ Part.mem_some d.output)
  exact hno_probe (max q.2 t₁) (le_max_left _ _) (Or.inr <|
    Code.agreesAt_iff.2 ⟨d₁, Code.evaln_mono (le_max_right q.2 t₁) hd₁, hd₁out⟩)

private theorem not_isPAOver_join_bitLimit_dncAvoidStage {A : Set ℕ} (hA : ¬ IsPAOver A ∅) :
    ¬ IsPAOver
      ((TauCeti.bitLimit (TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump)).join A) ∅ := by
  classical
  intro hPA
  set stage := TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump
  set X := TauCeti.bitLimit stage
  have hpref : ∀ s, stage s <+: stage (s + 1) :=
    TauCeti.bitCodingStage_prefix_succ (prefix_dncAvoidStep A) A.jump.jump
  obtain ⟨g, hgC, hgDNC⟩ := (isPAOver_iff_exists_computableIn_DNC2 _ _).1 hPA
  obtain ⟨e, he⟩ := Code.turingReducible_iff_exists_code.1
    ((turingReducible_pathSet_iff_computableIn g (X.join A)).2 hgC)
  have hge : ∀ n, (g n).toNat ∈ Code.eval (X.join A).oracle e n := fun n => by
    have hval := congrFun he n
    rw [Set.oracle_apply] at hval
    have hind : (pathSet g).indicator 1 n = (g n).toNat := by cases hgn : g n <;> simp [hgn]
    exact (hind ▸ hval) ▸ Part.mem_some _
  let s := e.encodeCode
  let σ := stage s
  have hXσ : X.ExtendsBits σ := TauCeti.extendsBits_bitLimit hpref s
  by_cases hdom : (dncAvoidSearch A (e, σ)).Dom
  · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 hdom
    have hstep_eq : dncAvoidStep A s σ = τ := by
      simp [dncAvoidStep, s, Code.ofNatCode_encodeCode, Part.toOption_eq_some_iff.2 hτ]
    have hXτ : X.ExtendsBits τ :=
      (TauCeti.extendsBits_bitLimit hpref (s + 1)).of_prefix
        (hstep_eq ▸ TauCeti.prefix_bitCodingStage_succ (dncAvoidStep A) A.jump.jump s)
    obtain ⟨u, hu⟩ := Nat.rfindOpt_spec hτ
    obtain ⟨c, t, d, -, -, hrun, hor⟩ := (dncAvoidProbe_eq_some_iff _ _ _ _ _).1 hu
    have hdeq : d.output = (g c.encodeCode).toNat :=
      Part.mem_unique (Code.mem_eval_oracle_of_evaln_bitAnswers hXτ.join_joinBits hrun)
        (hge c.encodeCode)
    have hlt2 : d.output < 2 := by rw [hdeq]; cases g c.encodeCode <;> decide
    obtain ⟨d₁, hd₁, hd₁out⟩ := Code.agreesAt_iff.1 (hor.resolve_left (not_le_of_gt hlt2))
    have hsound : d₁.output ∈ Code.eval (∅ : Set ℕ).oracle c c.encodeCode :=
      Code.evaln_sound hd₁ fun z _ y hy => by simp [Set.oracle_apply, Option.some.inj hy]
    exact isDNC2_iff.1 hgDNC c (Part.eq_some_iff.2 (by rwa [hd₁out, hdeq] at hsound))
  · obtain ⟨h, hhC, hhDNC⟩ := exists_isDNC2_of_not_dom_dncAvoidSearch hge hXσ hdom
    exact hA ((isPAOver_iff_exists_computableIn_DNC2 A ∅).2 ⟨h, hhC, hhDNC⟩)

/-- **Jump-PA extension avoiding PA degrees over `∅`**: every set `A` not of PA degree over `∅`
admits a set `X` such that `(X ⊕ A)'` has PA degree over `A'` while `X ⊕ A` is still not of PA
degree over `∅`. -/
theorem exists_isPAOver_jump_join_not_isPAOver {A : Set ℕ} (hA : ¬ IsPAOver A ∅) :
    ∃ X : Set ℕ, IsPAOver (X.join A).jump A.jump ∧ ¬ IsPAOver (X.join A) ∅ :=
  ⟨TauCeti.bitLimit (TauCeti.bitCodingStage (dncAvoidStep A) A.jump.jump),
    isPAOver_jump_join_bitLimit_dncAvoidStage A,
    not_isPAOver_join_bitLimit_dncAvoidStage hA⟩

end TauCeti.SecondOrderArithmetic
