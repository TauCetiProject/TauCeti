/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Relative

/-!
# 2-valued diagonally non-computable functions

A function `f : ℕ → Bool` is **2-valued diagonally non-computable relative to `X`** (`IsDNC2 X f`)
when for every single-oracle program `c`, evaluating `c` on its own code `c.encodeCode` relative
to `X.oracle` does not converge to `1` if `f c.encodeCode = true` nor to `0` if
`f c.encodeCode = false`.

The main results establish the standard equivalences between computing a `DNC₂(X)` function from
an oracle `P` and several effective choice and separation principles relative to `X` [DM,
Prop. 2.8.14, Thm. 2.8.25]:

* extending every partial `X`-recursive Boolean function `ψ : ℕ →. Bool` to a total
  `P`-computable one (`exists_computableIn_isDNC2_iff_forall_extends_bool`);
* separating every pair of disjoint `Σ⁰₁(X)` subsets of `ℕ` by a set Turing reducible to `P`
  (`exists_computableIn_isDNC2_iff_forall_separates_isSigma_one`);
* selecting a true disjunct from any pair of `Π⁰₁(X)` predicates, both for individual pairs
  (`exists_computableIn_isDNC2_iff_forall_select_pi01`) and uniformly in program indices
  (`exists_computableIn_isDNC2_iff_uniform_select_pi01`).

We also record that `X.jump` computes a `DNC₂(X)` function (`exists_computableIn_jump_isDNC2`),
that no oracle Turing reducible to `X` computes one
(`not_exists_computableIn_isDNC2_of_turingReducible`), and that existence of a `P`-computable
`DNC₂(X)` function is monotone and Turing-degree invariant in both oracles.

## References

* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Proposition 2.8.14 and Theorem 2.8.25.
* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §VIII.2.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open Encodable Denumerable TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

section Basic

/-- `f : ℕ → Bool` is a 2-valued diagonally non-computable function relative to `X` (`DNC₂(X)`)
[DM, Prop. 2.8.14, Thm. 2.8.25]. -/
def IsDNC2 (X : Set ℕ) (f : ℕ → Bool) : Prop :=
  ∀ c : Code,
    Code.eval X.oracle c c.encodeCode ≠ Part.some (if f c.encodeCode then 1 else 0)

/-- Definitional restatement of `IsDNC2`. -/
theorem isDNC2_def {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔
      ∀ c : Code,
        Code.eval X.oracle c c.encodeCode ≠ Part.some (if f c.encodeCode then 1 else 0) :=
  (Iff.rfl)

private theorem encode_bool_eq_ite (b : Bool) : encode b = if b then 1 else 0 := by
  cases b <;> rfl

/-- `IsDNC2 X f` says that `encode (f (encode c))` is never in `Code.eval X.oracle c (encode c)`.
-/
theorem isDNC2_iff_forall_not_mem {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔ ∀ c : Code, encode (f (encode c)) ∉ Code.eval X.oracle c (encode c) := by
  refine isDNC2_def.trans (forall_congr' fun c => ?_)
  rw [← Code.encodeCode_eq, ← encode_bool_eq_ite, ne_eq, Part.eq_some_iff]

/-- Index-indexed form of `IsDNC2`: for every `e : ℕ`, the `e`-th program on input `e` does not
output `encode (f e)`. -/
theorem isDNC2_iff_forall_nat {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔ ∀ e : ℕ, encode (f e) ∉ Code.eval X.oracle (ofNat Code e) e := by
  rw [isDNC2_iff_forall_not_mem]
  constructor
  · intro h e
    simpa [encode_ofNat] using h (ofNat Code e)
  · intro h c
    simpa [ofNat_encode] using h (encode c)

/-- If program `c` outputs `0` on its own code relative to `X`, any `DNC₂(X)` function takes value
`true` there. -/
theorem IsDNC2.apply_eq_true_of_zero_mem {X : Set ℕ} {f : ℕ → Bool} (hf : IsDNC2 X f) {c : Code}
    (h : 0 ∈ Code.eval X.oracle c c.encodeCode) : f c.encodeCode = true := by
  cases hb : f c.encodeCode
  · exact absurd (Part.eq_some_iff.2 h) (by simpa [hb] using isDNC2_def.1 hf c)
  · rfl

/-- If program `c` outputs `1` on its own code relative to `X`, any `DNC₂(X)` function takes value
`false` there. -/
theorem IsDNC2.apply_eq_false_of_one_mem {X : Set ℕ} {f : ℕ → Bool} (hf : IsDNC2 X f) {c : Code}
    (h : 1 ∈ Code.eval X.oracle c c.encodeCode) : f c.encodeCode = false := by
  cases hb : f c.encodeCode
  · rfl
  · exact absurd (Part.eq_some_iff.2 h) (by simpa [hb] using isDNC2_def.1 hf c)

/-- A Boolean function is `DNC₂(X)` if and only if it maps indices where `Φ_e^X(e) = 0` to `true`
and indices where `Φ_e^X(e) = 1` to `false`. -/
theorem isDNC2_iff_separates_diagonal {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔
      ∀ e : ℕ,
        (0 ∈ Code.eval X.oracle (ofNat Code e) e → f e = true) ∧
        (1 ∈ Code.eval X.oracle (ofNat Code e) e → f e = false) := by
  rw [isDNC2_iff_forall_nat]
  refine forall_congr' fun e => ?_
  cases h : f e <;> simp

/-- No `DNC₂(X)` function is computable relative to `X`. -/
theorem IsDNC2.not_computableIn {X : Set ℕ} {f : ℕ → Bool} (hf : IsDNC2 X f) :
    ¬ ComputableIn {X.oracle} f := by
  intro hcomp
  obtain ⟨c, hc⟩ := Code.exists_code.1 hcomp
  have hmem : encode (f (encode c)) ∈ Code.eval X.oracle c (encode c) := by
    simp [hc]
  exact isDNC2_iff_forall_not_mem.1 hf c hmem

end Basic

section Consequences

/-- A `P`-computable `DNC₂(X)` function yields a total `P`-computable extension of every partial
`X`-recursive Boolean function on any `Primcodable` type. -/
theorem IsDNC2.exists_computableIn_extends {α : Type*} [Primcodable α] {P X : Set ℕ}
    {f : ℕ → Bool} (hP : ComputableIn {P.oracle} f) (hf : IsDNC2 X f)
    {ψ : α →. Bool} (hψ : RecursiveIn {X.oracle} ψ) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧ ∀ a b, b ∈ ψ a → g a = b := by
  obtain ⟨c₀, hc₀⟩ := Code.exists_code.1 hψ
  let idx : α → ℕ := fun a => ((Code.boolNot c₀).fixInput (encode a)).encodeCode
  have hidx : Primrec idx := by
    rw [show idx = fun a => encode ((Code.boolNot c₀).fixInput (encode a)) by
      funext a; simp [idx, Code.encodeCode_eq]]
    exact Primrec.encode.comp
      (Code.primrec₂_fixInput.comp (Primrec.const (Code.boolNot c₀)) Primrec.encode)
  refine ⟨fun a => f (idx a), hP.comp hidx.computableIn, fun a b hb => ?_⟩
  have hmem₀ : encode b ∈ Code.eval X.oracle c₀ (encode a) := by
    rw [hc₀]
    exact Part.mem_bind (a := a) (by simp [encodek]) ((Part.mem_map_iff encode).2 ⟨b, hb, rfl⟩)
  have hnot : Code.eval X.oracle (Code.boolNot c₀) (encode a) = Part.some (encode (!b)) :=
    Code.eval_boolNot X.oracle c₀ (encode a) b hmem₀
  have hfix :
      Code.eval X.oracle ((Code.boolNot c₀).fixInput (encode a)) (idx a) =
        Part.some (encode (!b)) := by
    rw [Code.eval_fixInput, hnot]
  have hne := isDNC2_def.1 hf ((Code.boolNot c₀).fixInput (encode a))
  rw [← encode_bool_eq_ite] at hne
  by_contra hne'
  have hflip : f (idx a) = !b := by
    cases b <;> cases hfa : f (idx a) <;> simp_all
  exact hne (by simpa [idx, hflip] using hfix)

/-- One bounded stage of the race between `c₀` and `c₁` on `n` against `X`: returns `some true`
if `c₀` halts by stage `s`, `some false` if `c₀` has not halted yet and `c₁` halts by stage `s`,
and `none` otherwise. -/
private noncomputable def raceStep (X : Set ℕ) (p : Code × Code × ℕ) (s : ℕ) : Option Bool :=
  if (Code.evaln (fun z => some (X.indicator 1 z)) s p.1 p.2.2).isSome then some true
  else if (Code.evaln (fun z => some (X.indicator 1 z)) s p.2.1 p.2.2).isSome then some false
  else none

private theorem computableIn₂_raceStep (X : Set ℕ) :
    ComputableIn₂ {X.oracle} (raceStep X) := by
  have hσ : ComputableIn₂ {X.oracle} (fun (_ : ℕ) z => X.indicator 1 z) :=
    X.computableIn_indicator.comp ComputableIn.snd
  have hrun₀ : ComputableIn {X.oracle} (fun q : (Code × Code × ℕ) × ℕ =>
      (Code.evaln (fun z => some (X.indicator 1 z)) q.2 q.1.1 q.1.2.2).isSome) :=
    Primrec.option_isSome.computableIn.comp <|
      (Code.computableIn_evaln hσ).comp <|
        (ComputableIn.const 0).pair <|
          ComputableIn.snd.pair <|
            (ComputableIn.fst.comp ComputableIn.fst).pair <|
              ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.fst)
  have hrun₁ : ComputableIn {X.oracle} (fun q : (Code × Code × ℕ) × ℕ =>
      (Code.evaln (fun z => some (X.indicator 1 z)) q.2 q.1.2.1 q.1.2.2).isSome) :=
    Primrec.option_isSome.computableIn.comp <|
      (Code.computableIn_evaln hσ).comp <|
        (ComputableIn.const 0).pair <|
          ComputableIn.snd.pair <|
            (ComputableIn.fst.comp (ComputableIn.snd.comp ComputableIn.fst)).pair <|
              ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.fst)
  have hcomb : Primrec fun p : Bool × Bool =>
      if p.1 then some true else if p.2 then some false else none :=
    (Primrec.cond Primrec.fst (Primrec.const (some true))
      (Primrec.cond Primrec.snd (Primrec.const (some false)) (Primrec.const none))).of_eq
      fun p => by cases p.1 <;> cases p.2 <;> rfl
  exact hcomb.computableIn.comp (hrun₀.pair hrun₁)

private theorem exists_evaln_isSome_iff_dom (X : Set ℕ) (c : Code) (n : ℕ) :
    (∃ s : ℕ, (Code.evaln (fun z => some (X.indicator 1 z)) s c n).isSome = true) ↔
      (Code.eval X.oracle c n).Dom := by
  have hanswers : ∀ z y, some (X.indicator 1 z) = some y ↔ y ∈ X.oracle z := by
    simp [eq_comm]
  simp only [Part.dom_iff_mem, Code.mem_eval_iff_exists_evaln hanswers, Option.isSome_iff_exists]
  exact ⟨fun ⟨s, d, hd⟩ => ⟨d.output, s, d, hd, rfl⟩,
    fun ⟨_, s, d, hd, _⟩ => ⟨s, d, hd⟩⟩

private theorem mem_rfindOpt_raceStep_false {X : Set ℕ} {c₀ c₁ : Code} {n : ℕ}
    (h₀ : ¬ (Code.eval X.oracle c₀ n).Dom) (h₁ : (Code.eval X.oracle c₁ n).Dom) :
    false ∈ Nat.rfindOpt (raceStep X (c₀, c₁, n)) := by
  have hnone₀ : ∀ s, (Code.evaln (fun z => some (X.indicator 1 z)) s c₀ n).isSome = false := by
    intro s
    cases hb : (Code.evaln (fun z => some (X.indicator 1 z)) s c₀ n).isSome
    · rfl
    · exact absurd ((exists_evaln_isSome_iff_dom X c₀ n).1 ⟨s, hb⟩) h₀
  obtain ⟨s₁, hs₁⟩ := (exists_evaln_isSome_iff_dom X c₁ n).2 h₁
  have hdom : (Nat.rfindOpt (raceStep X (c₀, c₁, n))).Dom :=
    Nat.rfindOpt_dom.2 ⟨s₁, false, by simp [raceStep, hnone₀ s₁, hs₁]⟩
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hb
  have hbf : b = false := by
    by_cases hcs : (Code.evaln (fun z => some (X.indicator 1 z)) s c₁ n).isSome = true
    · simpa [raceStep, hnone₀ s, hcs] using hs.symm
    · simp [raceStep, hnone₀ s, hcs] at hs
  exact hbf ▸ hb

private theorem mem_rfindOpt_raceStep_true {X : Set ℕ} {c₀ c₁ : Code} {n : ℕ}
    (h₀ : (Code.eval X.oracle c₀ n).Dom) (h₁ : ¬ (Code.eval X.oracle c₁ n).Dom) :
    true ∈ Nat.rfindOpt (raceStep X (c₀, c₁, n)) := by
  have hnone₁ : ∀ s, (Code.evaln (fun z => some (X.indicator 1 z)) s c₁ n).isSome = false := by
    intro s
    cases hb : (Code.evaln (fun z => some (X.indicator 1 z)) s c₁ n).isSome
    · rfl
    · exact absurd ((exists_evaln_isSome_iff_dom X c₁ n).1 ⟨s, hb⟩) h₁
  obtain ⟨s₀, hs₀⟩ := (exists_evaln_isSome_iff_dom X c₀ n).2 h₀
  have hdom : (Nat.rfindOpt (raceStep X (c₀, c₁, n))).Dom :=
    Nat.rfindOpt_dom.2 ⟨s₀, true, by simp [raceStep, hs₀]⟩
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hb
  have hbt : b = true := by
    by_cases hcs : (Code.evaln (fun z => some (X.indicator 1 z)) s c₀ n).isSome = true
    · simpa [raceStep, hcs] using hs.symm
    · simp [raceStep, hcs, hnone₁ s] at hs
  exact hbt ▸ hb

/-- A `P`-computable `DNC₂(X)` function uniformly selects a diverging program from any pair of
single-oracle programs at least one of which diverges on input `n` relative to `X`. -/
theorem IsDNC2.exists_computableIn_uniform_select_pi01 {P X : Set ℕ} {f : ℕ → Bool}
    (hP : ComputableIn {P.oracle} f) (hf : IsDNC2 X f) :
    ∃ g : Code × Code × ℕ → Bool, ComputableIn {P.oracle} g ∧
      ∀ c₀ c₁ n,
        (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
        if g (c₀, c₁, n) then ¬ (Code.eval X.oracle c₁ n).Dom
        else ¬ (Code.eval X.oracle c₀ n).Dom := by
  obtain ⟨g, hg, hext⟩ := hf.exists_computableIn_extends hP
    (RecursiveIn.rfindOpt (computableIn₂_raceStep X))
  refine ⟨g, hg, fun c₀ c₁ n hdisj => ?_⟩
  cases hval : g (c₀, c₁, n)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro h₀
    have h₁ : ¬ (Code.eval X.oracle c₁ n).Dom := hdisj.resolve_left (not_not.2 h₀)
    have htrue := hext (c₀, c₁, n) true (mem_rfindOpt_raceStep_true h₀ h₁)
    simp [hval] at htrue
  · simp only [↓reduceIte]
    intro h₁
    have h₀ : ¬ (Code.eval X.oracle c₀ n).Dom := hdisj.resolve_right (not_not.2 h₁)
    have hfalse := hext (c₀, c₁, n) false (mem_rfindOpt_raceStep_false h₀ h₁)
    simp [hval] at hfalse

/-- A `P`-computable `DNC₂(X)` function selects a true disjunct from any pair of `Π⁰₁(X)`
predicates on a `Primcodable` type. -/
theorem IsDNC2.exists_computableIn_select_pi01 {α : Type*} [Primcodable α] {P X : Set ℕ}
    {f : ℕ → Bool} (hP : ComputableIn {P.oracle} f) (hf : IsDNC2 X f)
    {Q₀ Q₁ : α → Prop} (h₀ : IsPi X 1 Q₀) (h₁ : IsPi X 1 Q₁) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧
      ∀ a, (Q₀ a ∨ Q₁ a) → if g a then Q₁ a else Q₀ a := by
  obtain ⟨u, hu, hsel⟩ := hf.exists_computableIn_uniform_select_pi01 hP
  obtain ⟨c₀, hc₀⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 h₀)
  obtain ⟨c₁, hc₁⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 h₁)
  have hQ₀ : ∀ a, Q₀ a ↔ ¬ (Code.eval X.oracle c₀ (encode a)).Dom := fun a => by
    simpa [not_iff_comm] using (hc₀ a).not
  have hQ₁ : ∀ a, Q₁ a ↔ ¬ (Code.eval X.oracle c₁ (encode a)).Dom := fun a => by
    simpa [not_iff_comm] using (hc₁ a).not
  have hargs : ComputableIn {P.oracle} (fun a : α => (c₀, c₁, encode a)) :=
    (ComputableIn.const c₀).pair ((ComputableIn.const c₁).pair Primrec.encode.computableIn)
  refine ⟨fun a => u (c₀, c₁, encode a), hu.comp hargs, fun a ha => ?_⟩
  have hres := hsel c₀ c₁ (encode a) (ha.imp (hQ₀ a).1 (hQ₁ a).1)
  cases hval : u (c₀, c₁, encode a)
  · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hres ⊢
    exact (hQ₀ a).2 hres
  · simp only [hval, ↓reduceIte] at hres ⊢
    exact (hQ₁ a).2 hres

/-- A `P`-computable `DNC₂(X)` function computes a Boolean separator for any pair of disjoint
`Σ⁰₁(X)` sets on a `Primcodable` type. -/
theorem IsDNC2.exists_computableIn_separates_isSigma_one {α : Type*} [Primcodable α]
    {P X : Set ℕ} {f : ℕ → Bool} (hP : ComputableIn {P.oracle} f) (hf : IsDNC2 X f)
    {A B : Set α} (hA : IsSigma X 1 (· ∈ A)) (hB : IsSigma X 1 (· ∈ B)) (hAB : Disjoint A B) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧
      (∀ a ∈ A, g a = true) ∧ (∀ a ∈ B, g a = false) := by
  obtain ⟨g, hg, hsel⟩ := hf.exists_computableIn_select_pi01 hP
    (isPi_not_iff.2 hA) (isPi_not_iff.2 hB)
  refine ⟨g, hg, fun a haA => ?_, fun a haB => ?_⟩
  · have hres := hsel a (Or.inr fun haB => Set.disjoint_left.1 hAB haA haB)
    cases hval : g a <;> simp_all
  · have hres := hsel a (Or.inl fun haA => Set.disjoint_left.1 hAB haA haB)
    cases hval : g a <;> simp_all

end Consequences

section Equivalences

/-- The oracle `P` computes a `DNC₂(X)` function if and only if every partial `X`-recursive
Boolean function `ψ : ℕ →. Bool` has a total `P`-computable extension [DM, Thm. 2.8.25]. -/
theorem exists_computableIn_isDNC2_iff_forall_extends_bool (P X : Set ℕ) :
    (∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f) ↔
      ∀ ψ : ℕ →. Bool, RecursiveIn {X.oracle} ψ →
        ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧ ∀ n b, b ∈ ψ n → g n = b := by
  refine ⟨fun ⟨_, hP, hf⟩ _ hψ => hf.exists_computableIn_extends hP hψ, fun h => ?_⟩
  let flipOpt : ℕ → Option Bool := fun y =>
    if y = 0 then some true else if y = 1 then some false else none
  have hflipOpt : Computable flipOpt :=
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const (some true))
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
        (Primrec.const (some false)) (Primrec.const none))).to_comp
  have hflip : Partrec (fun y : ℕ => (flipOpt y : Part Bool)) := Computable.ofOption hflipOpt
  let ψ : ℕ →. Bool := fun e =>
    (Code.eval X.oracle (ofNat Code e) e).bind fun y => (flipOpt y : Part Bool)
  have hψ : RecursiveIn {X.oracle} ψ := by
    rw [RecursiveIn.iff_nat_map_encode]
    have hmap : Nat.Partrec (fun y : ℕ => ((flipOpt y : Part Bool)).map encode) :=
      Partrec.nat_iff.1 (Partrec.map hflip (Computable.encode.comp Computable.snd))
    refine (Nat.RecursiveIn.comp hmap.recursiveIn X.recursiveIn_eval_diag).of_eq fun e => ?_
    simp [ψ, Part.map_bind]
  obtain ⟨g, hg, hext⟩ := h ψ hψ
  refine ⟨g, hg, isDNC2_iff_separates_diagonal.2 fun e => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
  · exact hext e true (Part.mem_bind h0 (by simp [flipOpt]))
  · exact hext e false (Part.mem_bind h1 (by simp [flipOpt]))

/-- The oracle `P` computes a `DNC₂(X)` function if and only if every pair of disjoint `Σ⁰₁(X)`
subsets of `ℕ` is separated by a set Turing reducible to `P` [DM, Prop. 2.8.14, Thm. 2.8.25]. -/
theorem exists_computableIn_isDNC2_iff_forall_separates_isSigma_one (P X : Set ℕ) :
    (∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f) ↔
      ∀ A B : Set ℕ, IsSigma X 1 (· ∈ A) → IsSigma X 1 (· ∈ B) → Disjoint A B →
        ∃ C : Set ℕ, TuringReducible C.oracle P.oracle ∧ A ⊆ C ∧ Disjoint C B := by
  constructor
  · rintro ⟨_, hP, hf⟩ A B hA hB hAB
    obtain ⟨g, hg, hgA, hgB⟩ := hf.exists_computableIn_separates_isSigma_one hP hA hB hAB
    refine ⟨{n | g n = true},
      isSigma_zero_mem_iff_turingReducible.1 (isSigma_zero_iff.2 ⟨g, hg, fun _ => Iff.rfl⟩),
      fun n hn => hgA n hn, Set.disjoint_left.2 fun n hnC hnB => ?_⟩
    simp [hgB n hnB] at hnC
  · intro h
    let A : Set ℕ := {e | 0 ∈ Code.eval X.oracle (ofNat Code e) e}
    let B : Set ℕ := {e | 1 ∈ Code.eval X.oracle (ofNat Code e) e}
    have hdiag : RecursiveIn {X.oracle} (fun e : ℕ => Code.eval X.oracle (ofNat Code e) e) :=
      RecursiveIn.iff_nat.2 X.recursiveIn_eval_diag
    have hsig_sing : ∀ k : ℕ, IsSigma X 1 (· ∈ ({k} : Set ℕ)) := fun k =>
      (isSigma_zero_empty_iff_computablePred.2
        (Primrec.eq.comp Primrec.id (Primrec.const k)).computablePred).of_empty.one_of_zero
    have hA : IsSigma X 1 (· ∈ A) :=
      (hdiag.isSigma_one_mem_preimage (hsig_sing 0)).of_eq fun e => by
        simp [A, PFun.preimage, PFun.graph']
    have hB : IsSigma X 1 (· ∈ B) :=
      (hdiag.isSigma_one_mem_preimage (hsig_sing 1)).of_eq fun e => by
        simp [B, PFun.preimage, PFun.graph']
    have hAB : Disjoint A B := Set.disjoint_left.2 fun e h0 h1 =>
      zero_ne_one (Part.mem_unique h0 h1)
    obtain ⟨C, hCP, hAC, hCB⟩ := h A B hA hB hAB
    obtain ⟨f, hf, hdec⟩ := isSigma_zero_iff.1 (isSigma_zero_mem_iff_turingReducible.2 hCP)
    refine ⟨f, hf, isDNC2_iff_separates_diagonal.2 fun e => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
    · exact (hdec e).2 (hAC h0)
    · cases hb : f e
      · rfl
      · exact False.elim (Set.disjoint_left.1 hCB ((hdec e).1 hb) h1)

/-- The oracle `P` computes a `DNC₂(X)` function if and only if for every pair of `Π⁰₁(X)`
predicates on `ℕ`, a `P`-computable function selects a true disjunct wherever one holds
[DM, Thm. 2.8.25]. -/
theorem exists_computableIn_isDNC2_iff_forall_select_pi01 (P X : Set ℕ) :
    (∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f) ↔
      ∀ Q₀ Q₁ : ℕ → Prop, IsPi X 1 Q₀ → IsPi X 1 Q₁ →
        ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧
          ∀ n, (Q₀ n ∨ Q₁ n) → if g n then Q₁ n else Q₀ n := by
  refine ⟨fun ⟨_, hP, hf⟩ _ _ h₀ h₁ => hf.exists_computableIn_select_pi01 hP h₀ h₁, fun h => ?_⟩
  refine (exists_computableIn_isDNC2_iff_forall_separates_isSigma_one P X).2 fun A B hA hB hAB => ?_
  obtain ⟨g, hg, hsel⟩ := h (fun n => n ∉ A) (fun n => n ∉ B)
    (isPi_not_iff.2 hA) (isPi_not_iff.2 hB)
  refine ⟨{n | g n = true},
    isSigma_zero_mem_iff_turingReducible.1 (isSigma_zero_iff.2 ⟨g, hg, fun _ => Iff.rfl⟩),
    fun n hnA => ?_, Set.disjoint_left.2 fun n hnC hnB => ?_⟩
  · have hres := hsel n (Or.inr fun hnB => Set.disjoint_left.1 hAB hnA hnB)
    cases hval : g n <;> simp_all
  · have hres := hsel n (Or.inl fun hnA => Set.disjoint_left.1 hAB hnA hnB)
    cases hval : g n <;> simp_all

/-- The oracle `P` computes a `DNC₂(X)` function if and only if a single `P`-computable function
uniformly selects a diverging program from any pair of single-oracle programs at least one of
which diverges on `n` relative to `X` [DM, Thm. 2.8.25]. -/
theorem exists_computableIn_isDNC2_iff_uniform_select_pi01 (P X : Set ℕ) :
    (∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f) ↔
      ∃ g : Code × Code × ℕ → Bool, ComputableIn {P.oracle} g ∧
        ∀ c₀ c₁ n,
          (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
          if g (c₀, c₁, n) then ¬ (Code.eval X.oracle c₁ n).Dom
          else ¬ (Code.eval X.oracle c₀ n).Dom := by
  refine ⟨fun ⟨_, hP, hf⟩ => hf.exists_computableIn_uniform_select_pi01 hP, ?_⟩
  rintro ⟨u, hu, hsel⟩
  refine (exists_computableIn_isDNC2_iff_forall_select_pi01 P X).2 fun Q₀ Q₁ h₀ h₁ => ?_
  obtain ⟨c₀, hc₀⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 h₀)
  obtain ⟨c₁, hc₁⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 h₁)
  have hQ₀ : ∀ n, Q₀ n ↔ ¬ (Code.eval X.oracle c₀ n).Dom := fun n => by
    simpa [not_iff_comm] using (hc₀ n).not
  have hQ₁ : ∀ n, Q₁ n ↔ ¬ (Code.eval X.oracle c₁ n).Dom := fun n => by
    simpa [not_iff_comm] using (hc₁ n).not
  have hargs : ComputableIn {P.oracle} (fun n : ℕ => (c₀, c₁, n)) :=
    (ComputableIn.const c₀).pair ((ComputableIn.const c₁).pair ComputableIn.id)
  refine ⟨fun n => u (c₀, c₁, n), hu.comp hargs, fun n hn => ?_⟩
  have hres := hsel c₀ c₁ n (hn.imp (hQ₀ n).1 (hQ₁ n).1)
  cases hval : u (c₀, c₁, n)
  · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hres ⊢
    exact (hQ₀ n).2 hres
  · simp only [hval, ↓reduceIte] at hres ⊢
    exact (hQ₁ n).2 hres

end Equivalences

section Degrees

/-- The Turing jump `X'` computes a `DNC₂(X)` function. -/
theorem exists_computableIn_jump_isDNC2 (X : Set ℕ) :
    ∃ f : ℕ → Bool, ComputableIn {X.jump.oracle} f ∧ IsDNC2 X f :=
  (exists_computableIn_isDNC2_iff_forall_separates_isSigma_one X.jump X).2 fun A _ hA _ hAB =>
    ⟨A, hA.oneOneReducible_jump.to_many_one.turingReducible_oracle, Set.Subset.rfl, hAB⟩

/-- Existence of a `P`-computable `DNC₂(X)` function is upward closed in `P` under Turing
reducibility. -/
theorem exists_computableIn_isDNC2_of_turingReducible_left {P Q X : Set ℕ}
    (hPQ : TuringReducible P.oracle Q.oracle)
    (h : ∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f) :
    ∃ f : ℕ → Bool, ComputableIn {Q.oracle} f ∧ IsDNC2 X f := by
  obtain ⟨f, hP, hf⟩ := h
  exact ⟨f, hP.subst (by simpa using hPQ), hf⟩

/-- Existence of a `P`-computable `DNC₂(X)` function is downward closed in `X` under Turing
reducibility. -/
theorem exists_computableIn_isDNC2_of_turingReducible_right {P X Y : Set ℕ}
    (hYX : TuringReducible Y.oracle X.oracle)
    (h : ∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f) :
    ∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 Y f := by
  rw [exists_computableIn_isDNC2_iff_forall_extends_bool] at h ⊢
  intro ψ hψ
  exact h ψ (hψ.subst (by simpa using hYX))

/-- Existence of a `P`-computable `DNC₂(X)` function depends only on the Turing degrees of `P`
and `X`. -/
theorem exists_computableIn_isDNC2_congr {P Q X Y : Set ℕ}
    (hPQ : TuringEquivalent P.oracle Q.oracle) (hXY : TuringEquivalent X.oracle Y.oracle) :
    (∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f) ↔
      ∃ f : ℕ → Bool, ComputableIn {Q.oracle} f ∧ IsDNC2 Y f :=
  ⟨fun h => exists_computableIn_isDNC2_of_turingReducible_right hXY.2
      (exists_computableIn_isDNC2_of_turingReducible_left hPQ.1 h),
    fun h => exists_computableIn_isDNC2_of_turingReducible_right hXY.1
      (exists_computableIn_isDNC2_of_turingReducible_left hPQ.2 h)⟩

/-- No oracle Turing reducible to `X` computes a `DNC₂(X)` function. -/
theorem not_exists_computableIn_isDNC2_of_turingReducible {P X : Set ℕ}
    (hPX : TuringReducible P.oracle X.oracle) :
    ¬ ∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f := fun h =>
  let ⟨_, hX, hf⟩ := exists_computableIn_isDNC2_of_turingReducible_left hPX h
  hf.not_computableIn hX

end Degrees

end TauCeti.SecondOrderArithmetic
