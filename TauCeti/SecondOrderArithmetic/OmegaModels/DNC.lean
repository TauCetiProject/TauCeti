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
import TauCeti.Computability.SingleOracle.Staged.Basic
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Computability.Staged.Partial.Race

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
* selecting a true disjunct from any pair of `Π⁰₁(X)` predicates wherever at least one predicate
  holds, both for individual pairs (`exists_computableIn_isDNC2_iff_forall_select_pi01`) and
  uniformly in program indices (`exists_computableIn_isDNC2_iff_uniform_select_pi01`).

We also record that `X.jump` computes a `DNC₂(X)` function (`exists_computableIn_jump_isDNC2`),
that no oracle Turing reducible to `X` computes one
(`not_exists_computableIn_isDNC2_of_turingReducible`), and that existence of a `P`-computable
`DNC₂(X)` function is upward closed in `P`, downward closed in `X`, and Turing-degree invariant in
both oracles.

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

/-- `IsDNC2 X f` says that `encode (f (encode c))` is never in `Code.eval X.oracle c (encode c)`.
-/
theorem isDNC2_iff_forall_notMem {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔ ∀ c : Code, encode (f (encode c)) ∉ Code.eval X.oracle c (encode c) := by
  refine isDNC2_def.trans (forall_congr' fun c => ?_)
  rw [← Code.encodeCode_eq, ne_eq, Part.eq_some_iff]
  cases f c.encodeCode <;> simp

/-- Index-indexed form of `IsDNC2`: for every `e : ℕ`, the `e`-th program on input `e` does not
output `encode (f e)`. -/
theorem isDNC2_iff_forall_nat {X : Set ℕ} {f : ℕ → Bool} :
    IsDNC2 X f ↔ ∀ e : ℕ, encode (f e) ∉ Code.eval X.oracle (ofNat Code e) e := by
  rw [isDNC2_iff_forall_notMem]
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
  exact isDNC2_iff_forall_notMem.1 hf c hmem

end Basic

section Consequences

/-- A `P`-computable `DNC₂(X)` function yields a total `P`-computable extension of every partial
`X`-recursive Boolean function on any `Primcodable` type. -/
theorem IsDNC2.exists_computableIn_extends {α : Type*} [Primcodable α] {P X : Set ℕ}
    {f : ℕ → Bool} (hP : ComputableIn {P.oracle} f) (hf : IsDNC2 X f)
    {ψ : α →. Bool} (hψ : RecursiveIn {X.oracle} ψ) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧ ∀ a b, b ∈ ψ a → g a = b := by
  obtain ⟨c₀, hc₀⟩ := Code.exists_code.1 hψ
  let idx : α → ℕ := fun a => (Code.boolNot c₀).haltingIndex (encode a)
  have hidx : Primrec idx :=
    Code.primrec₂_haltingIndex.comp (Primrec.const (Code.boolNot c₀)) Primrec.encode
  refine ⟨fun a => f (idx a), hP.comp hidx.computableIn, fun a b hb => ?_⟩
  have hmem₀ : encode b ∈ Code.eval X.oracle c₀ (encode a) := by
    rw [hc₀]
    exact Part.mem_bind (a := a) (by simp [encodek]) ((Part.mem_map_iff encode).2 ⟨b, hb, rfl⟩)
  have hnot : Code.eval X.oracle (Code.boolNot c₀) (encode a) = Part.some (encode (!b)) :=
    Code.eval_boolNot X.oracle c₀ (encode a) b hmem₀
  have hne : encode (f (idx a)) ∉ Code.eval X.oracle (ofNat Code (idx a)) (idx a) :=
    isDNC2_iff_forall_nat.1 hf (idx a)
  dsimp only [idx] at hne
  rw [Code.ofNat_haltingIndex, Code.eval_fixInput, hnot] at hne
  by_contra hne'
  have hflip : f (idx a) = !b := by
    cases b <;> cases hfa : f (idx a) <;> simp_all
  exact hne (by simp [idx, hflip])

/-- A `P`-computable `DNC₂(X)` function uniformly selects a diverging program from any pair of
single-oracle programs at least one of which diverges on input `n` relative to `X`. -/
theorem IsDNC2.exists_computableIn_uniform_select_pi01 {P X : Set ℕ} {f : ℕ → Bool}
    (hP : ComputableIn {P.oracle} f) (hf : IsDNC2 X f) :
    ∃ g : Code × Code × ℕ → Bool, ComputableIn {P.oracle} g ∧
      ∀ c₀ c₁ n,
        (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
        if g (c₀, c₁, n) then ¬ (Code.eval X.oracle c₁ n).Dom
        else ¬ (Code.eval X.oracle c₀ n).Dom := by
  obtain ⟨E, hE, hEeval⟩ :=
    (recursiveIn_iff_exists_stagedPartial (X.indicator 1)
      (fun p : Code × ℕ => Code.eval ((X.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) p.1 p.2)).1
      (Code.recursiveIn₂_eval (X.indicator 1))
  rw [← X.oracle_eq_indicator] at hE hEeval
  let P₀ : StagedPartial (Code × Code × ℕ) ℕ := E.comap fun q => (q.1, q.2.2)
  let P₁ : StagedPartial (Code × Code × ℕ) ℕ := E.comap fun q => (q.2.1, q.2.2)
  let R : StagedPartial (Code × Code × ℕ) Bool := (P₀.race P₁).map Sum.isLeft
  have hP₀ : ComputableIn₂ {X.oracle} P₀.stage :=
    E.computableIn₂_stage_comap hE
      (ComputableIn.fst.pair (ComputableIn.snd.comp ComputableIn.snd))
  have hP₁ : ComputableIn₂ {X.oracle} P₁.stage :=
    E.computableIn₂_stage_comap hE
      ((ComputableIn.fst.comp ComputableIn.snd).pair (ComputableIn.snd.comp ComputableIn.snd))
  have htag : Primrec (Sum.isLeft : ℕ ⊕ ℕ → Bool) :=
    (Primrec.sumCasesOn Primrec.id (Primrec.const true).to₂ (Primrec.const false).to₂).of_eq
      fun w => by cases w <;> rfl
  have hR : ComputableIn₂ {X.oracle} R.stage :=
    (P₀.race P₁).computableIn₂_stage_map (P₀.computableIn₂_stage_race hP₀ hP₁) htag.computableIn
  obtain ⟨g, hg, hext⟩ := hf.exists_computableIn_extends hP (R.recursiveIn_eval hR)
  refine ⟨g, hg, fun c₀ c₁ n hdisj => ?_⟩
  have hPeval₀ : P₀.eval (c₀, c₁, n) = Code.eval X.oracle c₀ n := by
    simpa [P₀] using congr_fun hEeval (c₀, n)
  have hPeval₁ : P₁.eval (c₀, c₁, n) = Code.eval X.oracle c₁ n := by
    simpa [P₁] using congr_fun hEeval (c₁, n)
  by_cases hdom : ((P₀.race P₁).eval (c₀, c₁, n)).Dom
  · obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 hdom
    have hgw : g (c₀, c₁, n) = w.isLeft :=
      hext (c₀, c₁, n) w.isLeft (by simpa [R] using Part.mem_map Sum.isLeft hw)
    cases w with
    | inl y =>
      have h₀ : (Code.eval X.oracle c₀ n).Dom :=
        hPeval₀ ▸ Part.dom_iff_mem.2 ⟨y, P₀.mem_eval_of_inl_mem_eval_race hw⟩
      simpa [hgw] using hdisj.resolve_left (not_not.2 h₀)
    | inr z =>
      have h₁ : (Code.eval X.oracle c₁ n).Dom :=
        hPeval₁ ▸ Part.dom_iff_mem.2 ⟨z, P₀.mem_eval_of_inr_mem_eval_race hw⟩
      simpa [hgw] using hdisj.resolve_right (not_not.2 h₁)
  · rw [P₀.dom_eval_race P₁, hPeval₀, hPeval₁, not_or] at hdom
    cases g (c₀, c₁, n) <;> simp [hdom.1, hdom.2]

private theorem exists_computableIn_select_pi01_of_uniform {α : Type*} [Primcodable α]
    {P X : Set ℕ} {u : Code × Code × ℕ → Bool} (hu : ComputableIn {P.oracle} u)
    (hsel : ∀ c₀ c₁ n,
      (¬ (Code.eval X.oracle c₀ n).Dom ∨ ¬ (Code.eval X.oracle c₁ n).Dom) →
      if u (c₀, c₁, n) then ¬ (Code.eval X.oracle c₁ n).Dom
      else ¬ (Code.eval X.oracle c₀ n).Dom)
    {Q₀ Q₁ : α → Prop} (h₀ : IsPi X 1 Q₀) (h₁ : IsPi X 1 Q₁) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧
      ∀ a, (Q₀ a ∨ Q₁ a) → if g a then Q₁ a else Q₀ a := by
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

private theorem separates_of_select_notMem {α : Type*} {A B : Set α} {g : α → Bool}
    (hAB : Disjoint A B)
    (hsel : ∀ a, (a ∉ A ∨ a ∉ B) → if g a then a ∉ B else a ∉ A) :
    (∀ a ∈ A, g a = true) ∧ (∀ a ∈ B, g a = false) := by
  refine ⟨fun a haA => ?_, fun a haB => ?_⟩
  · have hres := hsel a (Or.inr fun haB => Set.disjoint_left.1 hAB haA haB)
    cases hval : g a <;> simp_all
  · have hres := hsel a (Or.inl fun haA => Set.disjoint_left.1 hAB haA haB)
    cases hval : g a <;> simp_all

/-- A `P`-computable `DNC₂(X)` function selects a true disjunct from any pair of `Π⁰₁(X)`
predicates on a `Primcodable` type wherever at least one predicate holds. -/
theorem IsDNC2.exists_computableIn_select_pi01 {α : Type*} [Primcodable α] {P X : Set ℕ}
    {f : ℕ → Bool} (hP : ComputableIn {P.oracle} f) (hf : IsDNC2 X f)
    {Q₀ Q₁ : α → Prop} (h₀ : IsPi X 1 Q₀) (h₁ : IsPi X 1 Q₁) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧
      ∀ a, (Q₀ a ∨ Q₁ a) → if g a then Q₁ a else Q₀ a := by
  obtain ⟨u, hu, hsel⟩ := hf.exists_computableIn_uniform_select_pi01 hP
  exact exists_computableIn_select_pi01_of_uniform hu hsel h₀ h₁

/-- A `P`-computable `DNC₂(X)` function computes a Boolean separator for any pair of disjoint
`Σ⁰₁(X)` sets on a `Primcodable` type. -/
theorem IsDNC2.exists_computableIn_separates_isSigma_one {α : Type*} [Primcodable α]
    {P X : Set ℕ} {f : ℕ → Bool} (hP : ComputableIn {P.oracle} f) (hf : IsDNC2 X f)
    {A B : Set α} (hA : IsSigma X 1 (· ∈ A)) (hB : IsSigma X 1 (· ∈ B)) (hAB : Disjoint A B) :
    ∃ g : α → Bool, ComputableIn {P.oracle} g ∧
      (∀ a ∈ A, g a = true) ∧ (∀ a ∈ B, g a = false) := by
  obtain ⟨g, hg, hsel⟩ := hf.exists_computableIn_select_pi01 hP
    (isPi_not_iff.2 hA) (isPi_not_iff.2 hB)
  exact ⟨g, hg, separates_of_select_notMem hAB hsel⟩

end Consequences

section Equivalences

/-- The oracle `P` computes a `DNC₂(X)` function if and only if every partial `X`-recursive
Boolean function `ψ : ℕ →. Bool` has a total `P`-computable extension [DM, Thm. 2.8.25]. -/
theorem exists_computableIn_isDNC2_iff_forall_extends_bool (P X : Set ℕ) :
    (∃ f : ℕ → Bool, ComputableIn {P.oracle} f ∧ IsDNC2 X f) ↔
      ∀ ψ : ℕ →. Bool, RecursiveIn {X.oracle} ψ →
        ∃ g : ℕ → Bool, ComputableIn {P.oracle} g ∧ ∀ n b, b ∈ ψ n → g n = b := by
  refine ⟨fun ⟨_, hP, hf⟩ _ hψ => hf.exists_computableIn_extends hP hψ, fun h => ?_⟩
  let flipOpt : ℕ → Option Bool := fun y => (decode y : Option Bool).map (!·)
  have hflipOpt : Computable flipOpt :=
    ((Primrec.option_map₁ Primrec.not).comp Primrec.decode).to_comp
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
  obtain ⟨hgA, hgB⟩ := separates_of_select_notMem hAB hsel
  refine ⟨{n | g n = true},
    isSigma_zero_mem_iff_turingReducible.1 (isSigma_zero_iff.2 ⟨g, hg, fun _ => Iff.rfl⟩),
    fun n hn => hgA n hn, Set.disjoint_left.2 fun n hnC hnB => ?_⟩
  simp [hgB n hnB] at hnC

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
  exact (exists_computableIn_isDNC2_iff_forall_select_pi01 P X).2 fun _ _ h₀ h₁ =>
    exists_computableIn_select_pi01_of_uniform hu hsel h₀ h₁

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
