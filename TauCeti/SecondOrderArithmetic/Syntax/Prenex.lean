/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Hierarchy
import TauCeti.ModelTheory.Semantics

/-!
# Prenex normal form and definability combinators for `L₂`

This file provides level-preserving prenex combinators and a prenex normal form conversion for
arithmetical `L₂`-formulas over `TauCeti.SecondOrderArithmetic.Syntax.Hierarchy`:

* `TauCeti.SecondOrder.BoundedFormula.prenexInf`, `prenexSup`, `prenexImp`, `prenexExLtN`, and
  `prenexAllLtN`: level-preserving prenex combinators for conjunction, disjunction, implication,
  and bounded number quantifiers (inspired by `Mathlib.ModelTheory.Complexity`).
* `TauCeti.SecondOrder.BoundedFormula.toPrenex` and `prenexLevel`: prenex normal form converting
  every `IsArithmetical` formula into a semantically equivalent `IsSigma0` formula while
  preserving `Σ⁰₀` formulas verbatim.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.3.1, II.1.2, III.1.1, III.1.3.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §5.2.1.
-/

public section

universe u' v' w

namespace TauCeti.SecondOrder.BoundedFormula

open FirstOrder.Language TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

section Prenex

variable {α : Type u'} {β : Type v'}

private def opProp (isAnd : Bool) (P Q : Prop) : Prop :=
  if isAnd then P ∧ Q else P ∨ Q

private theorem opProp_exists_right {γ : Type*} [Nonempty γ] (isAnd : Bool)
    (P : Prop) (Q : γ → Prop) :
    opProp isAnd P (∃ x, Q x) ↔ ∃ x, opProp isAnd P (Q x) := by
  cases isAnd
  · constructor
    · rintro (hP | ⟨x, hQ⟩)
      · obtain ⟨x₀⟩ := ‹Nonempty γ›
        exact ⟨x₀, Or.inl hP⟩
      · exact ⟨x, Or.inr hQ⟩
    · rintro ⟨x, hP | hQ⟩
      · exact Or.inl hP
      · exact Or.inr ⟨x, hQ⟩
  · exact ⟨fun ⟨hP, x, hQ⟩ => ⟨x, hP, hQ⟩, fun ⟨x, hP, hQ⟩ => ⟨hP, x, hQ⟩⟩

private theorem opProp_exists_left {γ : Type*} [Nonempty γ] (isAnd : Bool)
    (P : γ → Prop) (Q : Prop) :
    opProp isAnd (∃ x, P x) Q ↔ ∃ x, opProp isAnd (P x) Q := by
  cases isAnd
  · constructor
    · rintro (⟨x, hP⟩ | hQ)
      · exact ⟨x, Or.inl hP⟩
      · obtain ⟨x₀⟩ := ‹Nonempty γ›
        exact ⟨x₀, Or.inr hQ⟩
    · rintro ⟨x, hP | hQ⟩
      · exact Or.inl ⟨x, hP⟩
      · exact Or.inr hQ
  · exact ⟨fun ⟨⟨x, hP⟩, hQ⟩ => ⟨x, hP, hQ⟩, fun ⟨x, hP, hQ⟩ => ⟨⟨x, hP⟩, hQ⟩⟩

private theorem opProp_forall_right {γ : Type*} [Nonempty γ] (isAnd : Bool)
    (P : Prop) (Q : γ → Prop) :
    opProp isAnd P (∀ x, Q x) ↔ ∀ x, opProp isAnd P (Q x) := by
  cases isAnd
  · exact ⟨fun h x => h.imp id fun hQ => hQ x, fun h => by
      by_cases hP : P
      · exact Or.inl hP
      · exact Or.inr fun x => (h x).resolve_left hP⟩
  · exact ⟨fun ⟨hP, hQ⟩ x => ⟨hP, hQ x⟩, fun h => by
      obtain ⟨x₀⟩ := ‹Nonempty γ›
      exact ⟨(h x₀).1, fun x => (h x).2⟩⟩

private theorem opProp_forall_left {γ : Type*} [Nonempty γ] (isAnd : Bool)
    (P : γ → Prop) (Q : Prop) :
    opProp isAnd (∀ x, P x) Q ↔ ∀ x, opProp isAnd (P x) Q := by
  cases isAnd
  · exact ⟨fun h x => h.imp (fun hP => hP x) id, fun h => by
      by_cases hQ : Q
      · exact Or.inr hQ
      · exact Or.inl fun x => (h x).resolve_right hQ⟩
  · exact ⟨fun ⟨hP, hQ⟩ x => ⟨hP x, hQ⟩, fun h => by
      obtain ⟨x₀⟩ := ‹Nonempty γ›
      exact ⟨fun x => (h x).1, (h x₀).2⟩⟩

private def baseOp (isAnd : Bool) {n s : ℕ} (φ ψ : BoundedFormula L2 α β n s) :
    BoundedFormula L2 α β n s :=
  if isAnd then φ ⊓ ψ else φ ⊔ ψ

private theorem realize_baseOp {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (isAnd : Bool) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s) :
    (baseOp isAnd φ ψ).Realize M v xs V Xs ↔
      opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs) := by
  cases isAnd <;> simp [baseOp, opProp]

private theorem isSigma00_baseOp (isAnd : Bool) {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsSigma00) (hψ : ψ.IsSigma00) : (baseOp isAnd φ ψ).IsSigma00 := by
  cases isAnd
  · exact hφ.sup hψ
  · exact hφ.inf hψ

private def wrapQ (isEx : Bool) {n s : ℕ} (φ : BoundedFormula L2 α β (n + 1) s) :
    BoundedFormula L2 α β n s :=
  if isEx then ∃ⁿ φ else ∀ⁿ φ

private theorem sizeOf_wrapQ (isEx : Bool) {n s : ℕ} (φ : BoundedFormula L2 α β (n + 1) s) :
    sizeOf φ < sizeOf (wrapQ isEx φ) := by
  cases isEx <;> simp [wrapQ, exN_def, not_def, bot_def] <;> omega

private theorem isArithLevel_wrapQ (isEx : Bool) (k : ℕ) {n s : ℕ}
    {φ : BoundedFormula L2 α β (n + 1) s} (h : φ.IsArithLevel isEx (k + 1)) :
    (wrapQ isEx φ).IsArithLevel isEx (k + 1) := by
  cases isEx <;> [exact .allN h; exact .exN h]

private theorem isArithLevel_of_wrapQ {b' : Bool} (isEx : Bool) {k n s : ℕ}
    {φ : BoundedFormula L2 α β (n + 1) s} (h : (wrapQ isEx φ).IsArithLevel b' k)
    (hnot : ¬ (wrapQ isEx φ).IsSigma00) : φ.IsArithLevel isEx k := by
  cases isEx <;> [exact isArithLevel_of_allN h hnot; exact isArithLevel_of_exN h hnot]

private theorem isArithLevel_not_of_ne_wrapQ (isEx : Bool) {k n s : ℕ}
    {φ : BoundedFormula L2 α β n s} (h : φ.IsArithLevel isEx (k + 1))
    (hne : ∀ ψ, φ ≠ wrapQ isEx ψ) : φ.IsArithLevel (!isEx) k := by
  cases isEx <;>
    [exact isArithLevel_true_of_not_allN h hne; exact isArithLevel_false_of_not_exN h hne]

private def peelRight (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s) :
    ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s
  | _, φ, ψ =>
    if ψ.IsSigma00 then cont φ ψ
    else if isEx then
      match ψ with
      | .imp (.allN (.imp ψ₁ .falsum)) .falsum => ∃ⁿ (peelRight true cont φ.liftN ψ₁)
      | _ => cont φ ψ
    else
      match ψ with
      | .allN ψ₁ => ∀ⁿ (peelRight false cont φ.liftN ψ₁)
      | _ => cont φ ψ

private def peelLeft (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s) :
    ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s
  | _, φ, ψ =>
    if φ.IsSigma00 then peelRight isEx cont φ ψ
    else if isEx then
      match φ with
      | .imp (.allN (.imp φ₁ .falsum)) .falsum => ∃ⁿ (peelLeft true cont φ₁ ψ.liftN)
      | _ => peelRight true cont φ ψ
    else
      match φ with
      | .allN φ₁ => ∀ⁿ (peelLeft false cont φ₁ ψ.liftN)
      | _ => peelRight false cont φ ψ

private def prenexCombine (isAnd : Bool) : (b : Bool) → (k : ℕ) →
    {n s : ℕ} → BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
    BoundedFormula L2 α β n s
  | _, 0, _, _, φ, ψ => baseOp isAnd φ ψ
  | b, k + 1, _, _, φ, ψ =>
    peelLeft b (fun {_} φ' ψ' => prenexCombine isAnd (!b) k φ' ψ') φ ψ

private theorem peelRight_of_isSigma00 (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) (h : ψ.IsSigma00) :
    peelRight isEx cont φ ψ = cont φ ψ := by
  unfold peelRight; simp [h]

private theorem peelRight_wrapQ (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    {n : ℕ} (φ : BoundedFormula L2 α β n s) (ψ₁ : BoundedFormula L2 α β (n + 1) s)
    (h : ¬ (wrapQ isEx ψ₁).IsSigma00) :
    peelRight isEx cont φ (wrapQ isEx ψ₁) = wrapQ isEx (peelRight isEx cont φ.liftN ψ₁) := by
  cases isEx
  · simp only [wrapQ, Bool.false_eq_true, ↓reduceIte] at h ⊢
    conv_lhs => unfold peelRight
    simp [h]
  · simp only [wrapQ, ↓reduceIte] at h ⊢
    conv_lhs => rw [exN_def, not_def, not_def, bot_def]; unfold peelRight
    simp [← bot_def, ← not_def, ← exN_def, h]

private theorem peelRight_of_ne_wrapQ (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) (hne : ∀ χ, ψ ≠ wrapQ isEx χ) :
    peelRight isEx cont φ ψ = cont φ ψ := by
  by_cases hsig : ψ.IsSigma00
  · exact peelRight_of_isSigma00 isEx cont φ ψ hsig
  · cases isEx <;> unfold peelRight <;> simp only [hsig, ↓reduceIte, Bool.false_eq_true]
    · simp only [wrapQ, Bool.false_eq_true, ↓reduceIte] at hne
      split
      · exact absurd rfl (hne _)
      · rfl
    · simp only [wrapQ, ↓reduceIte, exN_def, not_def, bot_def] at hne
      split
      · exact absurd rfl (hne _)
      · rfl

private theorem peelLeft_of_isSigma00 (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) (h : φ.IsSigma00) :
    peelLeft isEx cont φ ψ = peelRight isEx cont φ ψ := by
  unfold peelLeft; simp [h]

private theorem peelLeft_wrapQ (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    {n : ℕ} (φ₁ : BoundedFormula L2 α β (n + 1) s) (ψ : BoundedFormula L2 α β n s)
    (h : ¬ (wrapQ isEx φ₁).IsSigma00) :
    peelLeft isEx cont (wrapQ isEx φ₁) ψ = wrapQ isEx (peelLeft isEx cont φ₁ ψ.liftN) := by
  cases isEx
  · simp only [wrapQ, Bool.false_eq_true, ↓reduceIte] at h ⊢
    conv_lhs => unfold peelLeft
    simp [h]
  · simp only [wrapQ, ↓reduceIte] at h ⊢
    conv_lhs => rw [exN_def, not_def, not_def, bot_def]; unfold peelLeft
    simp [← bot_def, ← not_def, ← exN_def, h]

private theorem peelLeft_of_ne_wrapQ (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) (hne : ∀ χ, φ ≠ wrapQ isEx χ) :
    peelLeft isEx cont φ ψ = peelRight isEx cont φ ψ := by
  by_cases hsig : φ.IsSigma00
  · exact peelLeft_of_isSigma00 isEx cont φ ψ hsig
  · cases isEx <;> unfold peelLeft <;> simp only [hsig, ↓reduceIte, Bool.false_eq_true]
    · simp only [wrapQ, Bool.false_eq_true, ↓reduceIte] at hne
      split
      · exact absurd rfl (hne _)
      · rfl
    · simp only [wrapQ, ↓reduceIte, exN_def, not_def, bot_def] at hne
      split
      · exact absurd rfl (hne _)
      · rfl

private theorem realize_wrapQ {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (isEx : Bool) {n s : ℕ} (φ : BoundedFormula L2 α β (n + 1) s)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (wrapQ isEx φ).Realize M v xs V Xs ↔
      if isEx then ∃ x : N, φ.Realize M v (Fin.snoc xs x) V Xs
      else ∀ x : N, φ.Realize M v (Fin.snoc xs x) V Xs := by
  cases isEx <;> simp [wrapQ]

private theorem opProp_quant_right {γ : Type*} [Nonempty γ] (isAnd isEx : Bool)
    (P : Prop) (Q : γ → Prop) :
    opProp isAnd P (if isEx then ∃ x, Q x else ∀ x, Q x) ↔
      if isEx then ∃ x, opProp isAnd P (Q x) else ∀ x, opProp isAnd P (Q x) := by
  cases isEx <;> [exact opProp_forall_right isAnd P Q; exact opProp_exists_right isAnd P Q]

private theorem opProp_quant_left {γ : Type*} [Nonempty γ] (isAnd isEx : Bool)
    (P : γ → Prop) (Q : Prop) :
    opProp isAnd (if isEx then ∃ x, P x else ∀ x, P x) Q ↔
      if isEx then ∃ x, opProp isAnd (P x) Q else ∀ x, opProp isAnd (P x) Q := by
  cases isEx <;> [exact opProp_forall_left isAnd P Q; exact opProp_exists_left isAnd P Q]

private theorem realize_peelRight {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (isAnd isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    (hcont : ∀ {n : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
      {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s),
      (cont φ ψ).Realize M v xs V Xs ↔
        opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs)) :
    ∀ {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) {v : α → N} {xs : Fin n → N}
      {V : β → CodedSet M} {Xs : Fin s → CodedSet M},
      (peelRight isEx cont φ ψ).Realize M v xs V Xs ↔
        opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs) := by
  suffices h : ∀ (sz : ℕ) {n : ℕ} (φ ψ : BoundedFormula L2 α β n s), sizeOf ψ = sz →
      ∀ {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M},
        (peelRight isEx cont φ ψ).Realize M v xs V Xs ↔
          opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs) from
    fun {n} φ ψ => h (sizeOf ψ) φ ψ rfl
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro n φ ψ hsz v xs V Xs
    have : Nonempty N := M.nonempty_carrier
    by_cases hsig : ψ.IsSigma00
    · rw [peelRight_of_isSigma00 isEx cont φ ψ hsig, hcont]
    · by_cases hw : ∃ ψ₁, ψ = wrapQ isEx ψ₁
      · obtain ⟨ψ₁, rfl⟩ := hw
        have hlt : sizeOf ψ₁ < sz := hsz ▸ sizeOf_wrapQ isEx ψ₁
        rw [peelRight_wrapQ isEx cont φ ψ₁ hsig, realize_wrapQ, realize_wrapQ]
        simp only [ih (sizeOf ψ₁) hlt φ.liftN ψ₁ rfl, realize_liftN, Fin.snoc_castSucc]
        exact (opProp_quant_right isAnd isEx _ _).symm
      · push Not at hw
        rw [peelRight_of_ne_wrapQ isEx cont φ ψ hw, hcont]

private theorem realize_peelLeft {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (isAnd isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    (hcont : ∀ {n : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
      {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s),
      (cont φ ψ).Realize M v xs V Xs ↔
        opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs)) :
    ∀ {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) {v : α → N} {xs : Fin n → N}
      {V : β → CodedSet M} {Xs : Fin s → CodedSet M},
      (peelLeft isEx cont φ ψ).Realize M v xs V Xs ↔
        opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs) := by
  suffices h : ∀ (sz : ℕ) {n : ℕ} (φ ψ : BoundedFormula L2 α β n s), sizeOf φ = sz →
      ∀ {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M},
        (peelLeft isEx cont φ ψ).Realize M v xs V Xs ↔
          opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs) from
    fun {n} φ ψ => h (sizeOf φ) φ ψ rfl
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro n φ ψ hsz v xs V Xs
    have : Nonempty N := M.nonempty_carrier
    by_cases hsig : φ.IsSigma00
    · rw [peelLeft_of_isSigma00 isEx cont φ ψ hsig, realize_peelRight isAnd isEx cont hcont]
    · by_cases hw : ∃ φ₁, φ = wrapQ isEx φ₁
      · obtain ⟨φ₁, rfl⟩ := hw
        have hlt : sizeOf φ₁ < sz := hsz ▸ sizeOf_wrapQ isEx φ₁
        rw [peelLeft_wrapQ isEx cont φ₁ ψ hsig, realize_wrapQ, realize_wrapQ]
        simp only [ih (sizeOf φ₁) hlt φ₁ ψ.liftN rfl, realize_liftN, Fin.snoc_castSucc]
        exact (opProp_quant_left isAnd isEx _ _).symm
      · push Not at hw
        rw [peelLeft_of_ne_wrapQ isEx cont φ ψ hw, realize_peelRight isAnd isEx cont hcont]

private theorem realize_prenexCombine {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (isAnd : Bool) : ∀ (b : Bool) (k : ℕ) {n s : ℕ} (φ ψ : BoundedFormula L2 α β n s)
      {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M},
      (prenexCombine isAnd b k φ ψ).Realize M v xs V Xs ↔
        opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs)
  | _, 0, _, _, φ, ψ => by simp [prenexCombine, realize_baseOp]
  | b, k + 1, _, _, φ, ψ =>
    realize_peelLeft isAnd b _ (fun φ' ψ' => realize_prenexCombine isAnd (!b) k φ' ψ') φ ψ

private theorem isArithLevel_peelRight (isEx : Bool) {k s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    (hcont : ∀ {n : ℕ} {φ ψ : BoundedFormula L2 α β n s},
      φ.IsArithLevel (!isEx) k → ψ.IsArithLevel (!isEx) k →
      (cont φ ψ).IsArithLevel (!isEx) k) :
    ∀ {n : ℕ} (φ ψ : BoundedFormula L2 α β n s),
      φ.IsArithLevel (!isEx) k → ψ.IsArithLevel isEx (k + 1) →
      (peelRight isEx cont φ ψ).IsArithLevel isEx (k + 1) := by
  suffices h : ∀ (sz : ℕ) {n : ℕ} (φ ψ : BoundedFormula L2 α β n s), sizeOf ψ = sz →
      φ.IsArithLevel (!isEx) k → ψ.IsArithLevel isEx (k + 1) →
      (peelRight isEx cont φ ψ).IsArithLevel isEx (k + 1) from
    fun {n} φ ψ => h (sizeOf ψ) φ ψ rfl
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro n φ ψ hsz hφ hψ
    by_cases hsig : ψ.IsSigma00
    · rw [peelRight_of_isSigma00 isEx cont φ ψ hsig]
      exact .lift (hcont hφ (.of_isSigma00 hsig))
    · by_cases hw : ∃ ψ₁, ψ = wrapQ isEx ψ₁
      · obtain ⟨ψ₁, rfl⟩ := hw
        have hlt : sizeOf ψ₁ < sz := hsz ▸ sizeOf_wrapQ isEx ψ₁
        rw [peelRight_wrapQ isEx cont φ ψ₁ hsig]
        exact isArithLevel_wrapQ isEx k
          (ih (sizeOf ψ₁) hlt φ.liftN ψ₁ rfl hφ.liftN (isArithLevel_of_wrapQ isEx hψ hsig))
      · push Not at hw
        rw [peelRight_of_ne_wrapQ isEx cont φ ψ hw]
        exact .lift (hcont hφ (isArithLevel_not_of_ne_wrapQ isEx hψ hw))

private theorem isArithLevel_peelLeft (isEx : Bool) {k s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    (hcont : ∀ {n : ℕ} {φ ψ : BoundedFormula L2 α β n s},
      φ.IsArithLevel (!isEx) k → ψ.IsArithLevel (!isEx) k →
      (cont φ ψ).IsArithLevel (!isEx) k) :
    ∀ {n : ℕ} (φ ψ : BoundedFormula L2 α β n s),
      φ.IsArithLevel isEx (k + 1) → ψ.IsArithLevel isEx (k + 1) →
      (peelLeft isEx cont φ ψ).IsArithLevel isEx (k + 1) := by
  suffices h : ∀ (sz : ℕ) {n : ℕ} (φ ψ : BoundedFormula L2 α β n s), sizeOf φ = sz →
      φ.IsArithLevel isEx (k + 1) → ψ.IsArithLevel isEx (k + 1) →
      (peelLeft isEx cont φ ψ).IsArithLevel isEx (k + 1) from
    fun {n} φ ψ => h (sizeOf φ) φ ψ rfl
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro n φ ψ hsz hφ hψ
    by_cases hsig : φ.IsSigma00
    · rw [peelLeft_of_isSigma00 isEx cont φ ψ hsig]
      exact isArithLevel_peelRight isEx cont hcont φ ψ (.of_isSigma00 hsig) hψ
    · by_cases hw : ∃ φ₁, φ = wrapQ isEx φ₁
      · obtain ⟨φ₁, rfl⟩ := hw
        have hlt : sizeOf φ₁ < sz := hsz ▸ sizeOf_wrapQ isEx φ₁
        rw [peelLeft_wrapQ isEx cont φ₁ ψ hsig]
        exact isArithLevel_wrapQ isEx k
          (ih (sizeOf φ₁) hlt φ₁ ψ.liftN rfl (isArithLevel_of_wrapQ isEx hφ hsig) hψ.liftN)
      · push Not at hw
        rw [peelLeft_of_ne_wrapQ isEx cont φ ψ hw]
        exact isArithLevel_peelRight isEx cont hcont φ ψ
          (isArithLevel_not_of_ne_wrapQ isEx hφ hw) hψ

private theorem isArithLevel_prenexCombine (isAnd : Bool) :
    ∀ (b : Bool) (k : ℕ) {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s},
      φ.IsArithLevel b k → ψ.IsArithLevel b k →
      (prenexCombine isAnd b k φ ψ).IsArithLevel b k
  | _, 0, _, _, _, _, hφ, hψ => by
    rw [isArithLevel_zero_iff] at hφ hψ ⊢
    exact isSigma00_baseOp isAnd hφ hψ
  | b, k + 1, _, _, φ, ψ, hφ, hψ =>
    isArithLevel_peelLeft b _ (fun {n} _ _ hφ' hψ' =>
      isArithLevel_prenexCombine isAnd (!b) k hφ' hψ') φ ψ hφ hψ

/-- Level-preserving prenex conjunction of `φ` and `ψ` at class `(b, k)`. -/
def prenexInf (b : Bool) (k : ℕ) {n s : ℕ} (φ ψ : BoundedFormula L2 α β n s) :
    BoundedFormula L2 α β n s :=
  prenexCombine true b k φ ψ

/-- Level-preserving prenex disjunction of `φ` and `ψ` at class `(b, k)`. -/
def prenexSup (b : Bool) (k : ℕ) {n s : ℕ} (φ ψ : BoundedFormula L2 α β n s) :
    BoundedFormula L2 α β n s :=
  prenexCombine false b k φ ψ

/-- Level-preserving prenex implication `φ ⟹ ψ` at class `(b, k)` (assuming `φ` has dual class
`(!b, k)` and `ψ` has class `(b, k)`). -/
def prenexImp (b : Bool) (k : ℕ) {n s : ℕ} (φ ψ : BoundedFormula L2 α β n s) :
    BoundedFormula L2 α β n s :=
  prenexSup b k φ.pushNot ψ

/-- Level-preserving bounded existential quantifier `(∃ x < t) φ` in `Σ⁰_{k+1}`. -/
def prenexExLtN (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) : BoundedFormula L2 α β n s :=
  ∃ⁿ (prenexInf true (k + 1) (L2.ltFormula (&(Fin.last n)) (t.liftAt 1 n)) φ)

/-- Level-preserving bounded universal quantifier `(∀ x < t) φ` in `Π⁰_{k+1}`. -/
def prenexAllLtN (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) : BoundedFormula L2 α β n s :=
  ∀ⁿ (prenexSup false (k + 1) (∼(L2.ltFormula (&(Fin.last n)) (t.liftAt 1 n))) φ)

@[simp] theorem realize_prenexInf {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (b : Bool) (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s) :
    (prenexInf b k φ ψ).Realize M v xs V Xs ↔
      φ.Realize M v xs V Xs ∧ ψ.Realize M v xs V Xs := by
  simpa [prenexInf, opProp] using realize_prenexCombine true b k φ ψ

@[simp] theorem realize_prenexSup {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (b : Bool) (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s) :
    (prenexSup b k φ ψ).Realize M v xs V Xs ↔
      φ.Realize M v xs V Xs ∨ ψ.Realize M v xs V Xs := by
  simpa [prenexSup, opProp] using realize_prenexCombine false b k φ ψ

@[simp] theorem realize_prenexImp {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (b : Bool) (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s) :
    (prenexImp b k φ ψ).Realize M v xs V Xs ↔
      (φ.Realize M v xs V Xs → ψ.Realize M v xs V Xs) := by
  simp [prenexImp, imp_iff_not_or]

@[simp] theorem realize_prenexExLtN {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    (prenexExLtN k t φ).Realize M v xs V Xs ↔
      ∃ x : N, L2.lt x (t.realize (Sum.elim v xs)) ∧ φ.Realize M v (Fin.snoc xs x) V Xs := by
  simp [prenexExLtN]

@[simp] theorem realize_prenexAllLtN {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    (prenexAllLtN k t φ).Realize M v xs V Xs ↔
      ∀ x : N, L2.lt x (t.realize (Sum.elim v xs)) → φ.Realize M v (Fin.snoc xs x) V Xs := by
  simp [prenexAllLtN, imp_iff_not_or]

theorem IsArithLevel.prenexInf {b : Bool} {k n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsArithLevel b k) (hψ : ψ.IsArithLevel b k) :
    (prenexInf b k φ ψ).IsArithLevel b k :=
  isArithLevel_prenexCombine true b k hφ hψ

theorem IsArithLevel.prenexSup {b : Bool} {k n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsArithLevel b k) (hψ : ψ.IsArithLevel b k) :
    (prenexSup b k φ ψ).IsArithLevel b k :=
  isArithLevel_prenexCombine false b k hφ hψ

theorem IsArithLevel.prenexImp {b : Bool} {k n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsArithLevel (!b) k) (hψ : ψ.IsArithLevel b k) :
    (prenexImp b k φ ψ).IsArithLevel b k := by
  have hφ' : φ.pushNot.IsArithLevel b k := by simpa using hφ.pushNot
  exact hφ'.prenexSup hψ

theorem IsArithLevel.prenexExLtN {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsSigma0 (k + 1)) :
    (prenexExLtN k t φ).IsSigma0 (k + 1) :=
  .exN ((IsArithLevel.of_isSigma00 (isSigma00_ltFormula _ _)).prenexInf hφ)

theorem IsArithLevel.prenexAllLtN {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsPi0 (k + 1)) :
    (prenexAllLtN k t φ).IsPi0 (k + 1) :=
  .allN ((IsArithLevel.of_isSigma00 (isSigma00_ltFormula _ _).not).prenexSup hφ)

/-- Convert an arithmetical `L₂` formula to a `(k, φ')` pair with `φ'.IsSigma0 k`. -/
private def toPrenexPair : {n s : ℕ} → BoundedFormula L2 α β n s → ℕ × BoundedFormula L2 α β n s
  | _, _, φ@(.imp φ₁ φ₂) =>
    if φ.IsSigma00 then (0, φ)
    else
      let p₁ := toPrenexPair φ₁
      let p₂ := toPrenexPair φ₂
      let k := max (p₁.1 + 1) p₂.1
      (k, prenexImp true k p₁.2 p₂.2)
  | _, _, φ@(.allN φ₁) =>
    if φ.IsSigma00 then (0, φ)
    else
      let p₁ := toPrenexPair φ₁
      (p₁.1 + 2, ∀ⁿ p₁.2)
  | _, _, φ => (0, φ)

/-- The `Σ⁰`-level of `φ.toPrenex`. -/
def prenexLevel {n s : ℕ} (φ : BoundedFormula L2 α β n s) : ℕ :=
  (toPrenexPair φ).1

/-- Prenex normal form of an arithmetical `L₂`-formula, preserving `Σ⁰₀` formulas verbatim. -/
def toPrenex {n s : ℕ} (φ : BoundedFormula L2 α β n s) : BoundedFormula L2 α β n s :=
  (toPrenexPair φ).2

theorem prenexLevel_of_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.prenexLevel = 0 := by
  cases φ with
  | imp _ _ | allN _ => simp [prenexLevel, toPrenexPair, h]
  | _ => rfl

theorem toPrenex_of_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.toPrenex = φ := by
  cases φ with
  | imp _ _ | allN _ => simp [toPrenex, toPrenexPair, h]
  | _ => rfl

private theorem toPrenexPair_imp_of_not_isSigma00 {n s : ℕ} {φ₁ φ₂ : BoundedFormula L2 α β n s}
    (h : ¬ (φ₁ ⟹ φ₂).IsSigma00) :
    toPrenexPair (φ₁ ⟹ φ₂) =
      let p₁ := toPrenexPair φ₁
      let p₂ := toPrenexPair φ₂
      let k := max (p₁.1 + 1) p₂.1
      (k, prenexImp true k p₁.2 p₂.2) := by
  simp [toPrenexPair, h]

private theorem toPrenexPair_allN_of_not_isSigma00 {n s : ℕ}
    {φ₁ : BoundedFormula L2 α β (n + 1) s} (h : ¬ (∀ⁿ φ₁).IsSigma00) :
    toPrenexPair (∀ⁿ φ₁) =
      let p₁ := toPrenexPair φ₁
      (p₁.1 + 2, ∀ⁿ p₁.2) := by
  simp [toPrenexPair, h]

/-- Every arithmetical formula `φ` is sent by `toPrenex` to a `Σ⁰_{φ.prenexLevel}` formula. -/
theorem IsSetQF.isSigma0_toPrenex {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hφ : φ.IsArithmetical) : φ.toPrenex.IsSigma0 φ.prenexLevel := by
  induction hφ with
  | falsum | equal | rel | mem => simp [prenexLevel_of_isSigma00, toPrenex_of_isSigma00]
  | @imp n s φ₁ φ₂ _ _ ih₁ ih₂ =>
    by_cases hsig : (φ₁ ⟹ φ₂).IsSigma00
    · rw [prenexLevel_of_isSigma00 hsig, toPrenex_of_isSigma00 hsig]
      exact .sigma00 hsig
    · rw [toPrenex, prenexLevel] at ih₁ ih₂ ⊢
      rw [toPrenexPair_imp_of_not_isSigma00 hsig]
      dsimp only
      set k := max ((toPrenexPair φ₁).1 + 1) (toPrenexPair φ₂).1
      have h1 : (toPrenexPair φ₁).2.IsArithLevel (!true) k :=
        (IsArithLevel.lift (by simpa using ih₁)).of_le (le_max_left _ _)
      have h2 : (toPrenexPair φ₂).2.IsArithLevel true k := ih₂.of_le (le_max_right _ _)
      exact h1.prenexImp h2
  | @allN n s φ₁ _ ih₁ =>
    by_cases hsig : (∀ⁿ φ₁).IsSigma00
    · rw [prenexLevel_of_isSigma00 hsig, toPrenex_of_isSigma00 hsig]
      exact .sigma00 hsig
    · rw [toPrenex, prenexLevel] at ih₁ ⊢
      rw [toPrenexPair_allN_of_not_isSigma00 hsig]
      exact .lift (.allN (.lift (by simpa using ih₁)))

/-- `φ.toPrenex` is semantically equivalent to `φ` in every `L₂`-model when `φ` is arithmetical. -/
@[simp] theorem realize_toPrenex {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    {φ : BoundedFormula L2 α β n s} (hφ : φ.IsArithmetical) :
    φ.toPrenex.Realize M v xs V Xs ↔ φ.Realize M v xs V Xs := by
  induction hφ with
  | falsum | equal | rel | mem => simp [toPrenex_of_isSigma00]
  | @imp n s φ₁ φ₂ _ _ ih₁ ih₂ =>
    by_cases hsig : (φ₁ ⟹ φ₂).IsSigma00
    · simp [toPrenex_of_isSigma00 hsig]
    · rw [toPrenex, toPrenexPair_imp_of_not_isSigma00 hsig]
      simp [toPrenex] at ih₁ ih₂
      simp [ih₁, ih₂]
  | @allN n s φ₁ _ ih₁ =>
    by_cases hsig : (∀ⁿ φ₁).IsSigma00
    · simp [toPrenex_of_isSigma00 hsig]
    · rw [toPrenex, toPrenexPair_allN_of_not_isSigma00 hsig]
      simp [toPrenex] at ih₁
      simp [ih₁]

/-- `toPrenex` preserves `IsArithmetical`. -/
theorem IsSetQF.isSetQF_toPrenex {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hφ : φ.IsArithmetical) : φ.toPrenex.IsArithmetical :=
  hφ.isSigma0_toPrenex.isSetQF

end Prenex

section Witnesses

private example :
    (L2.allLtN (L2.numTerm 2)
      (((&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) ⊔
        (&0 =' (1 : L2.Term (Empty ⊕ Fin 1))) :
        BareFormula L2 1 0)) : Sentence L2).toPrenex =
    L2.allLtN (L2.numTerm 2)
      ((&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) ⊔
        (&0 =' (1 : L2.Term (Empty ⊕ Fin 1)))) := by
  rw [toPrenex_of_isSigma00 (by simp)]

private example :
    let φ : Sentence L2 :=
      (∃ⁿ (&0 =' (0 : L2.Term (Empty ⊕ Fin 1)))) ⟹
        (∃ⁿ (&0 =' (1 : L2.Term (Empty ⊕ Fin 1))))
    φ.toPrenex.IsSigma0 φ.prenexLevel :=
  IsSetQF.isSigma0_toPrenex (by simp)

end Witnesses

end TauCeti.SecondOrder.BoundedFormula
