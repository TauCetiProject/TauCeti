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

* `TauCeti.SecondOrder.BoundedFormula.prenexInf`, `prenexSup`, `prenexImp`, `prenexExLtN`,
  `prenexAllLtN`, `exLtNSigma0`, and `allLtNPi0`: level-preserving prenex combinators for
  conjunction, disjunction, implication, and bounded number quantifiers (inspired by
  `Mathlib.ModelTheory.Complexity`).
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
  cases isAnd <;> simp [opProp, exists_or, exists_and_left]

private theorem opProp_exists_left {γ : Type*} [Nonempty γ] (isAnd : Bool)
    (P : γ → Prop) (Q : Prop) :
    opProp isAnd (∃ x, P x) Q ↔ ∃ x, opProp isAnd (P x) Q := by
  cases isAnd <;> simp [opProp, exists_or, exists_and_right]

private theorem opProp_forall_right {γ : Type*} [Nonempty γ] (isAnd : Bool)
    (P : Prop) (Q : γ → Prop) :
    opProp isAnd P (∀ x, Q x) ↔ ∀ x, opProp isAnd P (Q x) := by
  cases isAnd <;> simp [opProp, forall_or_left, forall_and]

private theorem opProp_forall_left {γ : Type*} [Nonempty γ] (isAnd : Bool)
    (P : γ → Prop) (Q : Prop) :
    opProp isAnd (∀ x, P x) Q ↔ ∀ x, opProp isAnd (P x) Q := by
  cases isAnd <;> simp [opProp, forall_or_right, forall_and]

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

private theorem sizeOf_lt_sizeOf_wrapQ (isEx : Bool) {n s : ℕ}
    (φ : BoundedFormula L2 α β (n + 1) s) :
    sizeOf φ < sizeOf (wrapQ isEx φ) := by
  cases isEx
  · exact sizeOf_lt_sizeOf_allN φ
  · exact sizeOf_lt_sizeOf_exN φ

private theorem isArithLevel_wrapQ (isEx : Bool) (k : ℕ) {n s : ℕ}
    {φ : BoundedFormula L2 α β (n + 1) s} (h : φ.IsArithLevel isEx (k + 1)) :
    (wrapQ isEx φ).IsArithLevel isEx (k + 1) := by
  cases isEx <;> [exact .allN h; exact .exN h]

private theorem isArithLevel_of_wrapQ {b' : Bool} (isEx : Bool) {k n s : ℕ}
    {φ : BoundedFormula L2 α β (n + 1) s} (h : (wrapQ isEx φ).IsArithLevel b' k) :
    φ.IsArithLevel isEx k := by
  cases isEx <;> [exact isArithLevel_of_allN h; exact isArithLevel_of_exN h]

private theorem isArithLevel_not_of_ne_wrapQ (isEx : Bool) {k n s : ℕ}
    {φ : BoundedFormula L2 α β n s} (h : φ.IsArithLevel isEx (k + 1))
    (hne : ∀ ψ, φ ≠ wrapQ isEx ψ) : φ.IsArithLevel (!isEx) k := by
  cases isEx <;>
    [exact isArithLevel_true_of_not_allN h hne; exact isArithLevel_false_of_not_exN h hne]

private def peelMatch {β₀ : Type*} (isEx : Bool) {n s : ℕ}
    (χ : BoundedFormula L2 α β n s)
    (f : (θ : BoundedFormula L2 α β (n + 1) s) → sizeOf θ < sizeOf χ → β₀) (base : β₀) : β₀ :=
  if isEx then
    match χ with
    | .imp (.allN (.imp θ .falsum)) .falsum => f θ (by simp; omega)
    | _ => base
  else
    match χ with
    | .allN θ => f θ (by simp; omega)
    | _ => base

private def peelRight (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s) :
    ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s
  | _, φ, ψ =>
    if ψ.IsSigma00 then cont φ ψ
    else peelMatch isEx ψ (fun ψ₁ _ => wrapQ isEx (peelRight isEx cont φ.liftN ψ₁)) (cont φ ψ)
termination_by _ _ ψ => sizeOf ψ

private def peelLeft (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s) :
    ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s
  | _, φ, ψ =>
    if φ.IsSigma00 then peelRight isEx cont φ ψ
    else peelMatch isEx φ (fun φ₁ _ => wrapQ isEx (peelLeft isEx cont φ₁ ψ.liftN))
      (peelRight isEx cont φ ψ)
termination_by _ φ _ => sizeOf φ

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

private theorem peelMatch_wrapQ {β₀ : Type*} (isEx : Bool) {n s : ℕ}
    (θ : BoundedFormula L2 α β (n + 1) s)
    (f : (θ' : BoundedFormula L2 α β (n + 1) s) → sizeOf θ' < sizeOf (wrapQ isEx θ) → β₀)
    (base : β₀) :
    peelMatch isEx (wrapQ isEx θ) f base = f θ (sizeOf_lt_sizeOf_wrapQ isEx θ) := by
  cases isEx <;> simp [peelMatch, wrapQ]

private theorem peelMatch_of_ne_wrapQ {β₀ : Type*} (isEx : Bool) {n s : ℕ}
    (χ : BoundedFormula L2 α β n s)
    (f : (θ : BoundedFormula L2 α β (n + 1) s) → sizeOf θ < sizeOf χ → β₀) (base : β₀)
    (hne : ∀ θ, χ ≠ wrapQ isEx θ) :
    peelMatch isEx χ f base = base := by
  cases isEx <;> simp [peelMatch] <;> split
  · simp [wrapQ] at hne
  · rfl
  · simp [wrapQ, exN_eq_imp_allN] at hne
  · rfl

private theorem peelRight_wrapQ (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    {n : ℕ} (φ : BoundedFormula L2 α β n s) (ψ₁ : BoundedFormula L2 α β (n + 1) s)
    (h : ¬ (wrapQ isEx ψ₁).IsSigma00) :
    peelRight isEx cont φ (wrapQ isEx ψ₁) = wrapQ isEx (peelRight isEx cont φ.liftN ψ₁) := by
  rw [peelRight, ite_eq_right fun hs => absurd hs h, peelMatch_wrapQ]

private theorem peelRight_of_ne_wrapQ (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) (hne : ∀ χ, ψ ≠ wrapQ isEx χ) :
    peelRight isEx cont φ ψ = cont φ ψ := by
  by_cases hsig : ψ.IsSigma00
  · exact peelRight_of_isSigma00 isEx cont φ ψ hsig
  · rw [peelRight, ite_eq_right fun hs => absurd hs hsig, peelMatch_of_ne_wrapQ isEx ψ _ _ hne]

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
  rw [peelLeft, ite_eq_right fun hs => absurd hs h, peelMatch_wrapQ]

private theorem peelLeft_of_ne_wrapQ (isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) (hne : ∀ χ, φ ≠ wrapQ isEx χ) :
    peelLeft isEx cont φ ψ = peelRight isEx cont φ ψ := by
  by_cases hsig : φ.IsSigma00
  · exact peelLeft_of_isSigma00 isEx cont φ ψ hsig
  · rw [peelLeft, ite_eq_right fun hs => absurd hs hsig, peelMatch_of_ne_wrapQ isEx φ _ _ hne]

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

private theorem wrapQInduction (isEx : Bool) {s : ℕ}
    {P : ∀ {n : ℕ}, BoundedFormula L2 α β n s → Prop}
    (sigma00 : ∀ {n : ℕ} {φ : BoundedFormula L2 α β n s}, φ.IsSigma00 → P φ)
    (wrap : ∀ {n : ℕ} {ψ : BoundedFormula L2 α β (n + 1) s},
      ¬ (wrapQ isEx ψ).IsSigma00 → P ψ → P (wrapQ isEx ψ))
    (other : ∀ {n : ℕ} {φ : BoundedFormula L2 α β n s},
      ¬ φ.IsSigma00 → (∀ ψ, φ ≠ wrapQ isEx ψ) → P φ)
    {n : ℕ} (φ : BoundedFormula L2 α β n s) : P φ := by
  by_cases hsig : φ.IsSigma00
  · exact sigma00 hsig
  · by_cases hw : ∃ ψ, φ = wrapQ isEx ψ
    · obtain ⟨ψ, hψ⟩ := hw
      have hlt : sizeOf ψ < sizeOf φ := hψ ▸ sizeOf_lt_sizeOf_wrapQ isEx ψ
      subst hψ
      exact wrap hsig (wrapQInduction isEx sigma00 wrap other ψ)
    · push Not at hw
      exact other hsig hw
termination_by sizeOf φ

private theorem realize_peelRight {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (isAnd isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    (hcont : ∀ {n : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
      {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s),
      (cont φ ψ).Realize M v xs V Xs ↔
        opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs))
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (peelRight isEx cont φ ψ).Realize M v xs V Xs ↔
      opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs) := by
  induction ψ using wrapQInduction isEx generalizing v V Xs with
  | sigma00 hsig => rw [peelRight_of_isSigma00 isEx cont φ _ hsig, hcont]
  | wrap hsig ih =>
    have : Nonempty N := M.nonempty_carrier
    rw [peelRight_wrapQ isEx cont φ _ hsig, realize_wrapQ, realize_wrapQ]
    simp only [ih, realize_liftN, Fin.snoc_castSucc]
    exact (opProp_quant_right isAnd isEx _ _).symm
  | other _ hw => rw [peelRight_of_ne_wrapQ isEx cont φ _ hw, hcont]

private theorem realize_peelLeft {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (isAnd isEx : Bool) {s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    (hcont : ∀ {n : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
      {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s),
      (cont φ ψ).Realize M v xs V Xs ↔
        opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs))
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s) {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (peelLeft isEx cont φ ψ).Realize M v xs V Xs ↔
      opProp isAnd (φ.Realize M v xs V Xs) (ψ.Realize M v xs V Xs) := by
  induction φ using wrapQInduction isEx generalizing v V Xs with
  | sigma00 hsig =>
    rw [peelLeft_of_isSigma00 isEx cont _ ψ hsig, realize_peelRight isAnd isEx cont hcont]
  | wrap hsig ih =>
    have : Nonempty N := M.nonempty_carrier
    rw [peelLeft_wrapQ isEx cont _ ψ hsig, realize_wrapQ, realize_wrapQ]
    simp only [ih, realize_liftN, Fin.snoc_castSucc]
    exact (opProp_quant_left isAnd isEx _ _).symm
  | other _ hw =>
    rw [peelLeft_of_ne_wrapQ isEx cont _ ψ hw, realize_peelRight isAnd isEx cont hcont]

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
      (cont φ ψ).IsArithLevel (!isEx) k)
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s)
    (hφ : φ.IsArithLevel (!isEx) k) (hψ : ψ.IsArithLevel isEx (k + 1)) :
    (peelRight isEx cont φ ψ).IsArithLevel isEx (k + 1) := by
  induction ψ using wrapQInduction isEx with
  | sigma00 hsig =>
    rw [peelRight_of_isSigma00 isEx cont φ _ hsig]
    exact .lift (hcont hφ (.of_isSigma00 hsig))
  | wrap hsig ih =>
    rw [peelRight_wrapQ isEx cont φ _ hsig]
    exact isArithLevel_wrapQ isEx k (ih φ.liftN hφ.liftN (isArithLevel_of_wrapQ isEx hψ))
  | other _ hw =>
    rw [peelRight_of_ne_wrapQ isEx cont φ _ hw]
    exact .lift (hcont hφ (isArithLevel_not_of_ne_wrapQ isEx hψ hw))

private theorem isArithLevel_peelLeft (isEx : Bool) {k s : ℕ}
    (cont : ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β n s →
      BoundedFormula L2 α β n s)
    (hcont : ∀ {n : ℕ} {φ ψ : BoundedFormula L2 α β n s},
      φ.IsArithLevel (!isEx) k → ψ.IsArithLevel (!isEx) k →
      (cont φ ψ).IsArithLevel (!isEx) k)
    {n : ℕ} (φ ψ : BoundedFormula L2 α β n s)
    (hφ : φ.IsArithLevel isEx (k + 1)) (hψ : ψ.IsArithLevel isEx (k + 1)) :
    (peelLeft isEx cont φ ψ).IsArithLevel isEx (k + 1) := by
  induction φ using wrapQInduction isEx with
  | sigma00 hsig =>
    rw [peelLeft_of_isSigma00 isEx cont _ ψ hsig]
    exact isArithLevel_peelRight isEx cont hcont _ ψ (.of_isSigma00 hsig) hψ
  | wrap hsig ih =>
    rw [peelLeft_wrapQ isEx cont _ ψ hsig]
    exact isArithLevel_wrapQ isEx k (ih ψ.liftN (isArithLevel_of_wrapQ isEx hφ) hψ.liftN)
  | other _ hw =>
    rw [peelLeft_of_ne_wrapQ isEx cont _ ψ hw]
    exact isArithLevel_peelRight isEx cont hcont _ ψ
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

/-- `prenexInf b k φ ψ` is semantically equivalent to `φ ∧ ψ` in every `L₂`-model. -/
@[simp] theorem realize_prenexInf {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (b : Bool) (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s) :
    (prenexInf b k φ ψ).Realize M v xs V Xs ↔
      φ.Realize M v xs V Xs ∧ ψ.Realize M v xs V Xs := by
  simpa [prenexInf, opProp] using realize_prenexCombine true b k φ ψ

/-- `prenexSup b k φ ψ` is semantically equivalent to `φ ∨ ψ` in every `L₂`-model. -/
@[simp] theorem realize_prenexSup {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (b : Bool) (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s) :
    (prenexSup b k φ ψ).Realize M v xs V Xs ↔
      φ.Realize M v xs V Xs ∨ ψ.Realize M v xs V Xs := by
  simpa [prenexSup, opProp] using realize_prenexCombine false b k φ ψ

/-- `prenexImp b k φ ψ` is semantically equivalent to `φ → ψ` in every `L₂`-model. -/
@[simp] theorem realize_prenexImp {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (b : Bool) (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (φ ψ : BoundedFormula L2 α β n s) :
    (prenexImp b k φ ψ).Realize M v xs V Xs ↔
      (φ.Realize M v xs V Xs → ψ.Realize M v xs V Xs) := by
  simp [prenexImp, imp_iff_not_or]

/-- `prenexExLtN k t φ` is semantically equivalent to `(∃ x < t) φ` in every `L₂`-model. -/
@[simp] theorem realize_prenexExLtN {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    (prenexExLtN k t φ).Realize M v xs V Xs ↔
      ∃ x : N, L2.lt x (t.realize (Sum.elim v xs)) ∧ φ.Realize M v (Fin.snoc xs x) V Xs := by
  simp [prenexExLtN]

/-- `prenexAllLtN k t φ` is semantically equivalent to `(∀ x < t) φ` in every `L₂`-model. -/
@[simp] theorem realize_prenexAllLtN {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    (prenexAllLtN k t φ).Realize M v xs V Xs ↔
      ∀ x : N, L2.lt x (t.realize (Sum.elim v xs)) → φ.Realize M v (Fin.snoc xs x) V Xs := by
  simp [prenexAllLtN, imp_iff_not_or]

/-- `prenexInf b k` preserves membership in `IsArithLevel b k`. -/
theorem IsArithLevel.prenexInf {b : Bool} {k n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsArithLevel b k) (hψ : ψ.IsArithLevel b k) :
    (prenexInf b k φ ψ).IsArithLevel b k :=
  isArithLevel_prenexCombine true b k hφ hψ

/-- `prenexSup b k` preserves membership in `IsArithLevel b k`. -/
theorem IsArithLevel.prenexSup {b : Bool} {k n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsArithLevel b k) (hψ : ψ.IsArithLevel b k) :
    (prenexSup b k φ ψ).IsArithLevel b k :=
  isArithLevel_prenexCombine false b k hφ hψ

/-- `prenexImp b k φ ψ` lies in `IsArithLevel b k` when the antecedent `φ` has dual class
`IsArithLevel (!b) k` and the consequent `ψ` has class `IsArithLevel b k`. -/
theorem IsArithLevel.prenexImp {b : Bool} {k n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsArithLevel (!b) k) (hψ : ψ.IsArithLevel b k) :
    (prenexImp b k φ ψ).IsArithLevel b k := by
  have hφ' : φ.pushNot.IsArithLevel b k := by simpa using hφ.pushNot
  exact hφ'.prenexSup hψ

/-- `prenexExLtN k t` preserves membership in `IsSigma0 (k + 1)`. -/
theorem IsArithLevel.prenexExLtN {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsSigma0 (k + 1)) :
    (prenexExLtN k t φ).IsSigma0 (k + 1) :=
  .exN ((IsArithLevel.of_isSigma00 (isSigma00_ltFormula _ _)).prenexInf hφ)

/-- `prenexAllLtN k t` preserves membership in `IsPi0 (k + 1)`. -/
theorem IsArithLevel.prenexAllLtN {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsPi0 (k + 1)) :
    (prenexAllLtN k t φ).IsPi0 (k + 1) :=
  .allN ((IsArithLevel.of_isSigma00 (isSigma00_ltFormula _ _).not).prenexSup hφ)

/-- Level-preserving bounded universal quantifier `(∀ x < t) φ` for `Π⁰ₖ` formulas, defined
for all `k : ℕ` (including `k = 0`, where it reduces to `L2.allLtN`). -/
def allLtNPi0 : (k : ℕ) → {n s : ℕ} → L2.Term (α ⊕ Fin n) →
    BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s
  | 0, _, _, t, φ => L2.allLtN t φ
  | k + 1, _, _, t, φ => prenexAllLtN k t φ

/-- Level-preserving bounded existential quantifier `(∃ x < t) φ` for `Σ⁰ₖ` formulas, defined
for all `k : ℕ` (including `k = 0`, where it reduces to `L2.exLtN`). -/
def exLtNSigma0 : (k : ℕ) → {n s : ℕ} → L2.Term (α ⊕ Fin n) →
    BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s
  | 0, _, _, t, φ => L2.exLtN t φ
  | k + 1, _, _, t, φ => prenexExLtN k t φ

@[simp] theorem allLtNPi0_zero {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    allLtNPi0 0 t φ = L2.allLtN t φ :=
  (rfl)

@[simp] theorem allLtNPi0_succ (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    allLtNPi0 (k + 1) t φ = prenexAllLtN k t φ :=
  (rfl)

@[simp] theorem exLtNSigma0_zero {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    exLtNSigma0 0 t φ = L2.exLtN t φ :=
  (rfl)

@[simp] theorem exLtNSigma0_succ (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    exLtNSigma0 (k + 1) t φ = prenexExLtN k t φ :=
  (rfl)

/-- `allLtNPi0 k t φ` is semantically equivalent to `(∀ x < t) φ` in every `L₂`-model. -/
@[simp] theorem realize_allLtNPi0 {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    (allLtNPi0 k t φ).Realize M v xs V Xs ↔
      ∀ x : N, L2.lt x (t.realize (Sum.elim v xs)) → φ.Realize M v (Fin.snoc xs x) V Xs := by
  cases k <;> simp

/-- `exLtNSigma0 k t φ` is semantically equivalent to `(∃ x < t) φ` in every `L₂`-model. -/
@[simp] theorem realize_exLtNSigma0 {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    (exLtNSigma0 k t φ).Realize M v xs V Xs ↔
      ∃ x : N, L2.lt x (t.realize (Sum.elim v xs)) ∧ φ.Realize M v (Fin.snoc xs x) V Xs := by
  cases k <;> simp

/-- `allLtNPi0 k t` preserves membership in `IsPi0 k`. -/
theorem IsArithLevel.allLtNPi0 {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsPi0 k) :
    (allLtNPi0 k t φ).IsPi0 k := by
  cases k with
  | zero => exact .sigma00 (.allLtN t (isArithLevel_zero_iff.mp hφ))
  | succ k => exact hφ.prenexAllLtN t

/-- `exLtNSigma0 k t` preserves membership in `IsSigma0 k`. -/
theorem IsArithLevel.exLtNSigma0 {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsSigma0 k) :
    (exLtNSigma0 k t φ).IsSigma0 k := by
  cases k with
  | zero => exact .sigma00 ((isArithLevel_zero_iff.mp hφ).exLtN t)
  | succ k => exact hφ.prenexExLtN t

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

/-- A level `k` such that `φ.toPrenex.IsSigma0 k` when `φ` is arithmetical (an upper bound, not
necessarily minimal; meaningless for non-arithmetical `φ`). -/
def prenexLevel {n s : ℕ} (φ : BoundedFormula L2 α β n s) : ℕ :=
  (toPrenexPair φ).1

/-- Prenex normal form of an arithmetical `L₂`-formula, preserving `Σ⁰₀` formulas verbatim. -/
def toPrenex {n s : ℕ} (φ : BoundedFormula L2 α β n s) : BoundedFormula L2 α β n s :=
  (toPrenexPair φ).2

/-- On a `Σ⁰₀` formula, `prenexLevel` returns `0`. -/
@[simp] theorem prenexLevel_of_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsSigma00) : φ.prenexLevel = 0 := by
  cases φ with
  | imp _ _ | allN _ => simp [prenexLevel, toPrenexPair, h]
  | _ => rfl

/-- On a `Σ⁰₀` formula, `toPrenex` is the identity. -/
@[simp] theorem toPrenex_of_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.toPrenex = φ := by
  cases φ with
  | imp _ _ | allN _ => simp [toPrenex, toPrenexPair, h]
  | _ => rfl

/-- On a non-`Σ⁰₀` implication `φ₁ ⟹ φ₂`, `prenexLevel` takes
`max (φ₁.prenexLevel + 1) φ₂.prenexLevel`. -/
theorem prenexLevel_imp_of_not_isSigma00 {n s : ℕ} {φ₁ φ₂ : BoundedFormula L2 α β n s}
    (h : ¬ (φ₁ ⟹ φ₂).IsSigma00) :
    (φ₁ ⟹ φ₂).prenexLevel = max (φ₁.prenexLevel + 1) φ₂.prenexLevel := by
  simp [prenexLevel, toPrenexPair, h]

/-- On a non-`Σ⁰₀` implication `φ₁ ⟹ φ₂`, `toPrenex` combines the normalized subformulas with
`prenexImp` at level `max (φ₁.prenexLevel + 1) φ₂.prenexLevel`. -/
theorem toPrenex_imp_of_not_isSigma00 {n s : ℕ} {φ₁ φ₂ : BoundedFormula L2 α β n s}
    (h : ¬ (φ₁ ⟹ φ₂).IsSigma00) :
    (φ₁ ⟹ φ₂).toPrenex =
      prenexImp true (max (φ₁.prenexLevel + 1) φ₂.prenexLevel) φ₁.toPrenex φ₂.toPrenex := by
  simp [toPrenex, prenexLevel, toPrenexPair, h]

/-- On a non-`Σ⁰₀` universal number quantifier `∀ⁿ φ₁`, `prenexLevel` adds `2` to
`φ₁.prenexLevel`. -/
theorem prenexLevel_allN_of_not_isSigma00 {n s : ℕ} {φ₁ : BoundedFormula L2 α β (n + 1) s}
    (h : ¬ (∀ⁿ φ₁).IsSigma00) :
    (∀ⁿ φ₁).prenexLevel = φ₁.prenexLevel + 2 := by
  simp [prenexLevel, toPrenexPair, h]

/-- On a non-`Σ⁰₀` universal number quantifier `∀ⁿ φ₁`, `toPrenex` normalizes under `∀ⁿ`. -/
theorem toPrenex_allN_of_not_isSigma00 {n s : ℕ} {φ₁ : BoundedFormula L2 α β (n + 1) s}
    (h : ¬ (∀ⁿ φ₁).IsSigma00) :
    (∀ⁿ φ₁).toPrenex = ∀ⁿ φ₁.toPrenex := by
  simp [toPrenex, toPrenexPair, h]

/-- Every arithmetical formula `φ` is sent by `toPrenex` to a `Σ⁰_{φ.prenexLevel}` formula. -/
theorem IsSetQF.isSigma0_toPrenex {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hφ : φ.IsArithmetical) : φ.toPrenex.IsSigma0 φ.prenexLevel := by
  induction hφ with
  | falsum | equal | rel | mem => simp
  | @imp n s φ₁ φ₂ _ _ ih₁ ih₂ =>
    by_cases hsig : (φ₁ ⟹ φ₂).IsSigma00
    · rw [prenexLevel_of_isSigma00 hsig, toPrenex_of_isSigma00 hsig]
      exact .sigma00 hsig
    · rw [prenexLevel_imp_of_not_isSigma00 hsig, toPrenex_imp_of_not_isSigma00 hsig]
      set k := max (φ₁.prenexLevel + 1) φ₂.prenexLevel
      have h1 : φ₁.toPrenex.IsArithLevel (!true) k :=
        (IsArithLevel.lift (by simpa using ih₁)).of_le (le_max_left _ _)
      have h2 : φ₂.toPrenex.IsArithLevel true k := ih₂.of_le (le_max_right _ _)
      exact h1.prenexImp h2
  | @allN n s φ₁ _ ih₁ =>
    by_cases hsig : (∀ⁿ φ₁).IsSigma00
    · rw [prenexLevel_of_isSigma00 hsig, toPrenex_of_isSigma00 hsig]
      exact .sigma00 hsig
    · rw [prenexLevel_allN_of_not_isSigma00 hsig, toPrenex_allN_of_not_isSigma00 hsig]
      exact .lift (.allN (.lift (by simpa using ih₁)))

/-- `φ.toPrenex` is semantically equivalent to `φ` in every `L₂`-model. -/
@[simp] theorem realize_toPrenex {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : BoundedFormula L2 α β n s) :
    φ.toPrenex.Realize M v xs V Xs ↔ φ.Realize M v xs V Xs := by
  induction φ generalizing v V with
  | falsum | equal | rel | mem => simp
  | imp φ₁ φ₂ ih₁ ih₂ =>
    by_cases hsig : (φ₁ ⟹ φ₂).IsSigma00
    · simp [hsig]
    · simp [toPrenex_imp_of_not_isSigma00 hsig, ih₁, ih₂]
  | allN φ₁ ih₁ =>
    by_cases hsig : (∀ⁿ φ₁).IsSigma00
    · simp [hsig]
    · simp [toPrenex_allN_of_not_isSigma00 hsig, ih₁]
  | allS φ₁ _ => rfl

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
