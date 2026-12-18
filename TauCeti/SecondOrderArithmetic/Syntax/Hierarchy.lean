/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.L2
import Mathlib.Tactic.FinCases

/-!
# Arithmetical formula hierarchy for `L₂`

This file defines the syntactic quantifier hierarchy over `TauCeti.SecondOrder.BoundedFormula`
and negation duality for the language `L₂` of second-order arithmetic:

* `TauCeti.SecondOrder.BoundedFormula.IsSetQF`: language-polymorphic predicate for formulas
  containing no set quantifiers (allowing free and bound set variables); specialized to `L2` as
  `IsArithmetical`.
* `TauCeti.SecondOrder.BoundedFormula.IsSigma00`: bounded (`Σ⁰₀`) formulas of `L₂`, built from
  atomic formulas and `⊥` via propositional connectives and bounded number quantifiers `L2.allLtN`
  (equivalently `L2.exLtN`).
* `TauCeti.SecondOrder.BoundedFormula.IsArithLevel`, `IsSigma0`, and `IsPi0`: unified
  polarity-indexed inductive for the arithmetical hierarchy `Σ⁰ₖ` (`isSigma = true`) and `Π⁰ₖ`
  (`isSigma = false`) of alternating unbounded number-quantifier blocks over a `Σ⁰₀` matrix.
* `TauCeti.SecondOrder.BoundedFormula.pushNot`: negation-pushing syntactic duality between
  `IsSigma0 k` and `IsPi0 k` preserving `IsSigma00` and bounded quantifiers.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.3.1, II.1.2, III.1.1, III.1.3.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §5.2.1.
-/

public section

universe u v u' v' u'' v'' w

namespace TauCeti.SecondOrder.BoundedFormula

open FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

section SetQF

variable {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
  {α' : Type u''} {β' : Type v''}

/-- Second-order quantifier-free formulas over `L` (no set quantifiers; free and bound set
variables allowed). -/
inductive IsSetQF : {n s : ℕ} → BoundedFormula L α β n s → Prop
  | falsum {n s : ℕ} : IsSetQF (.falsum : BoundedFormula L α β n s)
  | equal {n s : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
      IsSetQF (.equal t₁ t₂ : BoundedFormula L α β n s)
  | rel {n s l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IsSetQF (.rel (s := s) R ts)
  | mem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) : IsSetQF (.mem t X)
  | imp {n s : ℕ} {φ ψ : BoundedFormula L α β n s} :
      IsSetQF φ → IsSetQF ψ → IsSetQF (.imp φ ψ)
  | allN {n s : ℕ} {φ : BoundedFormula L α β (n + 1) s} :
      IsSetQF φ → IsSetQF (.allN φ)

@[simp] theorem isSetQF_falsum {n s : ℕ} : (.falsum : BoundedFormula L α β n s).IsSetQF := .falsum
@[simp] theorem isSetQF_bot {n s : ℕ} : (⊥ : BoundedFormula L α β n s).IsSetQF := .falsum
@[simp] theorem isSetQF_equal {n s : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁ =' t₂ : BoundedFormula L α β n s).IsSetQF := .equal t₁ t₂
@[simp] theorem isSetQF_rel {n s l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (BoundedFormula.rel R ts : BoundedFormula L α β n s).IsSetQF := .rel R ts
@[simp] theorem isSetQF_mem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (BoundedFormula.mem t X : BoundedFormula L α β n s).IsSetQF := .mem t X
@[simp] theorem isSetQF_bdMem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    (bdMem t X : BoundedFormula L α β n s).IsSetQF := by rw [bdMem_def]; exact .mem t (.inr X)
@[simp] theorem not_isSetQF_allS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    ¬ (∀ˢ φ).IsSetQF := fun h => by cases h

@[simp] theorem isSetQF_imp_iff {n s : ℕ} {φ ψ : BoundedFormula L α β n s} :
    (φ ⟹ ψ).IsSetQF ↔ φ.IsSetQF ∧ ψ.IsSetQF :=
  ⟨fun h => by cases h with | imp h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => h₁.imp h₂⟩

@[simp] theorem isSetQF_allN_iff {n s : ℕ} {φ : BoundedFormula L α β (n + 1) s} :
    (∀ⁿ φ).IsSetQF ↔ φ.IsSetQF :=
  ⟨fun h => by cases h with | allN hφ => exact hφ, fun h => h.allN⟩

@[simp] theorem isSetQF_not_iff {n s : ℕ} {φ : BoundedFormula L α β n s} :
    (∼φ).IsSetQF ↔ φ.IsSetQF := by simp [not_def]

@[simp] theorem isSetQF_top {n s : ℕ} : (⊤ : BoundedFormula L α β n s).IsSetQF := by simp [top_def]

@[simp] theorem isSetQF_inf_iff {n s : ℕ} {φ ψ : BoundedFormula L α β n s} :
    (φ ⊓ ψ).IsSetQF ↔ φ.IsSetQF ∧ ψ.IsSetQF := by simp [inf_def]

@[simp] theorem isSetQF_sup_iff {n s : ℕ} {φ ψ : BoundedFormula L α β n s} :
    (φ ⊔ ψ).IsSetQF ↔ φ.IsSetQF ∧ ψ.IsSetQF := by simp [sup_def]

@[simp] theorem isSetQF_iff_iff {n s : ℕ} {φ ψ : BoundedFormula L α β n s} :
    (φ ⇔ ψ).IsSetQF ↔ φ.IsSetQF ∧ ψ.IsSetQF := by
  simp only [iff_def, isSetQF_inf_iff, isSetQF_imp_iff]; tauto

@[simp] theorem isSetQF_exN_iff {n s : ℕ} {φ : BoundedFormula L α β (n + 1) s} :
    (∃ⁿ φ).IsSetQF ↔ φ.IsSetQF := by simp [exN_def]

@[simp] theorem not_isSetQF_exS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    ¬ (∃ˢ φ).IsSetQF := by simp [exS_def]

theorem IsSetQF.not {n s : ℕ} {φ : BoundedFormula L α β n s} (h : φ.IsSetQF) :
    (∼φ).IsSetQF := isSetQF_not_iff.mpr h
theorem IsSetQF.inf {n s : ℕ} {φ ψ : BoundedFormula L α β n s}
    (hφ : φ.IsSetQF) (hψ : ψ.IsSetQF) : (φ ⊓ ψ).IsSetQF := isSetQF_inf_iff.mpr ⟨hφ, hψ⟩
theorem IsSetQF.sup {n s : ℕ} {φ ψ : BoundedFormula L α β n s}
    (hφ : φ.IsSetQF) (hψ : ψ.IsSetQF) : (φ ⊔ ψ).IsSetQF := isSetQF_sup_iff.mpr ⟨hφ, hψ⟩
theorem IsSetQF.iff {n s : ℕ} {φ ψ : BoundedFormula L α β n s}
    (hφ : φ.IsSetQF) (hψ : ψ.IsSetQF) : (φ ⇔ ψ).IsSetQF := isSetQF_iff_iff.mpr ⟨hφ, hψ⟩
theorem IsSetQF.exN {n s : ℕ} {φ : BoundedFormula L α β (n + 1) s}
    (h : φ.IsSetQF) : (∃ⁿ φ).IsSetQF := isSetQF_exN_iff.mpr h

/-- Universal number closure preserves `IsSetQF`. -/
theorem IsSetQF.allsN {n s : ℕ} {φ : BoundedFormula L α β n s} (h : φ.IsSetQF) :
    φ.allsN.IsSetQF := by
  induction n with
  | zero => simpa using h
  | succ _ ih => simpa using ih h.allN

/-- Existential number closure preserves `IsSetQF`. -/
theorem IsSetQF.exsN {n s : ℕ} {φ : BoundedFormula L α β n s} (h : φ.IsSetQF) :
    φ.exsN.IsSetQF := by
  induction n with
  | zero => simpa using h
  | succ _ ih => simpa using ih h.exN

/-- Free-variable relabelling preserves `IsSetQF`. -/
theorem IsSetQF.relabel {n s : ℕ} {φ : BoundedFormula L α β n s} (h : φ.IsSetQF)
    (f : α → α') (g : β → β') : (φ.relabel f g).IsSetQF := by
  induction h <;> simp [*]

/-- Free number-variable substitution preserves `IsSetQF`. -/
theorem IsSetQF.subst {n s : ℕ} {φ : BoundedFormula L α β n s} (h : φ.IsSetQF)
    (σ : α → L.Term α') : (φ.subst σ).IsSetQF := by
  induction h <;> simp [*]

/-- Simultaneous bound number-variable substitution preserves `IsSetQF`. -/
theorem IsSetQF.substBoundN {m n s : ℕ} {φ : BoundedFormula L α β m s} (h : φ.IsSetQF)
    (σ : Fin m → L.Term (α ⊕ Fin n)) : (φ.substBoundN σ).IsSetQF := by
  induction h generalizing n <;> simp [*]

/-- Substituting a term for `Fin.last n` preserves `IsSetQF`. -/
theorem IsSetQF.substLast {n s : ℕ} {φ : BoundedFormula L α β (n + 1) s} (h : φ.IsSetQF)
    (t : L.Term (α ⊕ Fin n)) : (φ.substLast t).IsSetQF := by
  rw [substLast_def]; exact h.substBoundN _

/-- Substituting a shifted term for `Fin.last n` preserves `IsSetQF`. -/
theorem IsSetQF.substLastShift {n s : ℕ} {φ : BoundedFormula L α β (n + 1) s} (h : φ.IsSetQF)
    (t : L.Term (α ⊕ Fin (n + 1))) : (φ.substLastShift t).IsSetQF := by
  rw [substLastShift_def]; exact h.substBoundN _

/-- Weakening bound number variables preserves `IsSetQF`. -/
theorem IsSetQF.liftN {n s : ℕ} {φ : BoundedFormula L α β n s} (h : φ.IsSetQF) :
    φ.liftN.IsSetQF := by
  rw [liftN_def]; exact h.substBoundN _

/-- Bound set-variable renaming preserves `IsSetQF`. -/
theorem IsSetQF.renameS {n s s' : ℕ} {φ : BoundedFormula L α β n s} (h : φ.IsSetQF)
    (τ : Fin s → Fin s') : (φ.renameS τ).IsSetQF := by
  induction h generalizing s' with | mem t X => cases X <;> simp | _ => simp [*]

/-- Weakening bound set variables preserves `IsSetQF`. -/
theorem IsSetQF.liftS {n s : ℕ} {φ : BoundedFormula L α β n s} (h : φ.IsSetQF) :
    φ.liftS.IsSetQF := by
  rw [liftS_def]; exact h.renameS Fin.castSucc

/-- Decidability of `IsSetQF`. -/
instance decidableIsSetQF :
    {n s : ℕ} → (φ : BoundedFormula L α β n s) → Decidable φ.IsSetQF
  | _, _, .falsum => isTrue .falsum
  | _, _, .equal _ _ => isTrue (.equal _ _)
  | _, _, .rel R ts => isTrue (.rel R ts)
  | _, _, .mem _ _ => isTrue (.mem _ _)
  | _, _, .imp φ ψ =>
    @decidable_of_iff' (φ ⟹ ψ).IsSetQF (φ.IsSetQF ∧ ψ.IsSetQF) isSetQF_imp_iff
      (@instDecidableAnd _ _ (decidableIsSetQF φ) (decidableIsSetQF ψ))
  | _, _, .allN φ =>
    @decidable_of_iff' (∀ⁿ φ).IsSetQF φ.IsSetQF isSetQF_allN_iff (decidableIsSetQF φ)
  | _, _, .allS _ => isFalse (not_isSetQF_allS _)

end SetQF

section ArithmeticalAndSigma00

open TauCeti.SecondOrderArithmetic

variable {α : Type u'} {β : Type v'} {α' : Type u''} {β' : Type v''}

/-- Arithmetical formulas of `L₂` (no set quantifiers; free and bound set variables allowed). -/
abbrev IsArithmetical {n s : ℕ} (φ : BoundedFormula L2 α β n s) : Prop :=
  φ.IsSetQF

@[simp] theorem isSetQF_ltFormula {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (L2.ltFormula t₁ t₂ : BoundedFormula L2 α β n s).IsSetQF := by
  rw [L2.ltFormula_def]
  exact .rel L2.ltRel ![t₁, t₂]

@[simp] theorem isSetQF_leFormula {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (L2.leFormula t₁ t₂ : BoundedFormula L2 α β n s).IsSetQF := by
  simp [L2.leFormula_def]

@[simp] theorem isSetQF_allLtN_iff {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} :
    (L2.allLtN t φ).IsSetQF ↔ φ.IsSetQF := by
  simp [L2.allLtN_def]

@[simp] theorem isSetQF_exLtN_iff {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} :
    (L2.exLtN t φ).IsSetQF ↔ φ.IsSetQF := by
  simp [L2.exLtN_def]

/-- Bounded (`Σ⁰₀`) formulas of `L₂`, built from atomic formulas and `⊥` via propositional
connectives and bounded number quantifiers `L2.allLtN`. -/
inductive IsSigma00 : {n s : ℕ} → BoundedFormula L2 α β n s → Prop
  | falsum {n s : ℕ} : IsSigma00 (.falsum : BoundedFormula L2 α β n s)
  | equal {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
      IsSigma00 (.equal t₁ t₂ : BoundedFormula L2 α β n s)
  | rel {n s l : ℕ} (R : L2.Relations l) (ts : Fin l → L2.Term (α ⊕ Fin n)) :
      IsSigma00 (.rel (s := s) R ts)
  | mem {n s : ℕ} (t : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) : IsSigma00 (.mem t X)
  | imp {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s} :
      IsSigma00 φ → IsSigma00 ψ → IsSigma00 (.imp φ ψ)
  | allLtN {n s : ℕ} (t : L2.Term (α ⊕ Fin n)) {φ : BoundedFormula L2 α β (n + 1) s} :
      IsSigma00 φ → IsSigma00 (L2.allLtN t φ)

@[simp] theorem isSigma00_falsum {n s : ℕ} :
    (.falsum : BoundedFormula L2 α β n s).IsSigma00 := .falsum
@[simp] theorem isSigma00_bot {n s : ℕ} : (⊥ : BoundedFormula L2 α β n s).IsSigma00 := .falsum
@[simp] theorem isSigma00_equal {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (t₁ =' t₂ : BoundedFormula L2 α β n s).IsSigma00 := .equal t₁ t₂
@[simp] theorem isSigma00_rel {n s l : ℕ} (R : L2.Relations l)
    (ts : Fin l → L2.Term (α ⊕ Fin n)) :
    (BoundedFormula.rel R ts : BoundedFormula L2 α β n s).IsSigma00 := .rel R ts
@[simp] theorem isSigma00_mem {n s : ℕ} (t : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (BoundedFormula.mem t X : BoundedFormula L2 α β n s).IsSigma00 := .mem t X
@[simp] theorem isSigma00_bdMem {n s : ℕ} (t : L2.Term (α ⊕ Fin n)) (X : Fin s) :
    (bdMem t X : BoundedFormula L2 α β n s).IsSigma00 := by rw [bdMem_def]; exact .mem t (.inr X)
@[simp] theorem isSigma00_ltFormula {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (L2.ltFormula t₁ t₂ : BoundedFormula L2 α β n s).IsSigma00 := by
  rw [L2.ltFormula_def]; exact .rel L2.ltRel ![t₁, t₂]

@[simp] theorem not_isSigma00_allS {n s : ℕ} (φ : BoundedFormula L2 α β n (s + 1)) :
    ¬ (∀ˢ φ).IsSigma00 := by
  intro h; generalize hχ : (∀ˢ φ) = χ at h
  induction h with
  | allLtN t _ => rw [L2.allLtN_def] at hχ; cases hχ
  | _ => cases hχ

@[simp] theorem isSigma00_imp_iff {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s} :
    (φ ⟹ ψ).IsSigma00 ↔ φ.IsSigma00 ∧ ψ.IsSigma00 := by
  constructor
  · intro h; generalize hχ : (φ ⟹ ψ) = χ at h
    induction h with
    | imp h₁ h₂ => cases hχ; exact ⟨h₁, h₂⟩
    | allLtN t _ => rw [L2.allLtN_def] at hχ; cases hχ
    | _ => cases hχ
  · exact fun ⟨h₁, h₂⟩ => h₁.imp h₂

@[simp] theorem isSigma00_not_iff {n s : ℕ} {φ : BoundedFormula L2 α β n s} :
    (∼φ).IsSigma00 ↔ φ.IsSigma00 := by simp [not_def]

@[simp] theorem isSigma00_top {n s : ℕ} :
    (⊤ : BoundedFormula L2 α β n s).IsSigma00 := by simp [top_def]

@[simp] theorem isSigma00_inf_iff {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s} :
    (φ ⊓ ψ).IsSigma00 ↔ φ.IsSigma00 ∧ ψ.IsSigma00 := by simp [inf_def]

@[simp] theorem isSigma00_sup_iff {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s} :
    (φ ⊔ ψ).IsSigma00 ↔ φ.IsSigma00 ∧ ψ.IsSigma00 := by simp [sup_def]

@[simp] theorem isSigma00_iff_iff {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s} :
    (φ ⇔ ψ).IsSigma00 ↔ φ.IsSigma00 ∧ ψ.IsSigma00 := by
  simp only [iff_def, isSigma00_inf_iff, isSigma00_imp_iff]; tauto

@[simp] theorem isSigma00_leFormula {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (L2.leFormula t₁ t₂ : BoundedFormula L2 α β n s).IsSigma00 := by simp [L2.leFormula_def]

@[simp] theorem isSigma00_allLtN_iff {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} :
    (L2.allLtN t φ).IsSigma00 ↔ φ.IsSigma00 := by
  constructor
  · intro h; generalize hχ : L2.allLtN t φ = χ at h
    induction h with
    | allLtN t' h' =>
      rw [L2.allLtN_def, L2.allLtN_def, allN.injEq, imp.injEq] at hχ
      obtain ⟨_, rfl⟩ := hχ; exact h'
    | _ => rw [L2.allLtN_def] at hχ; cases hχ
  · exact IsSigma00.allLtN t

@[simp] theorem isSigma00_exLtN_iff {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} :
    (L2.exLtN t φ).IsSigma00 ↔ φ.IsSigma00 := by simp [L2.exLtN_def]

@[simp] theorem not_isSigma00_exS {n s : ℕ} (φ : BoundedFormula L2 α β n (s + 1)) :
    ¬ (∃ˢ φ).IsSigma00 := by simp [exS_def]

/-- Characterization of `IsSigma00` on a universal number quantifier `∀ⁿ ψ`: `ψ` must be a
bounded implication `&(Fin.last n) < t.liftAt 1 n ⟹ χ` with `χ.IsSigma00`. -/
theorem isSigma00_allN_iff {n s : ℕ} {ψ : BoundedFormula L2 α β (n + 1) s} :
    (∀ⁿ ψ).IsSigma00 ↔
      ∃ (t : L2.Term (α ⊕ Fin n)) (χ : BoundedFormula L2 α β (n + 1) s),
        ψ = (L2.ltFormula (&(Fin.last n)) (t.liftAt 1 n) ⟹ χ) ∧ χ.IsSigma00 := by
  constructor
  · intro h; generalize hχ : (∀ⁿ ψ) = χ at h
    induction h with
    | allLtN t hφ => rw [L2.allLtN_def, allN.injEq] at hχ; exact ⟨t, _, hχ, hφ⟩
    | _ => cases hχ
  · rintro ⟨t, χ, rfl, hχ⟩; rw [← L2.allLtN_def]; exact .allLtN t hχ

theorem IsSigma00.not {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    (∼φ).IsSigma00 := isSigma00_not_iff.mpr h
theorem IsSigma00.inf {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsSigma00) (hψ : ψ.IsSigma00) : (φ ⊓ ψ).IsSigma00 := isSigma00_inf_iff.mpr ⟨hφ, hψ⟩
theorem IsSigma00.sup {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsSigma00) (hψ : ψ.IsSigma00) : (φ ⊔ ψ).IsSigma00 := isSigma00_sup_iff.mpr ⟨hφ, hψ⟩
theorem IsSigma00.iff {n s : ℕ} {φ ψ : BoundedFormula L2 α β n s}
    (hφ : φ.IsSigma00) (hψ : ψ.IsSigma00) : (φ ⇔ ψ).IsSigma00 := isSigma00_iff_iff.mpr ⟨hφ, hψ⟩
theorem IsSigma00.exLtN {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (h : φ.IsSigma00) :
    (L2.exLtN t φ).IsSigma00 := (isSigma00_exLtN_iff t).mpr h

/-- Every `Σ⁰₀` formula is arithmetical (`IsSetQF`). -/
theorem IsSigma00.isSetQF {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.IsSetQF := by
  induction h <;> simp [*]

/-- Free-variable relabelling preserves `IsSigma00`. -/
theorem IsSigma00.relabel {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00)
    (f : α → α') (g : β → β') : (φ.relabel f g).IsSigma00 := by
  induction h <;> simp [*]

/-- Free number-variable substitution preserves `IsSigma00`. -/
theorem IsSigma00.subst {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00)
    (σ : α → L2.Term α') : (φ.subst σ).IsSigma00 := by
  induction h <;> simp [*]

/-- Simultaneous bound number-variable substitution preserves `IsSigma00`. -/
theorem IsSigma00.substBoundN {m n s : ℕ} {φ : BoundedFormula L2 α β m s} (h : φ.IsSigma00)
    (σ : Fin m → L2.Term (α ⊕ Fin n)) : (φ.substBoundN σ).IsSigma00 := by
  induction h generalizing n <;> simp [*]

/-- Substituting a term for `Fin.last n` preserves `IsSigma00`. -/
theorem IsSigma00.substLast {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s} (h : φ.IsSigma00)
    (t : L2.Term (α ⊕ Fin n)) : (φ.substLast t).IsSigma00 := by
  rw [substLast_def]; exact h.substBoundN _

/-- Substituting a shifted term for `Fin.last n` preserves `IsSigma00`. -/
theorem IsSigma00.substLastShift {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : φ.IsSigma00) (t : L2.Term (α ⊕ Fin (n + 1))) : (φ.substLastShift t).IsSigma00 := by
  rw [substLastShift_def]; exact h.substBoundN _

/-- Weakening bound number variables preserves `IsSigma00`. -/
theorem IsSigma00.liftN {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.liftN.IsSigma00 := by
  rw [liftN_def]; exact h.substBoundN _

/-- Bound set-variable renaming preserves `IsSigma00`. -/
theorem IsSigma00.renameS {n s s' : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00)
    (τ : Fin s → Fin s') : (φ.renameS τ).IsSigma00 := by
  induction h generalizing s' with | mem t X => cases X <;> simp | _ => simp [*]

/-- Weakening bound set variables preserves `IsSigma00`. -/
theorem IsSigma00.liftS {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.liftS.IsSigma00 := by
  rw [liftS_def]; exact h.renameS Fin.castSucc

private def decBinNoLast {n : ℕ} (f : L2Func 2) (ts : Fin 2 → L2.Term (α ⊕ Fin (n + 1)))
    (d0 : Decidable (∃ t : L2.Term (α ⊕ Fin n), t.liftAt 1 n = ts 0))
    (d1 : Decidable (∃ t : L2.Term (α ⊕ Fin n), t.liftAt 1 n = ts 1)) :
    Decidable (∃ t : L2.Term (α ⊕ Fin n), t.liftAt 1 n = .func f ts) :=
  match d0, d1 with
  | isTrue h0, isTrue h1 =>
    isTrue (by
      obtain ⟨t₀, ht₀⟩ := h0
      obtain ⟨t₁, ht₁⟩ := h1
      refine ⟨.func f ![t₀, t₁], ?_⟩
      simp only [Term.liftAt_one_self, Term.relabel]
      congr 1
      funext i; fin_cases i <;> simp [← Term.liftAt_one_self, ht₀, ht₁])
  | isFalse h0, _ => isFalse fun ⟨t, ht⟩ => by
    cases t with
    | var _ => simp [Term.liftAt_one_self] at ht
    | func f' fs =>
      simp only [Term.liftAt_one_self, Term.relabel] at ht
      cases ht
      exact h0 ⟨fs 0, by simp [Term.liftAt_one_self]⟩
  | _, isFalse h1 => isFalse fun ⟨t, ht⟩ => by
    cases t with
    | var _ => simp [Term.liftAt_one_self] at ht
    | func f' fs =>
      simp only [Term.liftAt_one_self, Term.relabel] at ht
      cases ht
      exact h1 ⟨fs 1, by simp [Term.liftAt_one_self]⟩

private def decTermNoLast {n : ℕ} : (u : L2.Term (α ⊕ Fin (n + 1))) →
    Decidable (∃ t : L2.Term (α ⊕ Fin n), t.liftAt 1 n = u)
  | .var (.inl a) => isTrue ⟨.var (.inl a), by simp [Term.liftAt_one_self]⟩
  | .var (.inr i) =>
    if hlt : i.val < n then
      isTrue ⟨&⟨i.val, hlt⟩, by simp [Term.liftAt_one_self]⟩
    else
      isFalse fun ⟨t, ht⟩ => by
        cases t with
        | var x =>
          rcases x with a | j
          · simp [Term.liftAt_one_self] at ht
          · have := j.isLt
            simp only [Term.liftAt_one_self, Term.relabel, Sum.map_inr,
              Term.var.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_castSucc] at ht
            omega
        | func _ _ => simp [Term.liftAt_one_self] at ht
  | .func .zero _ =>
    isTrue ⟨.func .zero Fin.elim0, by
      simp only [Term.liftAt_one_self, Term.relabel]
      congr 1; funext i; exact i.elim0⟩
  | .func .one _ =>
    isTrue ⟨.func .one Fin.elim0, by
      simp only [Term.liftAt_one_self, Term.relabel]
      congr 1; funext i; exact i.elim0⟩
  | .func .add ts => decBinNoLast .add ts (decTermNoLast (ts 0)) (decTermNoLast (ts 1))
  | .func .mul ts => decBinNoLast .mul ts (decTermNoLast (ts 0)) (decTermNoLast (ts 1))

private theorem isSigma00_allN_imp_lt_iff {n s : ℕ}
    (ts : Fin 2 → L2.Term (α ⊕ Fin (n + 1))) (χ : BoundedFormula L2 α β (n + 1) s) :
    (∀ⁿ (BoundedFormula.rel L2Rel.lt ts ⟹ χ)).IsSigma00 ↔
      ts 0 = &(Fin.last n) ∧
        (∃ t : L2.Term (α ⊕ Fin n), t.liftAt 1 n = ts 1) ∧ χ.IsSigma00 := by
  rw [isSigma00_allN_iff]
  constructor
  · rintro ⟨t, χ', heq, hχ'⟩
    rw [imp.injEq, L2.ltFormula_def, L2.ltRel] at heq
    obtain ⟨hrel, rfl⟩ := heq
    cases hrel
    exact ⟨rfl, ⟨t, rfl⟩, hχ'⟩
  · rintro ⟨h0, ⟨t, ht⟩, hχ⟩
    have hts : ts = ![&(Fin.last n), t.liftAt 1 n] := funext fun j => by
      fin_cases j <;> simp [h0, ht]
    exact ⟨t, χ, by rw [hts, L2.ltFormula_def, L2.ltRel], hχ⟩

/-- Auxiliary decision procedure for `IsSigma00`. -/
def decideIsSigma00 : {n s : ℕ} → (φ : BoundedFormula L2 α β n s) → Decidable φ.IsSigma00
  | _, _, .falsum => isTrue .falsum
  | _, _, .equal _ _ => isTrue (.equal _ _)
  | _, _, .rel R ts => isTrue (.rel R ts)
  | _, _, .mem _ _ => isTrue (.mem _ _)
  | _, _, .imp φ ψ =>
    @decidable_of_iff' (φ ⟹ ψ).IsSigma00 (φ.IsSigma00 ∧ ψ.IsSigma00) isSigma00_imp_iff
      (@instDecidableAnd _ _ (decideIsSigma00 φ) (decideIsSigma00 ψ))
  | _, _, .allS _ => isFalse (not_isSigma00_allS _)
  | n, _, .allN ψ =>
    match ψ with
    | .imp (.rel L2Rel.lt ts) χ =>
      let d0 : Decidable (ts 0 = &(Fin.last n)) :=
        match ts 0 with
        | .var (.inr i) => decidable_of_iff (i = Fin.last n) (by simp)
        | .var (.inl _) | .func _ _ => isFalse (by simp)
      @decidable_of_iff' _ _ (isSigma00_allN_imp_lt_iff ts χ)
        (@instDecidableAnd _ _ d0
          (@instDecidableAnd _ _ (decTermNoLast (ts 1)) (decideIsSigma00 χ)))
    | .falsum | .equal _ _ | .mem _ _ | .rel _ _ | .allN _ | .allS _ =>
      isFalse fun h => by rw [isSigma00_allN_iff] at h; rcases h with ⟨_, _, h, _⟩; cases h
    | .imp .falsum _ | .imp (.equal _ _) _ | .imp (.mem _ _) _ | .imp (.imp _ _) _
    | .imp (.allN _) _ | .imp (.allS _) _ =>
      isFalse fun h => by
        rw [isSigma00_allN_iff] at h; rcases h with ⟨_, _, h, _⟩; simp [L2.ltFormula_def] at h

/-- Decidability of `IsSigma00` (requiring no `DecidableEq` instances). -/
instance decidableIsSigma00 {n s : ℕ} (φ : BoundedFormula L2 α β n s) : Decidable φ.IsSigma00 :=
  decideIsSigma00 φ

end ArithmeticalAndSigma00

section ArithLevel

open TauCeti.SecondOrderArithmetic

variable {α : Type u'} {β : Type v'} {α' : Type u''} {β' : Type v''}

/-- Alternating quantifier levels `Σ⁰ₖ` (`isSigma = true`) and `Π⁰ₖ` (`isSigma = false`) over a
`Σ⁰₀` matrix, closed under weakening from `k` to `k + 1` and matching quantifier blocks. -/
inductive IsArithLevel :
    Bool → ℕ → {n s : ℕ} → BoundedFormula L2 α β n s → Prop
  | sigma00 {b : Bool} {n s : ℕ} {φ : BoundedFormula L2 α β n s} :
      φ.IsSigma00 → IsArithLevel b 0 φ
  | lift {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s} :
      IsArithLevel (!b) k φ → IsArithLevel b (k + 1) φ
  | exN {k n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s} :
      IsArithLevel true (k + 1) φ → IsArithLevel true (k + 1) φ.exN
  | allN {k n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s} :
      IsArithLevel false (k + 1) φ → IsArithLevel false (k + 1) φ.allN

/-- `Σ⁰ₖ` formulas of `L₂`. -/
abbrev IsSigma0 (k : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s) : Prop :=
  φ.IsArithLevel true k

/-- `Π⁰ₖ` formulas of `L₂`. -/
abbrev IsPi0 (k : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s) : Prop :=
  φ.IsArithLevel false k

@[simp] theorem isArithLevel_zero_iff {b : Bool} {n s : ℕ}
    {φ : BoundedFormula L2 α β n s} :
    φ.IsArithLevel b 0 ↔ φ.IsSigma00 :=
  ⟨fun h => by cases h with | sigma00 h => exact h, IsArithLevel.sigma00⟩

theorem IsArithLevel.lift_same {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) : φ.IsArithLevel b (k + 1) := by
  induction h with
  | sigma00 h => exact .lift (.sigma00 h)
  | lift _ ih => exact .lift ih
  | exN _ ih => exact .exN ih
  | allN _ ih => exact .allN ih

/-- A `Σ⁰₀` formula belongs to every level `IsArithLevel b k`. -/
theorem IsArithLevel.of_isSigma00 {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsSigma00) : φ.IsArithLevel b k := by
  induction k with
  | zero => exact .sigma00 h
  | succ _ ih => exact ih.lift_same

/-- Monotonicity of `IsArithLevel` in the quantifier level `k` (preserving polarity). -/
theorem IsArithLevel.of_le {b : Bool} {k k' n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) (hk : k ≤ k') : φ.IsArithLevel b k' := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.lift_same

/-- Strict level increase allows switching polarity arbitrarily. -/
theorem IsArithLevel.of_lt {b b' : Bool} {k k' n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) (hk : k < k') : φ.IsArithLevel b' k' := by
  cases b <;> cases b'
  · exact h.of_le hk.le
  · exact (IsArithLevel.lift (by simpa using h)).of_le hk
  · exact (IsArithLevel.lift (by simpa using h)).of_le hk
  · exact h.of_le hk.le

/-- Every formula in `IsArithLevel b k` is arithmetical (`IsSetQF`). -/
theorem IsArithLevel.isSetQF {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) : φ.IsArithmetical := by
  induction h with
  | sigma00 h => exact h.isSetQF
  | lift _ ih => exact ih
  | exN _ ih => exact ih.exN
  | allN _ ih => exact ih.allN

@[simp] theorem not_isArithLevel_allS {b : Bool} {k n s : ℕ}
    (φ : BoundedFormula L2 α β n (s + 1)) : ¬ (∀ˢ φ).IsArithLevel b k :=
  fun h => not_isSetQF_allS φ h.isSetQF

@[simp] theorem not_isArithLevel_exS {b : Bool} {k n s : ℕ}
    (φ : BoundedFormula L2 α β n (s + 1)) : ¬ (∃ˢ φ).IsArithLevel b k :=
  fun h => not_isSetQF_exS φ h.isSetQF

/-- Free-variable relabelling preserves `IsArithLevel`. -/
theorem IsArithLevel.relabel {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) (f : α → α') (g : β → β') :
    (φ.relabel f g).IsArithLevel b k := by
  induction h with
  | sigma00 h => exact .sigma00 (h.relabel f g)
  | lift _ ih => exact .lift ih
  | exN _ ih => simpa using .exN ih
  | allN _ ih => simpa using .allN ih

/-- Free number-variable substitution preserves `IsArithLevel`. -/
theorem IsArithLevel.subst {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) (σ : α → L2.Term α') : (φ.subst σ).IsArithLevel b k := by
  induction h with
  | sigma00 h => exact .sigma00 (h.subst σ)
  | lift _ ih => exact .lift ih
  | exN _ ih => simpa using .exN ih
  | allN _ ih => simpa using .allN ih

/-- Simultaneous bound number-variable substitution preserves `IsArithLevel`. -/
theorem IsArithLevel.substBoundN {b : Bool} {k m n s : ℕ} {φ : BoundedFormula L2 α β m s}
    (h : φ.IsArithLevel b k) (σ : Fin m → L2.Term (α ⊕ Fin n)) :
    (φ.substBoundN σ).IsArithLevel b k := by
  induction h generalizing n with
  | sigma00 h => exact .sigma00 (h.substBoundN σ)
  | lift _ ih => exact .lift (ih σ)
  | exN _ ih => simpa using .exN (ih (Term.liftSubst σ))
  | allN _ ih => simpa using .allN (ih (Term.liftSubst σ))

/-- Substituting a term for `Fin.last n` preserves `IsArithLevel`. -/
theorem IsArithLevel.substLast {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : φ.IsArithLevel b k) (t : L2.Term (α ⊕ Fin n)) :
    (φ.substLast t).IsArithLevel b k := by
  rw [substLast_def]; exact h.substBoundN _

/-- Substituting a shifted term for `Fin.last n` preserves `IsArithLevel`. -/
theorem IsArithLevel.substLastShift {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : φ.IsArithLevel b k) (t : L2.Term (α ⊕ Fin (n + 1))) :
    (φ.substLastShift t).IsArithLevel b k := by
  rw [substLastShift_def]; exact h.substBoundN _

/-- Weakening bound number variables preserves `IsArithLevel`. -/
theorem IsArithLevel.liftN {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) : φ.liftN.IsArithLevel b k := by
  rw [liftN_def]; exact h.substBoundN _

/-- Bound set-variable renaming preserves `IsArithLevel`. -/
theorem IsArithLevel.renameS {b : Bool} {k n s s' : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) (τ : Fin s → Fin s') : (φ.renameS τ).IsArithLevel b k := by
  induction h generalizing s' with
  | sigma00 h => exact .sigma00 (h.renameS τ)
  | lift _ ih => exact .lift (ih τ)
  | exN _ ih => simpa using .exN (ih τ)
  | allN _ ih => simpa using .allN (ih τ)

/-- Weakening bound set variables preserves `IsArithLevel`. -/
theorem IsArithLevel.liftS {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) : φ.liftS.IsArithLevel b k := by
  rw [liftS_def]; exact h.renameS Fin.castSucc

/-- Existential number closure preserves `IsSigma0 (k + 1)`. -/
theorem IsArithLevel.exsN {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsSigma0 (k + 1)) : φ.exsN.IsSigma0 (k + 1) := by
  induction n with
  | zero => simpa using h
  | succ _ ih => simpa using ih (.exN h)

/-- Universal number closure preserves `IsPi0 (k + 1)`. -/
theorem IsArithLevel.allsN {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsPi0 (k + 1)) : φ.allsN.IsPi0 (k + 1) := by
  induction n with
  | zero => simpa using h
  | succ _ ih => simpa using ih (.allN h)

private theorem exN_injective {n s : ℕ} :
    Function.Injective (BoundedFormula.exN :
      BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s) := by
  intro φ ψ h
  simp only [exN_def, not_def, imp.injEq, allN.injEq, and_true] at h
  exact h

private theorem isArithLevel_of_exN_aux {b : Bool} {k n s : ℕ}
    {χ : BoundedFormula L2 α β n s} (h : χ.IsArithLevel b k) :
    ∀ {φ : BoundedFormula L2 α β (n + 1) s}, χ = ∃ⁿ φ → ¬ χ.IsSigma00 → φ.IsArithLevel true k := by
  induction h with
  | sigma00 h => intro φ _ hnot; exact absurd h hnot
  | lift _ ih => intro φ hχ hnot; exact (ih hχ hnot).lift_same
  | exN h' _ => intro φ hχ _; rw [exN_injective hχ] at h'; exact h'
  | allN _ _ => intro φ hχ _; rw [exN_def, not_def] at hχ; cases hχ

/-- If `∃ⁿ φ` is in `IsArithLevel b k` and is not `Σ⁰₀`, then `φ` is in `Σ⁰ₖ`. -/
theorem isArithLevel_of_exN {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : (∃ⁿ φ).IsArithLevel b k) (hnot : ¬ (∃ⁿ φ).IsSigma00) : φ.IsArithLevel true k :=
  isArithLevel_of_exN_aux h rfl hnot

private theorem isArithLevel_of_allN_aux {b : Bool} {k n s : ℕ}
    {χ : BoundedFormula L2 α β n s} (h : χ.IsArithLevel b k) :
    ∀ {φ : BoundedFormula L2 α β (n + 1) s}, χ = ∀ⁿ φ → ¬ χ.IsSigma00 → φ.IsArithLevel false k := by
  induction h with
  | sigma00 h => intro φ _ hnot; exact absurd h hnot
  | lift _ ih => intro φ hχ hnot; exact (ih hχ hnot).lift_same
  | exN _ _ => intro φ hχ _; rw [exN_def, not_def] at hχ; cases hχ
  | allN h' _ => intro φ hχ _; rw [allN.injEq] at hχ; rw [hχ] at h'; exact h'

/-- If `∀ⁿ φ` is in `IsArithLevel b k` and is not `Σ⁰₀`, then `φ` is in `Π⁰ₖ`. -/
theorem isArithLevel_of_allN {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : (∀ⁿ φ).IsArithLevel b k) (hnot : ¬ (∀ⁿ φ).IsSigma00) : φ.IsArithLevel false k :=
  isArithLevel_of_allN_aux h rfl hnot

/-- A `Σ⁰_{k+1}` formula that is not of the form `∃ⁿ ψ` is already `Π⁰ₖ`. -/
theorem isArithLevel_false_of_not_exN {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel true (k + 1)) (hne : ∀ ψ, φ ≠ ∃ⁿ ψ) :
    φ.IsArithLevel false k := by
  cases h with
  | lift h' => exact h'
  | exN _ => exact absurd rfl (hne _)

/-- A `Π⁰_{k+1}` formula that is not of the form `∀ⁿ ψ` is already `Σ⁰ₖ`. -/
theorem isArithLevel_true_of_not_allN {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel false (k + 1)) (hne : ∀ ψ, φ ≠ ∀ⁿ ψ) :
    φ.IsArithLevel true k := by
  cases h with
  | lift h' => exact h'
  | allN _ => exact absurd rfl (hne _)

end ArithLevel

section Duality

open TauCeti.SecondOrderArithmetic

variable {α : Type u'} {β : Type v'}

private theorem sizeOf_exN {n s : ℕ} (ψ : BoundedFormula L2 α β (n + 1) s) :
    sizeOf ψ < sizeOf (∃ⁿ ψ) := by
  simp [exN_def, not_def, bot_def]; omega

private theorem sizeOf_allN {n s : ℕ} (ψ : BoundedFormula L2 α β (n + 1) s) :
    sizeOf ψ < sizeOf (∀ⁿ ψ) := by
  simp; omega

/-- Push a single outer negation past unbounded `∃ⁿ` and `∀ⁿ` quantifiers while preserving `Σ⁰₀`
subformulas (including bounded quantifiers `L2.allLtN` and `L2.exLtN`). -/
def pushNot {n s : ℕ} : BoundedFormula L2 α β n s → BoundedFormula L2 α β n s
  | φ@(.imp (.allN (.imp ψ .falsum)) .falsum) =>
    if φ.IsSigma00 then ∼φ else ∀ⁿ (pushNot ψ)
  | φ@(.allN ψ) =>
    if φ.IsSigma00 then ∼φ else ∃ⁿ (pushNot ψ)
  | φ => ∼φ

theorem pushNot_of_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.pushNot = ∼φ := by
  unfold pushNot
  split <;> simp [h]

theorem pushNot_allLtN {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (h : φ.IsSigma00) :
    (L2.allLtN t φ).pushNot = ∼(L2.allLtN t φ) :=
  pushNot_of_isSigma00 (.allLtN t h)

theorem pushNot_exLtN {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (h : φ.IsSigma00) :
    (L2.exLtN t φ).pushNot = ∼(L2.exLtN t φ) :=
  pushNot_of_isSigma00 (h.exLtN t)

theorem pushNot_exN_of_not_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : ¬ (∃ⁿ φ).IsSigma00) :
    (∃ⁿ φ).pushNot = ∀ⁿ φ.pushNot := by
  change (if (∃ⁿ φ).IsSigma00 then ∼(∃ⁿ φ) else ∀ⁿ φ.pushNot) = ∀ⁿ φ.pushNot
  simp [h]

theorem pushNot_allN_of_not_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : ¬ (∀ⁿ φ).IsSigma00) :
    (∀ⁿ φ).pushNot = ∃ⁿ φ.pushNot := by
  change (if (∀ⁿ φ).IsSigma00 then ∼(∀ⁿ φ) else ∃ⁿ φ.pushNot) = ∃ⁿ φ.pushNot
  simp [h]

private theorem pushNot_of_ne_quant {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hne1 : ∀ ψ, φ ≠ ∃ⁿ ψ) (hne2 : ∀ ψ, φ ≠ ∀ⁿ ψ) : φ.pushNot = ∼φ := by
  unfold pushNot
  split
  · exact absurd rfl (hne1 _)
  · exact absurd rfl (hne2 _)
  · rfl

/-- `pushNot φ` is semantically equivalent to `∼φ` in every `L2`-model. -/
@[simp] theorem realize_pushNot {N : Type w} [L2.Structure N] {M : SecondOrder.Model N} :
    ∀ {n s : ℕ} (φ : BoundedFormula L2 α β n s) {v : α → N} {xs : Fin n → N}
      {V : β → CodedSet M} {Xs : Fin s → CodedSet M},
      φ.pushNot.Realize M v xs V Xs ↔ ¬ φ.Realize M v xs V Xs := by
  suffices h : ∀ (sz : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s), sizeOf φ = sz →
      ∀ {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M},
        φ.pushNot.Realize M v xs V Xs ↔ ¬ φ.Realize M v xs V Xs from
    fun {n s} φ => h (sizeOf φ) φ rfl
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro n s φ hsz v xs V Xs
    by_cases hsig : φ.IsSigma00
    · simp [pushNot_of_isSigma00 hsig]
    · by_cases hex : ∃ ψ, φ = ∃ⁿ ψ
      · obtain ⟨ψ, rfl⟩ := hex
        have hlt : sizeOf ψ < sz := hsz ▸ sizeOf_exN ψ
        simp [pushNot_exN_of_not_isSigma00 hsig, ih (sizeOf ψ) hlt ψ rfl]
      · by_cases hall : ∃ ψ, φ = ∀ⁿ ψ
        · obtain ⟨ψ, rfl⟩ := hall
          have hlt : sizeOf ψ < sz := hsz ▸ sizeOf_allN ψ
          simp [pushNot_allN_of_not_isSigma00 hsig, ih (sizeOf ψ) hlt ψ rfl]
        · push Not at hex hall
          simp [pushNot_of_ne_quant hex hall]

theorem IsSigma00.pushNot {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.pushNot.IsSigma00 := by
  rw [pushNot_of_isSigma00 h]
  exact h.not

/-- Syntactic duality: `pushNot` sends `IsArithLevel b k` to `IsArithLevel (!b) k`. -/
theorem IsArithLevel.pushNot {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsArithLevel b k) : φ.pushNot.IsArithLevel (!b) k := by
  induction h with
  | sigma00 h => exact .sigma00 h.pushNot
  | lift _ ih => simpa using .lift ih
  | @exN _ _ _ φ₁ _ ih =>
    by_cases h0 : (∃ⁿ φ₁).IsSigma00
    · rw [pushNot_of_isSigma00 h0]
      exact .of_isSigma00 h0.not
    · rw [pushNot_exN_of_not_isSigma00 h0]
      exact .allN ih
  | @allN _ _ _ φ₁ _ ih =>
    by_cases h0 : (∀ⁿ φ₁).IsSigma00
    · rw [pushNot_of_isSigma00 h0]
      exact .of_isSigma00 h0.not
    · rw [pushNot_allN_of_not_isSigma00 h0]
      exact .exN ih

theorem IsSetQF.pushNot {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSetQF) :
    φ.pushNot.IsSetQF := by
  suffices h' : ∀ (sz : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s),
      sizeOf φ = sz → φ.IsSetQF → φ.pushNot.IsSetQF from
    h' (sizeOf φ) φ rfl h
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro n s φ hsz hqf
    by_cases hsig : φ.IsSigma00
    · simp [pushNot_of_isSigma00 hsig, hqf]
    · by_cases hex : ∃ ψ, φ = ∃ⁿ ψ
      · obtain ⟨ψ, rfl⟩ := hex
        have hlt : sizeOf ψ < sz := hsz ▸ sizeOf_exN ψ
        rw [pushNot_exN_of_not_isSigma00 hsig, isSetQF_allN_iff]
        exact ih (sizeOf ψ) hlt ψ rfl (isSetQF_exN_iff.mp hqf)
      · by_cases hall : ∃ ψ, φ = ∀ⁿ ψ
        · obtain ⟨ψ, rfl⟩ := hall
          have hlt : sizeOf ψ < sz := hsz ▸ sizeOf_allN ψ
          rw [pushNot_allN_of_not_isSigma00 hsig, isSetQF_exN_iff]
          exact ih (sizeOf ψ) hlt ψ rfl (isSetQF_allN_iff.mp hqf)
        · push Not at hex hall
          simp [pushNot_of_ne_quant hex hall, hqf]

end Duality

section Witnesses

open TauCeti.SecondOrderArithmetic

private example :
    (L2.allLtN (L2.numTerm 2)
      (((&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) ⊔
        (&0 =' (1 : L2.Term (Empty ⊕ Fin 1))) :
        BareFormula L2 1 0)) : Sentence L2).IsSigma00 := by
  simp

private example :
    (∃ⁿ (&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) : Sentence L2).IsSigma0 1 :=
  .exN (.lift (.sigma00 (by simp)))

private example :
    ¬ (∃ⁿ (&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) : Sentence L2).IsSigma00 := by
  decide

private example :
    ((∃ⁿ (&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) : Sentence L2).pushNot).IsPi0 1 :=
  IsArithLevel.pushNot (.exN (.lift (.sigma00 (by simp))))

private example :
    ¬ (∀ˢ (.bdMem (0 : L2.Term (Empty ⊕ Fin 0)) 0) : Sentence L2).IsArithmetical :=
  not_isSetQF_allS _

end Witnesses

end TauCeti.SecondOrder.BoundedFormula

namespace FirstOrder.Language

open TauCeti.SecondOrder
open scoped TauCeti.SecondOrder

namespace BoundedFormula

/-- Every embedded first-order bounded formula is second-order quantifier-free (`IsSetQF`). -/
@[simp] theorem isSetQF_toSecondOrder {L : Language.{u, v}} {α : Type u'} {β : Type v'}
    {s n : ℕ} (φ : L.BoundedFormula α n) :
    (φ.toSecondOrder (β := β) (s := s)).IsSetQF := by
  induction φ <;> simp [*]

end BoundedFormula

namespace LHom

/-- First-order language homomorphisms preserve `IsSetQF`. -/
theorem isSetQF_onSecondOrderBoundedFormula {L : Language.{u, v}} {L' : Language.{u', v'}}
    (g : L →ᴸ L') {α : Type u''} {β : Type v''} {n s : ℕ}
    {φ : TauCeti.SecondOrder.BoundedFormula L α β n s} (h : φ.IsSetQF) :
    (g.onSecondOrderBoundedFormula φ).IsSetQF := by
  induction h <;> simp [*]

end LHom

end FirstOrder.Language
