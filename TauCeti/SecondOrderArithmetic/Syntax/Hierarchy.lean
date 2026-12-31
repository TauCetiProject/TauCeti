/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.L2
import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Arithmetical formula hierarchy for `L₂`

This file defines the syntactic quantifier hierarchy over `TauCeti.SecondOrder.BoundedFormula`
and negation duality for the language `L₂` of second-order arithmetic:

* `TauCeti.SecondOrder.BoundedFormula.IsArithmetical`: specialization of the generic
  `TauCeti.SecondOrder.BoundedFormula.IsSetQF` (from `TauCeti.SecondOrderArithmetic.Syntax.Basic`)
  to `L2`.
* `TauCeti.SecondOrder.BoundedFormula.IsSigma00`: bounded (`Σ⁰₀`) formulas of `L₂`, built from
  atomic formulas and `⊥` via propositional connectives and bounded number quantifiers `L2.allLtN`
  (equivalently `L2.exLtN`).
* `TauCeti.SecondOrder.BoundedFormula.IsArithLevel`, `IsSigma0`, and `IsPi0`: unified
  polarity-indexed inductive for the arithmetical hierarchy `Σ⁰ₖ` (`isSigma = true`) and `Π⁰ₖ`
  (`isSigma = false`) of alternating unbounded number-quantifier blocks over a `Σ⁰₀` matrix.
* `TauCeti.SecondOrder.BoundedFormula.pushNot`: negation-pushing syntactic duality between
  `IsSigma0 k` and `IsPi0 k` preserving `IsSigma00` and bounded quantifiers.
* `TauCeti.SecondOrder.BoundedFormula.wrapQInduction` (and `isArithLevel_wrapQ`,
  `isArithLevel_of_wrapQ`, `isArithLevel_not_of_ne_wrapQ`): hierarchy lemmas and well-founded
  peeling induction for leading non-`Σ⁰₀` quantifiers over
  `TauCeti.SecondOrder.BoundedFormula.wrapQ` (from `TauCeti.SecondOrderArithmetic.Syntax.Basic`).
* `TauCeti.SecondOrder.BoundedFormula.IsArithLevel.induction_sigma01`: induction principle for
  `Σ⁰₁` formulas into a `Σ⁰₀` base case and a non-`Σ⁰₀` existential-quantifier step.
* `TauCeti.SecondOrder.BoundedFormula.boundExN`: single-witness bounded truncation of leading
  non-`Σ⁰₀` existential number quantifiers of a formula.
* `TauCeti.SecondOrder.BoundedFormula.leastWitness`: least-witness formula combinator on the last
  bound number variable, preserving `IsSigma00` and `IsSetQF`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.3.1, II.1.2, III.1.1, III.1.3.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §5.2.1.
-/

public section

universe u' v' u'' v'' w

namespace TauCeti.SecondOrder.BoundedFormula

open FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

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

/-- Inserting an unused bound number variable preserves `IsSigma00`. -/
theorem IsSigma00.insertN {n s : ℕ} {p : Fin (n + 1)} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsSigma00) : (φ.insertN p).IsSigma00 := by
  rw [insertN_def]; exact h.substBoundN _

/-- Bound set-variable renaming preserves `IsSigma00`. -/
theorem IsSigma00.renameS {n s s' : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00)
    (τ : Fin s → Fin s') : (φ.renameS τ).IsSigma00 := by
  induction h generalizing s' with | mem t X => cases X <;> simp | _ => simp [*]

/-- Weakening bound set variables preserves `IsSigma00`. -/
theorem IsSigma00.liftS {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.liftS.IsSigma00 := by
  rw [liftS_def]; exact h.renameS Fin.castSucc

/-- Binding free variables into leading bound slots preserves `IsSigma00`. -/
theorem IsSigma00.bindFree {p q n s : ℕ} {φ : BoundedFormula L2 (Fin p) (Fin q) n s}
    (h : φ.IsSigma00) : φ.bindFree.IsSigma00 := by
  induction h <;> simp [*]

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

/-- Decidability of `IsSigma00` (requiring no `DecidableEq` instances). -/
instance decidableIsSigma00 : {n s : ℕ} → (φ : BoundedFormula L2 α β n s) → Decidable φ.IsSigma00
  | _, _, .falsum => isTrue .falsum
  | _, _, .equal _ _ => isTrue (.equal _ _)
  | _, _, .rel R ts => isTrue (.rel R ts)
  | _, _, .mem _ _ => isTrue (.mem _ _)
  | _, _, .imp φ ψ =>
    @decidable_of_iff' (φ ⟹ ψ).IsSigma00 (φ.IsSigma00 ∧ ψ.IsSigma00) isSigma00_imp_iff
      (@instDecidableAnd _ _ (decidableIsSigma00 φ) (decidableIsSigma00 ψ))
  | _, _, .allS _ => isFalse (not_isSigma00_allS _)
  | n, _, .allN ψ =>
    match ψ with
    | .imp (.rel L2Rel.lt ts) χ =>
      let rec decTerm : (u : L2.Term (α ⊕ Fin (n + 1))) →
          Decidable (∃ t : L2.Term (α ⊕ Fin n), t.liftAt 1 n = u)
        | .var (.inl a) => isTrue ⟨.var (.inl a), by simp [Term.liftAt_one_self]⟩
        | .var (.inr i) =>
          decidable_of_iff (i.val < n) (by exact (Term.exists_liftAt_self_var_inr_iff i).symm)
        | .func f ts =>
          @decidable_of_iff' _ _ (by exact Term.exists_liftAt_func_iff f ts)
            (@Fintype.decidableForallFintype _ _ (fun i => decTerm (ts i)) _)
      let d0 : Decidable (ts 0 = &(Fin.last n)) :=
        match ts 0 with
        | .var (.inr i) => decidable_of_iff (i = Fin.last n) (by simp)
        | .var (.inl _) | .func _ _ => isFalse (by simp)
      @decidable_of_iff' _ _ (by exact isSigma00_allN_imp_lt_iff ts χ)
        (@instDecidableAnd _ _ d0
          (@instDecidableAnd _ _ (decTerm (ts 1)) (decidableIsSigma00 χ)))
    | .falsum | .equal _ _ | .mem _ _ | .rel _ _ | .allN _ | .allS _ =>
      isFalse fun h => by rw [isSigma00_allN_iff] at h; rcases h with ⟨_, _, h, _⟩; cases h
    | .imp .falsum _ | .imp (.equal _ _) _ | .imp (.mem _ _) _ | .imp (.imp _ _) _
    | .imp (.allN _) _ | .imp (.allS _) _ =>
      isFalse fun h => by
        rw [isSigma00_allN_iff] at h; rcases h with ⟨_, _, h, _⟩; simp [L2.ltFormula_def] at h

end ArithmeticalAndSigma00

section ArithLevel

open TauCeti.SecondOrderArithmetic

variable {α : Type u'} {β : Type v'} {α' : Type u''} {β' : Type v''}

/-- Alternating quantifier levels `Σ⁰ₖ` (`true`) and `Π⁰ₖ` (`false`) over a `Σ⁰₀` matrix,
closed under inclusion of the dual class at the previous level (`Π⁰ₖ ⊆ Σ⁰ₖ₊₁`, `Σ⁰ₖ ⊆ Π⁰ₖ₊₁`)
and under matching unbounded number quantifiers (`∃ⁿ` for `Σ`, `∀ⁿ` for `Π`). -/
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

/-- Same-polarity weakening: `IsArithLevel b k → IsArithLevel b (k + 1)`. -/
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

/-- Inserting an unused bound number variable preserves `IsArithLevel`. -/
theorem IsArithLevel.insertN {b : Bool} {k n s : ℕ} {p : Fin (n + 1)}
    {φ : BoundedFormula L2 α β n s} (h : φ.IsArithLevel b k) :
    (φ.insertN p).IsArithLevel b k := by
  rw [insertN_def]; exact h.substBoundN _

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

/-- Binding free variables into leading bound slots preserves `IsArithLevel`. -/
theorem IsArithLevel.bindFree {b : Bool} {k p q n s : ℕ}
    {φ : BoundedFormula L2 (Fin p) (Fin q) n s} (h : φ.IsArithLevel b k) :
    φ.bindFree.IsArithLevel b k := by
  induction h with
  | sigma00 h => exact .sigma00 h.bindFree
  | lift _ ih => exact .lift ih
  | exN _ ih => simpa using .exN ih
  | allN _ ih => simpa using .allN ih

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

private theorem isSigma00_of_allN {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : (∀ⁿ φ).IsSigma00) : φ.IsSigma00 := by
  obtain ⟨_, _, rfl, hχ⟩ := isSigma00_allN_iff.mp h
  exact isSigma00_imp_iff.mpr ⟨isSigma00_ltFormula _ _, hχ⟩

private theorem isArithLevel_of_exN_aux {b : Bool} {k n s : ℕ}
    {χ : BoundedFormula L2 α β n s} (h : χ.IsArithLevel b k) :
    ∀ {φ : BoundedFormula L2 α β (n + 1) s}, χ = ∃ⁿ φ → φ.IsArithLevel true k := by
  induction h with
  | sigma00 h =>
    intro φ hχ
    subst hχ
    rw [exN_def, isSigma00_not_iff] at h
    exact .sigma00 (isSigma00_not_iff.mp (isSigma00_of_allN h))
  | lift _ ih => intro φ hχ; exact (ih hχ).lift_same
  | exN h' _ => intro φ hχ; rw [exN_injective hχ] at h'; exact h'
  | allN _ _ => intro φ hχ; rw [exN_def, not_def] at hχ; cases hχ

/-- If `∃ⁿ φ` is in `IsArithLevel b k`, then `φ` is in `Σ⁰ₖ`. -/
theorem isArithLevel_of_exN {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : (∃ⁿ φ).IsArithLevel b k) : φ.IsArithLevel true k :=
  isArithLevel_of_exN_aux h rfl

private theorem isArithLevel_of_allN_aux {b : Bool} {k n s : ℕ}
    {χ : BoundedFormula L2 α β n s} (h : χ.IsArithLevel b k) :
    ∀ {φ : BoundedFormula L2 α β (n + 1) s}, χ = ∀ⁿ φ → φ.IsArithLevel false k := by
  induction h with
  | sigma00 h =>
    intro φ hχ
    subst hχ
    exact .sigma00 (isSigma00_of_allN h)
  | lift _ ih => intro φ hχ; exact (ih hχ).lift_same
  | exN _ _ => intro φ hχ; rw [exN_def, not_def] at hχ; cases hχ
  | allN h' _ => intro φ hχ; rw [allN.injEq] at hχ; rw [hχ] at h'; exact h'

/-- If `∀ⁿ φ` is in `IsArithLevel b k`, then `φ` is in `Π⁰ₖ`. -/
theorem isArithLevel_of_allN {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : (∀ⁿ φ).IsArithLevel b k) : φ.IsArithLevel false k :=
  isArithLevel_of_allN_aux h rfl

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

/-- Push a single outer negation past unbounded `∃ⁿ` and `∀ⁿ` quantifiers while preserving `Σ⁰₀`
subformulas (including bounded quantifiers `L2.allLtN` and `L2.exLtN`). -/
def pushNot {n s : ℕ} : BoundedFormula L2 α β n s → BoundedFormula L2 α β n s
  | φ@(.imp (.allN (.imp ψ .falsum)) .falsum) =>
    if φ.IsSigma00 then ∼φ else ∀ⁿ (pushNot ψ)
  | φ@(.allN ψ) =>
    if φ.IsSigma00 then ∼φ else ∃ⁿ (pushNot ψ)
  | φ => ∼φ

/-- On a `Σ⁰₀` formula, `pushNot` simply prepends syntactic negation. -/
@[simp] theorem pushNot_of_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    φ.pushNot = ∼φ := by
  unfold pushNot
  split <;> simp [h]

/-- On a bounded universal quantifier over a `Σ⁰₀` body, `pushNot` prepends negation. -/
theorem pushNot_allLtN {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (h : φ.IsSigma00) :
    (L2.allLtN t φ).pushNot = ∼(L2.allLtN t φ) :=
  pushNot_of_isSigma00 (.allLtN t h)

/-- On a bounded existential quantifier over a `Σ⁰₀` body, `pushNot` prepends negation. -/
theorem pushNot_exLtN {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (h : φ.IsSigma00) :
    (L2.exLtN t φ).pushNot = ∼(L2.exLtN t φ) :=
  pushNot_of_isSigma00 (h.exLtN t)

/-- On a non-`Σ⁰₀` existential number quantifier, `pushNot` dualizes it to `∀ⁿ` and recurses. -/
@[simp] theorem pushNot_exN_of_not_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : ¬ (∃ⁿ φ).IsSigma00) :
    (∃ⁿ φ).pushNot = ∀ⁿ φ.pushNot := by
  conv_lhs => rw [exN_eq_imp_allN]; unfold pushNot
  simp [← exN_eq_imp_allN, h]

/-- On a non-`Σ⁰₀` universal number quantifier, `pushNot` dualizes it to `∃ⁿ` and recurses. -/
@[simp] theorem pushNot_allN_of_not_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : ¬ (∀ⁿ φ).IsSigma00) :
    (∀ⁿ φ).pushNot = ∃ⁿ φ.pushNot := by
  conv_lhs => unfold pushNot
  simp [h]

/-- On a formula that is neither `∃ⁿ` nor `∀ⁿ`, `pushNot` simply prepends syntactic negation. -/
theorem pushNot_of_ne_quant {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hne1 : ∀ ψ, φ ≠ ∃ⁿ ψ) (hne2 : ∀ ψ, φ ≠ ∀ⁿ ψ) : φ.pushNot = ∼φ := by
  unfold pushNot
  split
  · exact absurd rfl (hne1 _)
  · exact absurd rfl (hne2 _)
  · rfl

private theorem pushNotInduction {P : ∀ {n s : ℕ}, BoundedFormula L2 α β n s → Prop}
    (sigma00 : ∀ {n s : ℕ} {φ : BoundedFormula L2 α β n s}, φ.IsSigma00 → P φ)
    (exN : ∀ {n s : ℕ} {ψ : BoundedFormula L2 α β (n + 1) s},
      ¬ (∃ⁿ ψ).IsSigma00 → P ψ → P (∃ⁿ ψ))
    (allN : ∀ {n s : ℕ} {ψ : BoundedFormula L2 α β (n + 1) s},
      ¬ (∀ⁿ ψ).IsSigma00 → P ψ → P (∀ⁿ ψ))
    (other : ∀ {n s : ℕ} {φ : BoundedFormula L2 α β n s},
      ¬ φ.IsSigma00 → (∀ ψ, φ ≠ ∃ⁿ ψ) → (∀ ψ, φ ≠ ∀ⁿ ψ) → P φ)
    {n s : ℕ} (φ : BoundedFormula L2 α β n s) : P φ := by
  by_cases hsig : φ.IsSigma00
  · exact sigma00 hsig
  · by_cases hex : ∃ ψ, φ = ∃ⁿ ψ
    · obtain ⟨ψ, hψ⟩ := hex
      have hlt : sizeOf ψ < sizeOf φ := hψ ▸ sizeOf_lt_sizeOf_exN ψ
      subst hψ
      exact exN hsig (pushNotInduction sigma00 exN allN other ψ)
    · by_cases hall : ∃ ψ, φ = ∀ⁿ ψ
      · obtain ⟨ψ, hψ⟩ := hall
        have hlt : sizeOf ψ < sizeOf φ := hψ ▸ sizeOf_lt_sizeOf_allN ψ
        subst hψ
        exact allN hsig (pushNotInduction sigma00 exN allN other ψ)
      · push Not at hex hall
        exact other hsig hex hall
termination_by sizeOf φ

/-- `pushNot φ` is semantically equivalent to `∼φ` in every `L2`-model. -/
@[simp] theorem realize_pushNot {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} (φ : BoundedFormula L2 α β n s) {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    φ.pushNot.Realize M v xs V Xs ↔ ¬ φ.Realize M v xs V Xs := by
  induction φ using pushNotInduction generalizing v V with
  | sigma00 hsig => simp [hsig]
  | exN hsig ih => simp [hsig, ih]
  | allN hsig ih => simp [hsig, ih]
  | other _ hex hall => simp [pushNot_of_ne_quant hex hall]

/-- `pushNot` preserves `IsSigma00`. -/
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

/-- `pushNot` preserves `IsSetQF`. -/
theorem IsSetQF.pushNot {n s : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSetQF) :
    φ.pushNot.IsSetQF := by
  induction φ using pushNotInduction with
  | sigma00 hsig => simp [hsig, h]
  | exN hsig ih => simp [hsig, ih (isSetQF_exN_iff.mp h)]
  | allN hsig ih => simp [hsig, ih (isSetQF_allN_iff.mp h)]
  | other _ hex hall => simp [pushNot_of_ne_quant hex hall, h]

end Duality

section WrapQ

open TauCeti.SecondOrderArithmetic

variable {α : Type u'} {β : Type v'}

/-- Wrapping a formula in `IsArithLevel isEx (k + 1)` with `wrapQ isEx` preserves
`IsArithLevel isEx (k + 1)`. -/
theorem isArithLevel_wrapQ {isEx : Bool} {k n s : ℕ}
    {φ : BoundedFormula L2 α β (n + 1) s} (h : φ.IsArithLevel isEx (k + 1)) :
    (wrapQ isEx φ).IsArithLevel isEx (k + 1) := by
  cases isEx
  · exact wrapQ_false φ ▸ .allN h
  · exact wrapQ_true φ ▸ .exN h

/-- If `wrapQ isEx φ` belongs to `IsArithLevel b' k`, then `φ` belongs to
`IsArithLevel isEx k`. -/
theorem isArithLevel_of_wrapQ {b' isEx : Bool} {k n s : ℕ}
    {φ : BoundedFormula L2 α β (n + 1) s} (h : (wrapQ isEx φ).IsArithLevel b' k) :
    φ.IsArithLevel isEx k := by
  cases isEx
  · exact isArithLevel_of_allN (wrapQ_false φ ▸ h)
  · exact isArithLevel_of_exN (wrapQ_true φ ▸ h)

/-- A formula in `IsArithLevel isEx (k + 1)` that is not of the form `wrapQ isEx ψ`
already belongs to the dual class `IsArithLevel (!isEx) k`. -/
theorem isArithLevel_not_of_ne_wrapQ {isEx : Bool} {k n s : ℕ}
    {φ : BoundedFormula L2 α β n s} (h : φ.IsArithLevel isEx (k + 1))
    (hne : ∀ ψ, φ ≠ wrapQ isEx ψ) : φ.IsArithLevel (!isEx) k := by
  cases isEx
  · exact isArithLevel_true_of_not_allN h (by simpa using hne)
  · exact isArithLevel_false_of_not_exN h (by simpa using hne)

/-- Induction principle peeling leading non-`Σ⁰₀` number quantifiers of polarity `isEx`
(`∃ⁿ` for `isEx = true`, `∀ⁿ` for `isEx = false`), with base cases for `Σ⁰₀` formulas and
non-`Σ⁰₀` formulas not headed by `wrapQ isEx`. -/
theorem wrapQInduction (isEx : Bool) {s : ℕ}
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

end WrapQ

section BoundExN

open TauCeti.SecondOrderArithmetic

variable {α : Type u'} {β : Type v'}

/-- Induction principle for `Σ⁰₁` formulas: a property holds for every `Σ⁰₁` formula if it
holds for all `Σ⁰₀` formulas and is preserved by non-`Σ⁰₀` existential number quantifiers
`∃ⁿ`. -/
theorem IsArithLevel.induction_sigma01
    {P : ∀ {n s : ℕ}, BoundedFormula L2 α β n s → Prop}
    (sigma00 : ∀ {n s : ℕ} {φ : BoundedFormula L2 α β n s}, φ.IsSigma00 → P φ)
    (exN : ∀ {n s : ℕ} {ψ : BoundedFormula L2 α β (n + 1) s},
      ψ.IsSigma0 1 → ¬ (∃ⁿ ψ).IsSigma00 → P ψ → P (∃ⁿ ψ))
    {n s : ℕ} {φ : BoundedFormula L2 α β n s} (hφ : φ.IsSigma0 1) : P φ := by
  suffices ∀ {b : Bool} {k n s : ℕ} {φ : BoundedFormula L2 α β n s},
      φ.IsArithLevel b k → b = true → k = 1 → P φ from this hφ rfl rfl
  intro b k n s φ h
  induction h with
  | sigma00 _ => intro _ hk; cases hk
  | lift h' =>
    intro hb hk
    cases hb; cases hk
    exact sigma00 (isArithLevel_zero_iff.mp h')
  | @exN _ _ _ ψ hψ ih =>
    intro _ hk
    cases hk
    by_cases h0 : (∃ⁿ ψ).IsSigma00
    · exact sigma00 h0
    · exact exN hψ h0 (ih rfl rfl)
  | allN _ _ => intro hb _; cases hb

/-- Replace every leading non-`Σ⁰₀` unbounded existential number quantifier `∃ⁿ` of `φ` by a
bounded existential quantifier `< &(Fin.last n)` sharing a single fresh bound variable. -/
def boundExN : {n s : ℕ} → BoundedFormula L2 α β n s → BoundedFormula L2 α β (n + 1) s
  | n, _, φ =>
    if φ.IsSigma00 then φ.liftN
    else
      peelMatch true φ (fun ψ _ =>
        L2.exLtN (&(Fin.last n))
          ((boundExN ψ).substBoundN
            (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc)) (&(Fin.last (n + 1))))
              (&(Fin.last n).castSucc)))) φ.liftN
termination_by _ _ φ => sizeOf φ

/-- On a `Σ⁰₀` formula, `boundExN` simply weakens the bound number context by one variable. -/
@[simp] theorem boundExN_of_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsSigma00) : boundExN φ = φ.liftN := by
  unfold boundExN; simp [h]

/-- On a non-`Σ⁰₀` existential number quantifier `∃ⁿ ψ`, `boundExN` replaces the outer
quantifier by a bounded existential `< &(Fin.last n)` and swaps the last two bound number
variables inside `boundExN ψ`. -/
@[simp] theorem boundExN_exN_of_not_isSigma00 {n s : ℕ}
    {ψ : BoundedFormula L2 α β (n + 1) s} (h : ¬ (∃ⁿ ψ).IsSigma00) :
    boundExN (∃ⁿ ψ) = L2.exLtN (&(Fin.last n))
      ((boundExN ψ).substBoundN
        (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc)) (&(Fin.last (n + 1))))
          (&(Fin.last n).castSucc))) := by
  conv_lhs => rw [boundExN]
  rw [ite_eq_right fun hs => absurd hs h, peelMatch_true_exN]

/-- On a formula not of the form `∃ⁿ ψ`, `boundExN` simply weakens the bound number context by
one variable. -/
theorem boundExN_of_ne_exN {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hne : ∀ ψ, φ ≠ ∃ⁿ ψ) : boundExN φ = φ.liftN := by
  by_cases hsig : φ.IsSigma00
  · exact boundExN_of_isSigma00 hsig
  · rw [boundExN, ite_eq_right fun hs => absurd hs hsig,
      peelMatch_of_ne_wrapQ true φ _ _ (by simpa using hne)]

/-- Realizing `boundExN (∃ⁿ ψ)` at witness bound `u` when `∃ⁿ ψ` is not `Σ⁰₀` bounds the
outermost witness by `u` and passes `u` to `boundExN ψ`. -/
@[simp↓] theorem realize_boundExN_exN_of_not_isSigma00 {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {ψ : BoundedFormula L2 α β (n + 1) s}
    (h : ¬ (∃ⁿ ψ).IsSigma00) {v : α → N} {xs : Fin n → N} {u : N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (boundExN (∃ⁿ ψ)).Realize M v (Fin.snoc xs u) V Xs ↔
      ∃ y : N, L2.lt y u ∧ (boundExN ψ).Realize M v (Fin.snoc (Fin.snoc xs y) u) V Xs := by
  rw [boundExN_exN_of_not_isSigma00 h]
  simp only [L2.realize_exLtN, realize_substBoundN_snoc_snoc,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- Applying `boundExN` to any `Σ⁰₁` formula yields a `Σ⁰₀` formula. -/
theorem IsArithLevel.isSigma00_boundExN {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hφ : φ.IsSigma0 1) : (boundExN φ).IsSigma00 :=
  hφ.induction_sigma01 (P := fun φ => (boundExN φ).IsSigma00)
    (fun h0 => by rw [boundExN_of_isSigma00 h0]; exact h0.liftN)
    (fun _ h0 ih => by
      rw [boundExN_exN_of_not_isSigma00 h0]
      exact (isSigma00_exLtN_iff _).mpr (ih.substBoundN _))

end BoundExN

section LeastWitness

open TauCeti.SecondOrderArithmetic

variable {α : Type u'} {β : Type v'}

/-- Formula stating that the last bound number variable is the least witness to `φ` (holding all
other variables fixed). Preserves `Σ⁰₀` (`isSigma00_leastWitness_iff`) and arithmeticality
(`isSetQF_leastWitness_iff`). -/
def leastWitness {n s : ℕ} (φ : BoundedFormula L2 α β (n + 1) s) :
    BoundedFormula L2 α β (n + 1) s :=
  φ ⊓ L2.allLtN (&(Fin.last n)) (∼(φ.insertN (Fin.last n).castSucc))

/-- Defining equation for `leastWitness`. -/
theorem leastWitness_def {n s : ℕ} (φ : BoundedFormula L2 α β (n + 1) s) :
    φ.leastWitness = φ ⊓ L2.allLtN (&(Fin.last n)) (∼(φ.insertN (Fin.last n).castSucc)) :=
  (rfl)

/-- Free number-variable substitution commutes with `leastWitness`. -/
@[simp] theorem subst_leastWitness {α' : Type u''} {n s : ℕ} (σ : α → L2.Term α')
    (φ : BoundedFormula L2 α β (n + 1) s) :
    φ.leastWitness.subst σ = (φ.subst σ).leastWitness := by
  simp [leastWitness_def, insertN_def, subst_substBoundN]

/-- Bound number-variable substitution lifted via `Term.liftSubst` commutes with `leastWitness`,
preserving the final witness slot. -/
@[simp] theorem substBoundN_leastWitness {m n s : ℕ} (σ : Fin m → L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (m + 1) s) :
    φ.leastWitness.substBoundN (Term.liftSubst σ) =
      (φ.substBoundN (Term.liftSubst σ)).leastWitness := by
  have hsub :
      (fun i : Fin (m + 1) =>
        Term.liftSubst (Term.liftSubst σ) ((Fin.last m).castSucc.succAbove i)) =
      fun i =>
        (Term.liftSubst σ i).subst
          (Sum.elim (Term.var ∘ Sum.inl) fun k => &((Fin.last n).castSucc.succAbove k)) := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succAbove_castSucc_self, Fin.succ_last, Term.liftSubst_last, Term.liftSubst_last]
      simp
    | cast j =>
      rw [Fin.castSucc_succAbove_castSucc, Fin.succAbove_last, Term.liftSubst_castSucc,
        Term.liftSubst_castSucc, Term.subst_relabel,
        Term.relabel_relabel, Term.relabel_eq_subst]
      congr 1
      funext x
      rcases x with a | k
      · rfl
      · simp [Fin.castSucc_succAbove_castSucc, Fin.succAbove_last]
  simp only [leastWitness_def, substBoundN_inf, L2.substBoundN_allLtN, substBoundN_not,
    insertN_def, substBoundN_substBoundN, Function.comp_apply, Term.subst, Sum.elim_inr,
    Term.liftSubst_last, hsub]

/-- Free-variable relabelling commutes with `leastWitness`. -/
@[simp] theorem relabel_leastWitness {α' : Type u''} {β' : Type v''} {n s : ℕ}
    (f : α → α') (g : β → β') (φ : BoundedFormula L2 α β (n + 1) s) :
    φ.leastWitness.relabel f g = (φ.relabel f g).leastWitness := by
  simp [leastWitness_def, insertN_def, relabel_substBoundN]

/-- Bound set-variable renaming commutes with `leastWitness`. -/
@[simp] theorem renameS_leastWitness {n s s' : ℕ} (τ : Fin s → Fin s')
    (φ : BoundedFormula L2 α β (n + 1) s) :
    φ.leastWitness.renameS τ = (φ.renameS τ).leastWitness := by
  simp [leastWitness_def, insertN_def, renameS_substBoundN]

/-- `leastWitness` preserves and reflects `IsSetQF`. -/
@[simp] theorem isSetQF_leastWitness_iff {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s} :
    φ.leastWitness.IsSetQF ↔ φ.IsSetQF := by
  simp only [leastWitness_def, isSetQF_inf_iff, isSetQF_allLtN_iff, isSetQF_not_iff]
  exact ⟨And.left, fun h => ⟨h, h.insertN⟩⟩

/-- `leastWitness` preserves and reflects `IsSigma00`. -/
@[simp] theorem isSigma00_leastWitness_iff {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s} :
    φ.leastWitness.IsSigma00 ↔ φ.IsSigma00 := by
  simp only [leastWitness_def, isSigma00_inf_iff, isSigma00_allLtN_iff, isSigma00_not_iff]
  exact ⟨And.left, fun h => ⟨h, h.insertN⟩⟩

/-- Applying `leastWitness` to a `Σ⁰₀` formula yields a `Σ⁰₀` formula. -/
theorem IsSigma00.leastWitness {n s : ℕ} {φ : BoundedFormula L2 α β (n + 1) s}
    (h : φ.IsSigma00) : φ.leastWitness.IsSigma00 :=
  isSigma00_leastWitness_iff.mpr h

/-- `φ.leastWitness` holds at `xs` iff `φ` holds at `xs` and fails at every smaller value in the
last bound number slot. -/
@[simp] theorem realize_leastWitness {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} (φ : BoundedFormula L2 α β (n + 1) s) {v : α → N} {xs : Fin (n + 1) → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    φ.leastWitness.Realize M v xs V Xs ↔
      φ.Realize M v xs V Xs ∧
        ∀ y : N, L2.lt y (xs (Fin.last n)) → ¬ φ.Realize M v (Fin.snoc (Fin.init xs) y) V Xs := by
  simp only [leastWitness_def, realize_inf, L2.realize_allLtN, realize_not, realize_insertN,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.removeNth_castSucc_snoc, Fin.removeNth_last]

end LeastWitness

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
