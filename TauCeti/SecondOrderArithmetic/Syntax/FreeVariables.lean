/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Basic

/-!
# Free variables of monadic second-order formulas

This file records the free variables of the bounded formulas of
`TauCeti.SecondOrderArithmetic.Syntax.Basic` and turns them into bound ones:

* `TauCeti.SecondOrder.BoundedFormula.freeVarN` and `freeVarS`: the finite sets of free number
  and free set variables occurring in a formula.
* `TauCeti.SecondOrder.BoundedFormula.bindFree`: moves finitely many free number and set
  variables into the leading bound slots of a `TauCeti.SecondOrder.BareFormula`.
-/

public section

universe u v u' v'

namespace TauCeti.SecondOrder.BoundedFormula

open FirstOrder.Language
open scoped FirstOrder

variable {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}

/-- Finite set of free number variables occurring in a bounded formula. -/
def freeVarN [DecidableEq α] : {n s : ℕ} → BoundedFormula L α β n s → Finset α
  | _, _, .falsum => ∅
  | _, _, .equal t₁ t₂ => t₁.varFinsetLeft ∪ t₂.varFinsetLeft
  | _, _, .rel _ ts => Finset.univ.biUnion fun i => (ts i).varFinsetLeft
  | _, _, .mem t _ => t.varFinsetLeft
  | _, _, .imp φ ψ => freeVarN φ ∪ freeVarN ψ
  | _, _, .allN φ => freeVarN φ
  | _, _, .allS φ => freeVarN φ

/-- Finite set of free set variables occurring in a bounded formula. -/
def freeVarS [DecidableEq β] : {n s : ℕ} → BoundedFormula L α β n s → Finset β
  | _, _, .falsum | _, _, .equal _ _ | _, _, .rel _ _ => ∅
  | _, _, .mem _ (.inl Y) => {Y}
  | _, _, .mem _ (.inr _) => ∅
  | _, _, .imp φ ψ => freeVarS φ ∪ freeVarS ψ
  | _, _, .allN φ => freeVarS φ
  | _, _, .allS φ => freeVarS φ

section FreeVarNSimp
variable [DecidableEq α]
@[simp] theorem freeVarN_falsum {n s : ℕ} :
    (.falsum : BoundedFormula L α β n s).freeVarN = ∅ := (rfl)
@[simp] theorem freeVarN_bot {n s : ℕ} :
    (⊥ : BoundedFormula L α β n s).freeVarN = ∅ := (rfl)
@[simp] theorem freeVarN_equal {n s : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁ =' t₂ : BoundedFormula L α β n s).freeVarN = t₁.varFinsetLeft ∪ t₂.varFinsetLeft := (rfl)
@[simp] theorem freeVarN_rel {n s l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (BoundedFormula.rel R ts : BoundedFormula L α β n s).freeVarN =
      Finset.univ.biUnion fun i => (ts i).varFinsetLeft := (rfl)
@[simp] theorem freeVarN_mem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (BoundedFormula.mem t X : BoundedFormula L α β n s).freeVarN = t.varFinsetLeft := (rfl)
@[simp] theorem freeVarN_bdMem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    (bdMem t X : BoundedFormula L α β n s).freeVarN = t.varFinsetLeft := by simp [bdMem_def]
@[simp] theorem freeVarN_imp {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⟹ ψ).freeVarN = φ.freeVarN ∪ ψ.freeVarN := (rfl)
@[simp] theorem freeVarN_allN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (∀ⁿ φ).freeVarN = φ.freeVarN := (rfl)
@[simp] theorem freeVarN_allS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    (∀ˢ φ).freeVarN = φ.freeVarN := (rfl)
@[simp] theorem freeVarN_not {n s : ℕ} (φ : BoundedFormula L α β n s) :
    (∼φ).freeVarN = φ.freeVarN := by simp [not_def]
@[simp] theorem freeVarN_top {n s : ℕ} :
    (⊤ : BoundedFormula L α β n s).freeVarN = ∅ := by simp [top_def]
@[simp] theorem freeVarN_inf {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⊓ ψ).freeVarN = φ.freeVarN ∪ ψ.freeVarN := by simp [inf_def]
@[simp] theorem freeVarN_sup {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⊔ ψ).freeVarN = φ.freeVarN ∪ ψ.freeVarN := by simp [sup_def]
@[simp] theorem freeVarN_iff {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⇔ ψ).freeVarN = φ.freeVarN ∪ ψ.freeVarN := by
  simp only [iff_def, freeVarN_inf, freeVarN_imp]
  rw [Finset.union_comm ψ.freeVarN, Finset.union_self]
@[simp] theorem freeVarN_exN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (∃ⁿ φ).freeVarN = φ.freeVarN := by simp [exN_def]
@[simp] theorem freeVarN_exS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    (∃ˢ φ).freeVarN = φ.freeVarN := by simp [exS_def]
@[simp] theorem freeVarN_wrapQ (isEx : Bool) {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (wrapQ isEx φ).freeVarN = φ.freeVarN := by cases isEx <;> simp
end FreeVarNSimp

section FreeVarSSimp
variable [DecidableEq β]
@[simp] theorem freeVarS_falsum {n s : ℕ} :
    (.falsum : BoundedFormula L α β n s).freeVarS = ∅ := (rfl)
@[simp] theorem freeVarS_bot {n s : ℕ} :
    (⊥ : BoundedFormula L α β n s).freeVarS = ∅ := (rfl)
@[simp] theorem freeVarS_equal {n s : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁ =' t₂ : BoundedFormula L α β n s).freeVarS = ∅ := (rfl)
@[simp] theorem freeVarS_rel {n s l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (BoundedFormula.rel R ts : BoundedFormula L α β n s).freeVarS = ∅ := (rfl)
@[simp] theorem freeVarS_mem_inl {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (Y : β) :
    (BoundedFormula.mem t (.inl Y) : BoundedFormula L α β n s).freeVarS = {Y} := (rfl)
@[simp] theorem freeVarS_mem_inr {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    (BoundedFormula.mem t (.inr X) : BoundedFormula L α β n s).freeVarS = ∅ := (rfl)
@[simp] theorem freeVarS_bdMem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    (bdMem t X : BoundedFormula L α β n s).freeVarS = ∅ := by simp [bdMem_def]
@[simp] theorem freeVarS_imp {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⟹ ψ).freeVarS = φ.freeVarS ∪ ψ.freeVarS := (rfl)
@[simp] theorem freeVarS_allN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (∀ⁿ φ).freeVarS = φ.freeVarS := (rfl)
@[simp] theorem freeVarS_allS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    (∀ˢ φ).freeVarS = φ.freeVarS := (rfl)
@[simp] theorem freeVarS_not {n s : ℕ} (φ : BoundedFormula L α β n s) :
    (∼φ).freeVarS = φ.freeVarS := by simp [not_def]
@[simp] theorem freeVarS_top {n s : ℕ} :
    (⊤ : BoundedFormula L α β n s).freeVarS = ∅ := by simp [top_def]
@[simp] theorem freeVarS_inf {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⊓ ψ).freeVarS = φ.freeVarS ∪ ψ.freeVarS := by simp [inf_def]
@[simp] theorem freeVarS_sup {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⊔ ψ).freeVarS = φ.freeVarS ∪ ψ.freeVarS := by simp [sup_def]
@[simp] theorem freeVarS_iff {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⇔ ψ).freeVarS = φ.freeVarS ∪ ψ.freeVarS := by
  simp only [iff_def, freeVarS_inf, freeVarS_imp]
  rw [Finset.union_comm ψ.freeVarS, Finset.union_self]
@[simp] theorem freeVarS_exN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (∃ⁿ φ).freeVarS = φ.freeVarS := by simp [exN_def]
@[simp] theorem freeVarS_exS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    (∃ˢ φ).freeVarS = φ.freeVarS := by simp [exS_def]
@[simp] theorem freeVarS_wrapQ (isEx : Bool) {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (wrapQ isEx φ).freeVarS = φ.freeVarS := by cases isEx <;> simp
end FreeVarSSimp

/-- Move `p` free number variables and `q` free set variables into the leading bound slots of a
`BareFormula`. -/
def bindFree {p q : ℕ} :
    {n s : ℕ} → BoundedFormula L (Fin p) (Fin q) n s → BareFormula L (p + n) (q + s)
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ =>
    .equal (t₁.relabel (Sum.inr ∘ finSumFinEquiv)) (t₂.relabel (Sum.inr ∘ finSumFinEquiv))
  | _, _, .rel R ts => .rel R fun i => (ts i).relabel (Sum.inr ∘ finSumFinEquiv)
  | _, _, .mem t X => .mem (t.relabel (Sum.inr ∘ finSumFinEquiv)) (Sum.inr (finSumFinEquiv X))
  | _, _, .imp φ ψ => .imp (bindFree (p := p) (q := q) φ) (bindFree (p := p) (q := q) ψ)
  | _, _, .allN φ => .allN (bindFree (p := p) (q := q) φ)
  | _, _, .allS φ => .allS (bindFree (p := p) (q := q) φ)

section BindFreeSimp
variable {p q : ℕ}
@[simp] theorem bindFree_falsum {n s : ℕ} :
    (.falsum : BoundedFormula L (Fin p) (Fin q) n s).bindFree = .falsum := (rfl)
@[simp] theorem bindFree_bot {n s : ℕ} :
    (⊥ : BoundedFormula L (Fin p) (Fin q) n s).bindFree = ⊥ := (rfl)
@[simp] theorem bindFree_equal {n s : ℕ} (t₁ t₂ : L.Term (Fin p ⊕ Fin n)) :
    (t₁ =' t₂ : BoundedFormula L (Fin p) (Fin q) n s).bindFree =
      .equal (t₁.relabel (Sum.inr ∘ finSumFinEquiv)) (t₂.relabel (Sum.inr ∘ finSumFinEquiv)) :=
  (rfl)
@[simp] theorem bindFree_rel {n s l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Fin p ⊕ Fin n)) :
    (BoundedFormula.rel R ts : BoundedFormula L (Fin p) (Fin q) n s).bindFree =
      .rel R fun i => (ts i).relabel (Sum.inr ∘ finSumFinEquiv) := (rfl)
@[simp] theorem bindFree_mem {n s : ℕ} (t : L.Term (Fin p ⊕ Fin n)) (X : Fin q ⊕ Fin s) :
    (BoundedFormula.mem t X : BoundedFormula L (Fin p) (Fin q) n s).bindFree =
      .mem (t.relabel (Sum.inr ∘ finSumFinEquiv)) (Sum.inr (finSumFinEquiv X)) := (rfl)
@[simp] theorem bindFree_bdMem {n s : ℕ} (t : L.Term (Fin p ⊕ Fin n)) (X : Fin s) :
    (bdMem t X : BoundedFormula L (Fin p) (Fin q) n s).bindFree =
      bdMem (t.relabel (Sum.inr ∘ finSumFinEquiv)) (Fin.natAdd q X) := by
  simp [bdMem_def, finSumFinEquiv_apply_right]
@[simp] theorem bindFree_imp {n s : ℕ} (φ ψ : BoundedFormula L (Fin p) (Fin q) n s) :
    (φ ⟹ ψ).bindFree = φ.bindFree ⟹ ψ.bindFree := (rfl)
@[simp] theorem bindFree_allN {n s : ℕ} (φ : BoundedFormula L (Fin p) (Fin q) (n + 1) s) :
    (∀ⁿ φ).bindFree = ∀ⁿ φ.bindFree := (rfl)
@[simp] theorem bindFree_allS {n s : ℕ} (φ : BoundedFormula L (Fin p) (Fin q) n (s + 1)) :
    (∀ˢ φ).bindFree = ∀ˢ φ.bindFree := (rfl)
@[simp] theorem bindFree_not {n s : ℕ} (φ : BoundedFormula L (Fin p) (Fin q) n s) :
    (∼φ).bindFree = ∼φ.bindFree := (rfl)
@[simp] theorem bindFree_top {n s : ℕ} :
    (⊤ : BoundedFormula L (Fin p) (Fin q) n s).bindFree = ⊤ := (rfl)
@[simp] theorem bindFree_inf {n s : ℕ} (φ ψ : BoundedFormula L (Fin p) (Fin q) n s) :
    (φ ⊓ ψ).bindFree = φ.bindFree ⊓ ψ.bindFree := (rfl)
@[simp] theorem bindFree_sup {n s : ℕ} (φ ψ : BoundedFormula L (Fin p) (Fin q) n s) :
    (φ ⊔ ψ).bindFree = φ.bindFree ⊔ ψ.bindFree := (rfl)
@[simp] theorem bindFree_iff {n s : ℕ} (φ ψ : BoundedFormula L (Fin p) (Fin q) n s) :
    (φ ⇔ ψ).bindFree = (φ.bindFree ⇔ ψ.bindFree) := by simp [iff_def]
@[simp] theorem bindFree_exN {n s : ℕ} (φ : BoundedFormula L (Fin p) (Fin q) (n + 1) s) :
    (∃ⁿ φ).bindFree = ∃ⁿ φ.bindFree := (rfl)
@[simp] theorem bindFree_exS {n s : ℕ} (φ : BoundedFormula L (Fin p) (Fin q) n (s + 1)) :
    (∃ˢ φ).bindFree = ∃ˢ φ.bindFree := (rfl)
@[simp] theorem bindFree_wrapQ (isEx : Bool) {n s : ℕ}
    (φ : BoundedFormula L (Fin p) (Fin q) (n + 1) s) :
    (wrapQ isEx φ).bindFree = wrapQ isEx φ.bindFree := by cases isEx <;> simp

/-- Inserting a bound number variable commutes with `bindFree`, shifting the insertion index past
the `p` newly bound free number variables. -/
@[simp] theorem bindFree_insertN {n s : ℕ} (r : Fin (n + 1))
    (φ : BoundedFormula L (Fin p) (Fin q) n s) :
    (φ.insertN r).bindFree = φ.bindFree.insertN (Fin.natAdd (m := n + 1) p r) := by
  revert r
  induction φ with
  | falsum => intro _; simp [insertN_def]
  | equal =>
    intro r
    simp only [insertN_def, substBoundN_equal, bindFree_equal]
    exact congrArg₂ _ (Term.relabel_sumInr_finSumFinEquiv_subst_succAbove r _)
      (Term.relabel_sumInr_finSumFinEquiv_subst_succAbove r _)
  | rel =>
    intro r
    simp only [insertN_def, substBoundN_rel, bindFree_rel]
    exact congrArg _ (funext fun i => Term.relabel_sumInr_finSumFinEquiv_subst_succAbove r _)
  | mem =>
    intro r
    simp only [insertN_def, substBoundN_mem, bindFree_mem]
    exact congrArg (BoundedFormula.mem · _)
      (Term.relabel_sumInr_finSumFinEquiv_subst_succAbove r _)
  | imp _ _ ih₁ ih₂ =>
    intro r
    simp only [insertN_def, substBoundN_imp, bindFree_imp]
    rw [← insertN_def, ← insertN_def, ih₁ r, ih₂ r, insertN_def, insertN_def]
  | allN _ ih =>
    intro r
    have hc : Fin.natAdd (m := _ + 2) p r.castSucc = (Fin.natAdd (m := _ + 1) p r).castSucc :=
      Fin.ext rfl
    have hih := ih r.castSucc
    simp only [insertN_def, substBoundN_allN, bindFree_allN, Function.comp_apply,
      Term.liftSubst_var_succAbove]
    simp only [insertN_def, Function.comp_apply, hc] at hih
    exact congrArg BoundedFormula.allN hih
  | allS _ ih =>
    intro r
    simp only [insertN_def, substBoundN_allS, bindFree_allS]
    rw [← insertN_def, ih r, insertN_def]
end BindFreeSimp

/-- Binding free variables into leading bound slots preserves `IsSetQF`. -/
theorem IsSetQF.bindFree {p q n s : ℕ} {φ : BoundedFormula L (Fin p) (Fin q) n s}
    (h : φ.IsSetQF) : φ.bindFree.IsSetQF := by
  induction h <;> simp [*]

end TauCeti.SecondOrder.BoundedFormula
