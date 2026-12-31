/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Semantics
import TauCeti.ModelTheory.Semantics
import TauCeti.Data.Fin.VecNotation
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.SuccAbove
import Mathlib.Data.Fin.Tuple.Reflection

/-!
# The language `L₂` of second-order arithmetic

This file defines the first-order language `L2` of arithmetic (`0`, `1`, `+`, `·`, `<`), its
finite symbol signature, standard numerals `L2.numTerm` and `L2.numOfNat`, bounded number
quantifiers `L2.allLtN` and `L2.exLtN`, and the compatibility typeclass `L2.CompatibleArith`
linking `L2.Structure` to standard arithmetic operations (paralleling Mathlib's
`FirstOrder.Ring.CompatibleRing`).

## Main definitions

* `TauCeti.SecondOrderArithmetic.L2Func`, `TauCeti.SecondOrderArithmetic.L2Rel`, and
  `TauCeti.SecondOrderArithmetic.L2`: the signature `{0, 1, +, ·, <}` of arithmetic.
* `TauCeti.SecondOrderArithmetic.L2.ltFormula`, `L2.leFormula`, `L2.allLtN`, `L2.exLtN`: order
  formulas and bounded number quantifiers in second-order `L₂`-formulas.
* `TauCeti.SecondOrder.BoundedFormula.leastWitness`: least-witness formula combinator on the last
  bound number variable of an `L₂`-formula.
* `TauCeti.SecondOrderArithmetic.L2.CompatibleArith`,
  `TauCeti.SecondOrderArithmetic.L2.compatibleArithOfArith`,
  `TauCeti.SecondOrderArithmetic.L2.compatibleArithOfStructure` (with
  `L2.compatibleArithOfStructure_toStructure`),
  and `TauCeti.SecondOrderArithmetic.L2.instCompatibleArithNat`: compatibility between
  `L2.Structure` and standard algebraic/order typeclasses in both directions, with the
  `ℕ`-instance scoped to `L2`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.1–I.2.2, II.1.1.
-/

public section

universe u' u'' v' v'' w

namespace TauCeti.SecondOrderArithmetic

open FirstOrder.Language

/-- Function symbols of first-order arithmetic (`0`, `1`, `+`, `·`). -/
inductive L2Func : ℕ → Type
  | zero : L2Func 0
  | one : L2Func 0
  | add : L2Func 2
  | mul : L2Func 2
  deriving DecidableEq

/-- Relation symbols of first-order arithmetic (`<`). -/
inductive L2Rel : ℕ → Type
  | lt : L2Rel 2
  deriving DecidableEq

/-- The first-order language `L₂` of arithmetic (`0, 1, +, ·, <`). -/
@[expose] def L2 : FirstOrder.Language.{0, 0} where
  Functions := L2Func
  Relations := L2Rel

instance : Fintype (Σ n, L2Func n) where
  elems := {⟨0, .zero⟩, ⟨0, .one⟩, ⟨2, .add⟩, ⟨2, .mul⟩}
  complete := by
    rintro ⟨_, f⟩
    cases f <;> simp

instance : Fintype (Σ n, L2Rel n) where
  elems := {⟨2, .lt⟩}
  complete := by
    rintro ⟨_, r⟩
    cases r
    simp

instance : Fintype L2.Symbols :=
  inferInstanceAs (Fintype ((Σ n, L2Func n) ⊕ (Σ n, L2Rel n)))

namespace L2

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- `L2` has finitely many symbols, namely 5 (`0`, `1`, `+`, `·`, `<`). -/
theorem card_symbols : Fintype.card L2.Symbols = 5 := by
  -- Expose `(Σ n, L2Func n) ⊕ (Σ n, L2Rel n)` with its sum `Fintype` instance so
  -- `Fintype.card_sum` matches directly.
  change Fintype.card ((Σ n, L2Func n) ⊕ (Σ n, L2Rel n)) = 5
  rw [Fintype.card_sum]
  decide

/-- Constant `0` as an `L2` function symbol. -/
abbrev zeroFunc : L2.Functions 0 := L2Func.zero

/-- Constant `1` as an `L2` function symbol. -/
abbrev oneFunc : L2.Functions 0 := L2Func.one

/-- Addition `+` as an `L2` function symbol. -/
abbrev addFunc : L2.Functions 2 := L2Func.add

/-- Multiplication `·` as an `L2` function symbol. -/
abbrev mulFunc : L2.Functions 2 := L2Func.mul

/-- Strict order `<` as an `L2` relation symbol. -/
abbrev ltRel : L2.Relations 2 := L2Rel.lt

instance {α : Type*} : Zero (L2.Term α) :=
  ⟨Constants.term zeroFunc⟩

instance {α : Type*} : One (L2.Term α) :=
  ⟨Constants.term oneFunc⟩

instance {α : Type*} : Add (L2.Term α) :=
  ⟨addFunc.apply₂⟩

instance {α : Type*} : Mul (L2.Term α) :=
  ⟨mulFunc.apply₂⟩

theorem term_zero_def {α : Type*} : (0 : L2.Term α) = Constants.term zeroFunc :=
  (rfl)

theorem term_one_def {α : Type*} : (1 : L2.Term α) = Constants.term oneFunc :=
  (rfl)

theorem term_add_def {α : Type*} (t₁ t₂ : L2.Term α) : t₁ + t₂ = addFunc.apply₂ t₁ t₂ :=
  (rfl)

theorem term_mul_def {α : Type*} (t₁ t₂ : L2.Term α) : t₁ * t₂ = mulFunc.apply₂ t₁ t₂ :=
  (rfl)

/-- Standard numeral `n : ℕ` as an `L2.Term`. -/
def numTerm {α : Type*} : ℕ → L2.Term α
  | 0 => 0
  | 1 => 1
  | n + 2 => numTerm (n + 1) + 1

@[simp] theorem numTerm_zero {α : Type*} : (numTerm 0 : L2.Term α) = 0 :=
  (rfl)

@[simp] theorem numTerm_one {α : Type*} : (numTerm 1 : L2.Term α) = 1 :=
  (rfl)

@[simp] theorem numTerm_add_two {α : Type*} (n : ℕ) :
    (numTerm (n + 2) : L2.Term α) = numTerm (n + 1) + 1 :=
  (rfl)

/-- Atomic order formula `t₁ < t₂` in `SecondOrder.BoundedFormula L2`. -/
def ltFormula {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  .rel ltRel ![t₁, t₂]

/-- Non-strict order formula `t₁ ≤ t₂` (`t₁ < t₂ ∨ t₁ = t₂`) in `SecondOrder.BoundedFormula L2`. -/
def leFormula {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ltFormula t₁ t₂ ⊔ (t₁ =' t₂ : SecondOrder.BoundedFormula L2 α β n s)

/-- Bounded universal number quantifier `(∀ x < t) φ` in `L2`. -/
def allLtN {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ∀ⁿ (ltFormula (&(Fin.last n)) (t.liftAt 1 n) ⟹ φ)

/-- Bounded existential number quantifier `(∃ x < t) φ` in `L2`. -/
def exLtN {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ∼(allLtN t (∼φ))

theorem ltFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s) = .rel ltRel ![t₁, t₂] :=
  (rfl)

theorem leFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s) =
      ltFormula t₁ t₂ ⊔ (t₁ =' t₂ : SecondOrder.BoundedFormula L2 α β n s) :=
  (rfl)

theorem allLtN_def {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    allLtN t φ = ∀ⁿ (ltFormula (&(Fin.last n)) (t.liftAt 1 n) ⟹ φ) :=
  (rfl)

theorem exLtN_def {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    exLtN t φ = ∼(allLtN t (∼φ)) :=
  (rfl)

/-- Free number-variable substitution commutes with `ltFormula`. -/
@[simp] theorem subst_ltFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      ltFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp only [ltFormula_def, SecondOrder.BoundedFormula.subst_rel]
  exact congrArg _ (Matrix.comp_vec2
    (fun t : L2.Term (α ⊕ Fin n) =>
      t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
    t₁ t₂)

/-- Bound number-variable substitution commutes with `ltFormula`. -/
@[simp] theorem substBoundN_ltFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t₁ t₂ : L2.Term (α ⊕ Fin m)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      ltFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp only [ltFormula_def, SecondOrder.BoundedFormula.substBoundN_rel]
  exact congrArg _ (Matrix.comp_vec2
    (fun t : L2.Term (α ⊕ Fin m) => t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) t₁ t₂)

/-- Free number-variable substitution commutes with `leFormula`. -/
@[simp] theorem subst_leFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      leFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [leFormula_def]

/-- Bound number-variable substitution commutes with `leFormula`. -/
@[simp] theorem substBoundN_leFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t₁ t₂ : L2.Term (α ⊕ Fin m)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      leFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [leFormula_def]

/-- Free number-variable substitution commutes with the bounded universal quantifier `allLtN`,
substituting into the bound term and into the body. -/
@[simp] theorem subst_allLtN {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (allLtN t φ).subst σ =
      allLtN (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (φ.subst σ) := by
  simp [allLtN_def, Term.subst_liftAt]

/-- Bound number-variable substitution commutes with the bounded universal quantifier `allLtN`,
lifting `σ` via `Term.liftSubst` into the body and substituting `σ` into the bound term. -/
@[simp] theorem substBoundN_allLtN {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t : L2.Term (α ⊕ Fin m))
    (φ : SecondOrder.BoundedFormula L2 α β (m + 1) s) :
    (allLtN t φ).substBoundN σ =
      allLtN (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBoundN (Term.liftSubst σ)) := by
  simp [allLtN_def, Term.subst_liftAt_one_self_liftSubst]

/-- Free number-variable substitution commutes with the bounded existential quantifier `exLtN`,
substituting into the bound term and into the body. -/
@[simp] theorem subst_exLtN {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (exLtN t φ).subst σ =
      exLtN (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (φ.subst σ) := by
  simp [exLtN_def]

/-- Bound number-variable substitution commutes with the bounded existential quantifier `exLtN`,
lifting `σ` via `Term.liftSubst` into the body and substituting `σ` into the bound term. -/
@[simp] theorem substBoundN_exLtN {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t : L2.Term (α ⊕ Fin m))
    (φ : SecondOrder.BoundedFormula L2 α β (m + 1) s) :
    (exLtN t φ).substBoundN σ =
      exLtN (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBoundN (Term.liftSubst σ)) := by
  simp [exLtN_def]

/-- Relabelling free variables commutes with `ltFormula`. -/
@[simp] theorem relabel_ltFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      ltFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := by
  simp only [ltFormula_def, SecondOrder.BoundedFormula.relabel_rel]
  exact congrArg _ (Matrix.comp_vec2 (fun t : L2.Term (α ⊕ Fin n) => t.relabel (Sum.map f id))
    t₁ t₂)

/-- Relabelling free variables commutes with `leFormula`. -/
@[simp] theorem relabel_leFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      leFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := by
  simp [leFormula_def]

/-- Relabelling free variables commutes with the bounded universal quantifier `allLtN`. -/
@[simp] theorem relabel_allLtN {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (allLtN t φ).relabel f g = allLtN (t.relabel (Sum.map f id)) (φ.relabel f g) := by
  simp [allLtN_def, Term.liftAt_one_self, Sum.map_comp_map]

/-- Relabelling free variables commutes with the bounded existential quantifier `exLtN`. -/
@[simp] theorem relabel_exLtN {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (exLtN t φ).relabel f g = exLtN (t.relabel (Sum.map f id)) (φ.relabel f g) := by
  simp [exLtN_def]

/-- Renaming bound set variables leaves `ltFormula` unchanged. -/
@[simp] theorem renameS_ltFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ = ltFormula t₁ t₂ := by
  simp [ltFormula_def]

/-- Renaming bound set variables leaves `leFormula` unchanged. -/
@[simp] theorem renameS_leFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ = leFormula t₁ t₂ := by
  simp [leFormula_def]

/-- Renaming bound set variables commutes with `allLtN`. -/
@[simp] theorem renameS_allLtN {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (allLtN t φ).renameS τ = allLtN t (φ.renameS τ) := by
  simp [allLtN_def]

/-- Renaming bound set variables commutes with `exLtN`. -/
@[simp] theorem renameS_exLtN {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (exLtN t φ).renameS τ = exLtN t (φ.renameS τ) := by
  simp [exLtN_def]

/-- Binding free variables commutes with `ltFormula`. -/
@[simp] theorem bindFree_ltFormula {p q n s : ℕ} (t₁ t₂ : L2.Term (Fin p ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 (Fin p) (Fin q) n s).bindFree =
      ltFormula (t₁.relabel (Sum.inr ∘ finSumFinEquiv))
        (t₂.relabel (Sum.inr ∘ finSumFinEquiv)) := by
  simp only [ltFormula_def, SecondOrder.BoundedFormula.bindFree_rel]
  exact congrArg _ (Matrix.comp_vec2
    (fun t : L2.Term (Fin p ⊕ Fin n) => t.relabel (Sum.inr ∘ finSumFinEquiv)) t₁ t₂)

/-- Binding free variables commutes with `leFormula`. -/
@[simp] theorem bindFree_leFormula {p q n s : ℕ} (t₁ t₂ : L2.Term (Fin p ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 (Fin p) (Fin q) n s).bindFree =
      leFormula (t₁.relabel (Sum.inr ∘ finSumFinEquiv))
        (t₂.relabel (Sum.inr ∘ finSumFinEquiv)) := by
  simp [leFormula_def]

/-- Binding free variables commutes with `allLtN`. -/
@[simp] theorem bindFree_allLtN {p q n s : ℕ} (t : L2.Term (Fin p ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 (Fin p) (Fin q) (n + 1) s) :
    (allLtN t φ).bindFree =
      allLtN (t.relabel (Sum.inr ∘ finSumFinEquiv)) φ.bindFree := by
  have hlast : finSumFinEquiv (Sum.inr (Fin.last n) : Fin p ⊕ Fin (n + 1)) =
      Fin.last (p + n) := Fin.ext (by simp [finSumFinEquiv_apply_right])
  simp [allLtN_def, hlast, Term.relabel_sumInr_finSumFinEquiv_liftAt_one]

/-- Binding free variables commutes with `exLtN`. -/
@[simp] theorem bindFree_exLtN {p q n s : ℕ} (t : L2.Term (Fin p ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 (Fin p) (Fin q) (n + 1) s) :
    (exLtN t φ).bindFree =
      exLtN (t.relabel (Sum.inr ∘ finSumFinEquiv)) φ.bindFree := by
  simp [exLtN_def]

/-- Zero element `0` interpreted by an `L2.Structure`. -/
def zero {N : Type w} [L2.Structure N] : N :=
  Structure.funMap (L := L2) zeroFunc Fin.elim0

/-- Unit element `1` interpreted by an `L2.Structure`. -/
def one {N : Type w} [L2.Structure N] : N :=
  Structure.funMap (L := L2) oneFunc Fin.elim0

/-- Addition `+` interpreted by an `L2.Structure`. -/
def add {N : Type w} [L2.Structure N] (x y : N) : N :=
  Structure.funMap (L := L2) addFunc ![x, y]

/-- Multiplication `·` interpreted by an `L2.Structure`. -/
def mul {N : Type w} [L2.Structure N] (x y : N) : N :=
  Structure.funMap (L := L2) mulFunc ![x, y]

/-- Strict order `<` interpreted by an `L2.Structure`. -/
def lt {N : Type w} [L2.Structure N] (x y : N) : Prop :=
  Structure.RelMap (L := L2) ltRel ![x, y]

/-- Non-strict order `x ≤ y` (`lt x y ∨ x = y`) in an `L2.Structure`. -/
def le {N : Type w} [L2.Structure N] (x y : N) : Prop :=
  lt x y ∨ x = y

theorem zero_def {N : Type w} [L2.Structure N] :
    (zero : N) = Structure.funMap (L := L2) zeroFunc Fin.elim0 :=
  (rfl)

theorem one_def {N : Type w} [L2.Structure N] :
    (one : N) = Structure.funMap (L := L2) oneFunc Fin.elim0 :=
  (rfl)

theorem add_def {N : Type w} [L2.Structure N] (x y : N) :
    add x y = Structure.funMap (L := L2) addFunc ![x, y] :=
  (rfl)

theorem mul_def {N : Type w} [L2.Structure N] (x y : N) :
    mul x y = Structure.funMap (L := L2) mulFunc ![x, y] :=
  (rfl)

theorem lt_def {N : Type w} [L2.Structure N] (x y : N) :
    lt x y ↔ Structure.RelMap (L := L2) ltRel ![x, y] :=
  (Iff.rfl)

theorem le_def {N : Type w} [L2.Structure N] (x y : N) :
    le x y ↔ lt x y ∨ x = y :=
  (Iff.rfl)

/-- `L2.le` is reflexive in every `L2.Structure`. -/
theorem le_refl {N : Type w} [L2.Structure N] (x : N) : le x x :=
  (le_def x x).mpr (.inr rfl)

/-- `L2.lt x y` implies `L2.le x y` in every `L2.Structure`. -/
theorem le_of_lt {N : Type w} [L2.Structure N] {x y : N} (h : lt x y) : le x y :=
  (le_def x y).mpr (.inl h)

/-- Standard numeral `n : ℕ` interpreted by an `L2.Structure`. -/
def numOfNat {N : Type w} [L2.Structure N] : ℕ → N
  | 0 => zero
  | 1 => one
  | n + 2 => add (numOfNat (n + 1)) one

@[simp] theorem numOfNat_zero {N : Type w} [L2.Structure N] : (numOfNat 0 : N) = zero :=
  (rfl)

@[simp] theorem numOfNat_one {N : Type w} [L2.Structure N] : (numOfNat 1 : N) = one :=
  (rfl)

@[simp] theorem numOfNat_add_two {N : Type w} [L2.Structure N] (n : ℕ) :
    (numOfNat (n + 2) : N) = add (numOfNat (n + 1)) one :=
  (rfl)

/-- A type `M` is `CompatibleArith` if its `L2.Structure M` agrees with its `Zero`, `One`,
`Add`, `Mul`, and `LT` instances (paralleling `FirstOrder.Ring.CompatibleRing`). -/
class CompatibleArith (M : Type w) [Zero M] [One M] [Add M] [Mul M] [LT M]
    extends L2.Structure M where
  /-- Constant `0` in `L2.Structure M` equals `0 : M`. -/
  funMap_zero : ∀ x : Fin 0 → M, Structure.funMap (L := L2) zeroFunc x = 0
  /-- Constant `1` in `L2.Structure M` equals `1 : M`. -/
  funMap_one : ∀ x : Fin 0 → M, Structure.funMap (L := L2) oneFunc x = 1
  /-- Addition in `L2.Structure M` equals `(+) : M → M → M`. -/
  funMap_add : ∀ x : Fin 2 → M, Structure.funMap (L := L2) addFunc x = x 0 + x 1
  /-- Multiplication in `L2.Structure M` equals `(*) : M → M → M`. -/
  funMap_mul : ∀ x : Fin 2 → M, Structure.funMap (L := L2) mulFunc x = x 0 * x 1
  /-- Strict order in `L2.Structure M` equals `(<) : M → M → Prop`. -/
  relMap_lt : ∀ x : Fin 2 → M, Structure.RelMap (L := L2) ltRel x ↔ x 0 < x 1

/-- Build a `CompatibleArith M` from existing `Zero`, `One`, `Add`, `Mul`, `LT` instances. -/
@[instance_reducible]
def compatibleArithOfArith (M : Type w) [Zero M] [One M] [Add M] [Mul M] [LT M] :
    CompatibleArith M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap
    | .lt, v => v 0 < v 1
  funMap_zero _ := rfl
  funMap_one _ := rfl
  funMap_add _ := rfl
  funMap_mul _ := rfl
  relMap_lt _ := Iff.rfl

/-- Compatibility between an `L2.Structure N` and its induced `Zero`, `One`, `Add`, `Mul`, and `LT`
operations (`L2.zero`, `L2.one`, `L2.add`, `L2.mul`, `L2.lt`). Not registered as a global instance
so it cannot create diamonds on `ℕ`; marked `@[expose, instance_reducible]` so downstream modules
can install it locally and unify it with algebraic/order structures and the ambient
`L2.Structure N`. -/
@[expose, instance_reducible]
def compatibleArithOfStructure {N : Type w} [L2.Structure N] :
    letI : Zero N := ⟨L2.zero⟩
    letI : One N := ⟨L2.one⟩
    letI : Add N := ⟨L2.add⟩
    letI : Mul N := ⟨L2.mul⟩
    letI : LT N := ⟨L2.lt⟩
    CompatibleArith N :=
  letI : Zero N := ⟨L2.zero⟩
  letI : One N := ⟨L2.one⟩
  letI : Add N := ⟨L2.add⟩
  letI : Mul N := ⟨L2.mul⟩
  letI : LT N := ⟨L2.lt⟩
  have eta (x : Fin 2 → N) : x = ![x 0, x 1] := by exact (FinVec.etaExpand_eq x).symm
  -- The fields hold by definition of the five local `L2` operation instances above.
  { toStructure := inferInstance
    funMap_zero := fun x => by rw [Subsingleton.elim x Fin.elim0]; exact L2.zero_def.symm
    funMap_one := fun x => by rw [Subsingleton.elim x Fin.elim0]; exact L2.one_def.symm
    funMap_add := fun x => by rw [eta x]; exact (L2.add_def (x 0) (x 1)).symm
    funMap_mul := fun x => by rw [eta x]; exact (L2.mul_def (x 0) (x 1)).symm
    relMap_lt := fun x => by rw [eta x]; exact (L2.lt_def (x 0) (x 1)).symm }

/-- The underlying `L2.Structure` of `compatibleArithOfStructure` is the ambient
`L2.Structure N`. -/
@[simp] theorem compatibleArithOfStructure_toStructure {N : Type w} [inst : L2.Structure N] :
    (compatibleArithOfStructure (N := N)).toStructure = inst :=
  rfl

/-- Canonical `L2.CompatibleArith ℕ` (and `L2.Structure ℕ`) for standard arithmetic on `ℕ`, scoped
to `L2` so downstream models can attach nonstandard structures on `ℕ` without diamonds. -/
scoped instance instCompatibleArithNat : CompatibleArith ℕ :=
  compatibleArithOfArith ℕ

section CompatibleArithSimp

variable {M : Type w} [Zero M] [One M] [Add M] [Mul M] [LT M] [CompatibleArith M]

@[simp] theorem zero_eq : (zero : M) = 0 :=
  CompatibleArith.funMap_zero Fin.elim0

@[simp] theorem one_eq : (one : M) = 1 :=
  CompatibleArith.funMap_one Fin.elim0

@[simp] theorem add_eq (x y : M) : add x y = x + y :=
  CompatibleArith.funMap_add ![x, y]

@[simp] theorem mul_eq (x y : M) : mul x y = x * y :=
  CompatibleArith.funMap_mul ![x, y]

@[simp] theorem lt_iff (x y : M) : lt x y ↔ x < y :=
  CompatibleArith.relMap_lt ![x, y]

end CompatibleArithSimp

/-- In a `CompatibleArith` partial order, `L2.le x y` agrees with `x ≤ y`. -/
@[simp] theorem le_iff {M : Type w} [Zero M] [One M] [Add M] [Mul M] [PartialOrder M]
    [CompatibleArith M] (x y : M) : le x y ↔ x ≤ y := by
  simp [le_def, _root_.le_iff_lt_or_eq]

/-- In a `CompatibleArith` structure with `AddMonoidWithOne`, the interpreted numeral
`numOfNat n` equals `(n : M)`. -/
@[simp] theorem numOfNat_eq {M : Type w} [AddMonoidWithOne M] [Mul M] [LT M]
    [CompatibleArith M] (n : ℕ) : (numOfNat n : M) = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n _ ih =>
    rw [numOfNat_add_two, add_eq, one_eq, ih, ← Nat.cast_succ]

section RealizeSimp

@[simp] theorem realize_zero {M : Type w} [L2.Structure M] {α : Type*} (v : α → M) :
    Term.realize (L := L2) v (0 : L2.Term α) = zero := by
  rw [term_zero_def, Term.realize_constants, zero_def, funMap_eq_coe_constants]

@[simp] theorem realize_one {M : Type w} [L2.Structure M] {α : Type*} (v : α → M) :
    Term.realize (L := L2) v (1 : L2.Term α) = one := by
  rw [term_one_def, Term.realize_constants, one_def, funMap_eq_coe_constants]

@[simp] theorem realize_add {M : Type w} [L2.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : L2.Term α) :
    Term.realize (L := L2) v (t₁ + t₂) = add (t₁.realize v) (t₂.realize v) := by
  rw [term_add_def, Term.realize_functions_apply₂, add_def]

@[simp] theorem realize_mul {M : Type w} [L2.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : L2.Term α) :
    Term.realize (L := L2) v (t₁ * t₂) = mul (t₁.realize v) (t₂.realize v) := by
  rw [term_mul_def, Term.realize_functions_apply₂, mul_def]

/-- The realization of the syntactic numeral `numTerm n` is `numOfNat n`. -/
@[simp] theorem realize_numTerm {M : Type w} [L2.Structure M] {α : Type*} (v : α → M) (n : ℕ) :
    Term.realize (L := L2) v (numTerm n : L2.Term α) = numOfNat n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n _ ih => simp [ih]

/-- `ltFormula t₁ t₂` holds iff `L2.lt` holds of the realized terms `t₁` and `t₂`. -/
@[simp] theorem realize_ltFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      lt (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [ltFormula_def, SecondOrder.BoundedFormula.realize_rel, lt_def]
  exact iff_of_eq (congrArg (Structure.RelMap (L := L2) ltRel)
    (Matrix.comp_vec2 (Term.realize (Sum.elim v xs)) t₁ t₂))

/-- `leFormula t₁ t₂` holds iff `L2.le` holds of the realized terms `t₁` and `t₂`. -/
@[simp] theorem realize_leFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      le (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [leFormula_def, SecondOrder.BoundedFormula.realize_sup, realize_ltFormula,
    SecondOrder.BoundedFormula.realize_equal, le_def]

/-- The bounded universal quantifier `allLtN t φ` holds iff `φ` holds at every `x` with
`L2.lt x (t.realize (Sum.elim v xs))`. -/
@[simp] theorem realize_allLtN {α : Type u'} {β : Type v'} {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (allLtN t φ).Realize M v xs V Xs ↔
      ∀ x : N, lt x (t.realize (Sum.elim v xs)) → φ.Realize M v (Fin.snoc xs x) V Xs := by
  rw [allLtN_def, SecondOrder.BoundedFormula.realize_allN]
  simp

/-- The bounded existential quantifier `exLtN t φ` holds iff `φ` holds at some `x` with
`L2.lt x (t.realize (Sum.elim v xs))`. -/
@[simp] theorem realize_exLtN {α : Type u'} {β : Type v'} {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (exLtN t φ).Realize M v xs V Xs ↔
      ∃ x : N, lt x (t.realize (Sum.elim v xs)) ∧ φ.Realize M v (Fin.snoc xs x) V Xs := by
  rw [exLtN_def, SecondOrder.BoundedFormula.realize_not, realize_allLtN]
  simp

end RealizeSimp

end L2

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.BoundedFormula

open TauCeti.SecondOrderArithmetic FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

section LeastWitness

variable {α : Type u'} {β : Type v'}

/-- Formula stating that the last bound number variable is the least witness to `φ` (holding all
other variables fixed). -/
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

/-- Binding free variables commutes with `leastWitness`. -/
@[simp] theorem bindFree_leastWitness {p q n s : ℕ}
    (φ : BoundedFormula L2 (Fin p) (Fin q) (n + 1) s) :
    φ.leastWitness.bindFree = φ.bindFree.leastWitness := by
  have hlast : finSumFinEquiv (Sum.inr (Fin.last n) : Fin p ⊕ Fin (n + 1)) =
      Fin.last (p + n) := Fin.ext (by simp [finSumFinEquiv_apply_right])
  have hterm {k : ℕ} (r : Fin (k + 1)) (t : L2.Term (Fin p ⊕ Fin k)) :
      (t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i => &(r.succAbove i))).relabel
          (Sum.inr ∘ finSumFinEquiv : Fin p ⊕ Fin (k + 1) → Empty ⊕ Fin (p + (k + 1))) =
        (t.relabel (Sum.inr ∘ finSumFinEquiv : Fin p ⊕ Fin k → Empty ⊕ Fin (p + k))).subst
          (Sum.elim (Term.var ∘ Sum.inl) fun i => &((Fin.natAdd p r).succAbove i)) := by
    rw [Term.relabel_subst, Term.subst_relabel]; congr 1; funext x
    rcases x with j | i <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.natAdd_succAbove_castAdd, Fin.natAdd_succAbove_natAdd]
  have hlift {k : ℕ} {γ : Type} (r : Fin (k + 1)) :
      (Term.liftSubst (L := L2) (α := γ) fun i : Fin k => &(r.succAbove i)) =
        fun i => &(r.castSucc.succAbove i) := by
    funext i; induction i using Fin.lastCases with
    | last => simp [Fin.succAbove_castSucc_of_le r (Fin.last k) (Fin.le_last r)]
    | cast j => simp [Fin.castSucc_succAbove_castSucc]
  have hinsert {m t : ℕ} (r : Fin (m + 1)) (ψ : BoundedFormula L2 (Fin p) (Fin q) m t) :
      (ψ.insertN r).bindFree = ψ.bindFree.insertN (Fin.natAdd (m := m + 1) p r) := by
    revert r; induction ψ with
    | falsum => intro _; simp [insertN_def]
    | equal => intro r; simp only [insertN_def, substBoundN_equal, bindFree_equal]; exact
        congrArg₂ _ (hterm r _) (hterm r _)
    | rel => intro r; simp only [insertN_def, substBoundN_rel, bindFree_rel]; exact
        congrArg _ (funext fun i => hterm r _)
    | mem => intro r; simp only [insertN_def, substBoundN_mem, bindFree_mem]; exact
        congrArg (BoundedFormula.mem · _) (hterm r _)
    | imp _ _ ih₁ ih₂ => intro r; rw [insertN_def, substBoundN_imp, bindFree_imp, ← insertN_def,
        ← insertN_def, ih₁ r, ih₂ r, bindFree_imp, insertN_def, insertN_def, insertN_def,
        substBoundN_imp]
    | allN _ ih =>
      intro r
      have hc : Fin.natAdd (m := _ + 2) p r.castSucc = (Fin.natAdd (m := _ + 1) p r).castSucc :=
        Fin.ext rfl
      rw [insertN_def, substBoundN_allN, bindFree_allN, hlift, ← insertN_def, ih r.castSucc,
        hc, bindFree_allN, insertN_def, insertN_def, substBoundN_allN, hlift]; rfl
    | allS _ ih => intro r; rw [insertN_def, substBoundN_allS, bindFree_allS, ← insertN_def, ih r,
        bindFree_allS, insertN_def, insertN_def, substBoundN_allS]
  have hnat : Fin.natAdd (m := n + 2) p (Fin.last n).castSucc = (Fin.last (p + n)).castSucc :=
    Fin.ext (by simp)
  rw [leastWitness_def, leastWitness_def, bindFree_inf, L2.bindFree_allLtN, bindFree_not,
    hinsert, hnat]
  change φ.bindFree ⊓ L2.allLtN (&(finSumFinEquiv (Sum.inr (Fin.last n) :
      Fin p ⊕ Fin (n + 1)))) _ = _
  rw [hlast]; rfl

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

end TauCeti.SecondOrder.BoundedFormula
