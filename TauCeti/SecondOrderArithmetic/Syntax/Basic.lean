/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Term.Substitution
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Monadic second-order syntax over first-order languages

This file defines monadic second-order bounded formulas over an arbitrary first-order language `L`,
reusing Mathlib's `FirstOrder.Language.Term` for number terms and extending `L` with atomic
membership `t ∈ X` and universal set quantification `∀ˢ φ` alongside equality, `⊥`, implication,
and universal number quantification `∀ⁿ φ`.

## Main definitions

* `TauCeti.SecondOrder.BoundedFormula`: monadic second-order bounded formulas with free number
  variables in `α`, free set variables in `β`, `n` bound number variables, and `s` bound set
  variables.
* `TauCeti.SecondOrder.Formula`, `TauCeti.SecondOrder.BareFormula`, and
  `TauCeti.SecondOrder.Sentence`: parameter-only, parameter-free, and closed formula
  specializations.
* `TauCeti.SecondOrder.Theory`: sets of second-order sentences.
* `TauCeti.SecondOrder.BoundedFormula.relabel`, `subst`, `substBoundN`, `substLast`,
  `substLastShift`, `liftN`, `insertN`, `renameS`, `liftS`, `allsN`, `allsS`, `alls`, `exsN`,
  `exsS`, and `exs`: variable-management combinators and quantifier closures.
* `TauCeti.SecondOrder.BoundedFormula.wrapQ` and `peelMatch`: polarity-indexed unbounded number
  quantifier wrapper and size-decreasing quantifier matcher.
* `TauCeti.SecondOrder.BoundedFormula.IsSetQF`: language-polymorphic predicate for formulas
  containing no set quantifiers (allowing free and bound set variables).
* `FirstOrder.Language.BoundedFormula.toSecondOrder` and `FirstOrder.Language.Theory.toSecondOrder`:
  canonical embeddings of first-order syntax into second-order syntax.
* `FirstOrder.Language.LHom.onSecondOrderBoundedFormula` and
  `FirstOrder.Language.LHom.onSecondOrderTheory`: functorial actions of first-order language
  homomorphisms on second-order formulas and theories.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §I.2.1.
-/

public section

universe u v u' v' u'' v''

namespace TauCeti.SecondOrder

open FirstOrder.Language
open scoped FirstOrder

/-- Monadic second-order bounded formulas over a first-order language `L`, with free number
variables in `α`, free set variables in `β`, `n` bound number variables (`Fin n`), and `s` bound
set variables (`Fin s`), paralleling `FirstOrder.Language.BoundedFormula`. Quantifier constructors
append the newly bound variable at `Fin.last`. -/
inductive BoundedFormula (L : FirstOrder.Language.{u, v}) (α : Type u') (β : Type v') :
    ℕ → ℕ → Type max u v u' v'
  /-- Falsity `⊥`. -/
  | falsum {n s : ℕ} : BoundedFormula L α β n s
  /-- Equality `t₁ =' t₂` between two number terms. -/
  | equal {n s : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : BoundedFormula L α β n s
  /-- Atomic relation `R ts`. -/
  | rel {n s l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      BoundedFormula L α β n s
  /-- Membership `t ∈ X` of a number term in a free (`.inl`) or bound (`.inr`) set variable. -/
  | mem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) : BoundedFormula L α β n s
  /-- Material implication `φ ⟹ ψ`. -/
  | imp {n s : ℕ} (φ ψ : BoundedFormula L α β n s) : BoundedFormula L α β n s
  /-- Universal quantification `∀ⁿ φ` over first-order number elements. -/
  | allN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) : BoundedFormula L α β n s
  /-- Universal quantification `∀ˢ φ` over second-order set elements. -/
  | allS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) : BoundedFormula L α β n s

/-- `Formula L α β` has free variables in `α` and `β` and no bound variables in scope. -/
abbrev Formula (L : FirstOrder.Language.{u, v}) (α : Type u') (β : Type v') :
    Type max u v u' v' :=
  BoundedFormula L α β 0 0

/-- Bare de Bruijn bounded formulas with no free variables, `n` bound number variables, and `s`
bound set variables. -/
abbrev BareFormula (L : FirstOrder.Language.{u, v}) (n s : ℕ) : Type max u v :=
  BoundedFormula L Empty Empty n s

/-- Closed second-order sentences over `L`. -/
abbrev Sentence (L : FirstOrder.Language.{u, v}) : Type max u v :=
  Formula L Empty Empty

/-- A second-order theory is a set of sentences. -/
abbrev Theory (L : FirstOrder.Language.{u, v}) : Type max u v :=
  Set (Sentence L)

/-- Negation `∼φ` as `φ ⟹ ⊥`. -/
@[expose, match_pattern]
protected def BoundedFormula.not {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {n s : ℕ} (φ : BoundedFormula L α β n s) : BoundedFormula L α β n s :=
  .imp φ .falsum

/-- Existential number quantifier `∃ⁿ φ` as `∼∀ⁿ ∼φ`. -/
@[expose, match_pattern]
protected def BoundedFormula.exN {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) : BoundedFormula L α β n s :=
  φ.not.allN.not

/-- Existential set quantifier `∃ˢ φ` as `∼∀ˢ ∼φ`. -/
@[expose, match_pattern]
protected def BoundedFormula.exS {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) : BoundedFormula L α β n s :=
  φ.not.allS.not

instance {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'} {n s : ℕ} :
    Inhabited (BoundedFormula L α β n s) :=
  ⟨.falsum⟩

instance {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'} {n s : ℕ} :
    Bot (BoundedFormula L α β n s) :=
  ⟨.falsum⟩

instance {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'} {n s : ℕ} :
    Top (BoundedFormula L α β n s) :=
  ⟨BoundedFormula.not ⊥⟩

instance {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'} {n s : ℕ} :
    Min (BoundedFormula L α β n s) :=
  ⟨fun φ ψ => (φ.imp ψ.not).not⟩

instance {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'} {n s : ℕ} :
    Max (BoundedFormula L α β n s) :=
  ⟨fun φ ψ => φ.not.imp ψ⟩

/-- Biconditional `φ ⇔ ψ`. -/
protected def BoundedFormula.iff {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {n s : ℕ} (φ ψ : BoundedFormula L α β n s) : BoundedFormula L α β n s :=
  φ.imp ψ ⊓ ψ.imp φ

@[inherit_doc] scoped infixl:88 " =' " =>
  TauCeti.SecondOrder.BoundedFormula.equal
@[inherit_doc] scoped infixr:62 " ⟹ " =>
  TauCeti.SecondOrder.BoundedFormula.imp
@[inherit_doc] scoped infixl:61 " ⇔ " =>
  TauCeti.SecondOrder.BoundedFormula.iff
@[inherit_doc] scoped prefix:arg "∼" =>
  TauCeti.SecondOrder.BoundedFormula.not
@[inherit_doc] scoped prefix:110 "∀ⁿ " =>
  TauCeti.SecondOrder.BoundedFormula.allN
@[inherit_doc] scoped prefix:110 "∃ⁿ " =>
  TauCeti.SecondOrder.BoundedFormula.exN
@[inherit_doc] scoped prefix:110 "∀ˢ " =>
  TauCeti.SecondOrder.BoundedFormula.allS
@[inherit_doc] scoped prefix:110 "∃ˢ " =>
  TauCeti.SecondOrder.BoundedFormula.exS

namespace BoundedFormula

variable {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
  {α' : Type u''} {β' : Type v''}

/-- Membership `t ∈ X` for a bound set variable `X : Fin s`. -/
def bdMem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : Fin s) : BoundedFormula L α β n s :=
  .mem t (.inr X)

/-- `⊥` on second-order bounded formulas is `BoundedFormula.falsum`. -/
theorem bot_def {n s : ℕ} : (⊥ : BoundedFormula L α β n s) = .falsum :=
  (rfl)

/-- `∼φ` is `φ ⟹ ⊥`. -/
theorem not_def {n s : ℕ} (φ : BoundedFormula L α β n s) : ∼φ = φ.imp ⊥ :=
  (rfl)

/-- `∃ⁿ φ` is `∼∀ⁿ ∼φ`. -/
theorem exN_def {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) : ∃ⁿ φ = ∼(∀ⁿ (∼φ)) :=
  (rfl)

/-- `∃ⁿ φ` expanded directly to constructors `.imp (.allN (.imp φ .falsum)) .falsum`. -/
theorem exN_eq_imp_allN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (∃ⁿ φ) = .imp (.allN (.imp φ .falsum)) .falsum :=
  (rfl)

/-- Existential number quantification `BoundedFormula.exN` is injective. -/
theorem exN_injective {n s : ℕ} :
    Function.Injective (BoundedFormula.exN :
      BoundedFormula L α β (n + 1) s → BoundedFormula L α β n s) := by
  intro φ ψ h
  simp only [exN_def, not_def, imp.injEq, allN.injEq, and_true] at h
  exact h

/-- `φ` is strictly smaller than `∃ⁿ φ` under `sizeOf`. -/
theorem sizeOf_lt_sizeOf_exN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    sizeOf φ < sizeOf (∃ⁿ φ) := by
  simp [exN_eq_imp_allN]
  omega

/-- `φ` is strictly smaller than `∀ⁿ φ` under `sizeOf`. -/
theorem sizeOf_lt_sizeOf_allN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    sizeOf φ < sizeOf (∀ⁿ φ) := by
  simp
  omega

/-- Polarity-indexed unbounded number quantifier wrapper: `∃ⁿ φ` when `isEx = true` and `∀ⁿ φ`
when `isEx = false`. -/
def wrapQ (isEx : Bool) {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    BoundedFormula L α β n s :=
  if isEx then ∃ⁿ φ else ∀ⁿ φ

/-- `wrapQ true` is existential number quantification `∃ⁿ`. -/
@[simp] theorem wrapQ_true {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    wrapQ true φ = ∃ⁿ φ := by
  simp [wrapQ]

/-- `wrapQ false` is universal number quantification `∀ⁿ`. -/
@[simp] theorem wrapQ_false {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    wrapQ false φ = ∀ⁿ φ := by
  simp [wrapQ]

/-- Wrapping a formula with `wrapQ` strictly increases its syntactic size. -/
theorem sizeOf_lt_sizeOf_wrapQ (isEx : Bool) {n s : ℕ}
    (φ : BoundedFormula L α β (n + 1) s) :
    sizeOf φ < sizeOf (wrapQ isEx φ) := by
  cases isEx
  · exact sizeOf_lt_sizeOf_allN φ
  · exact sizeOf_lt_sizeOf_exN φ

/-- Pattern-match on a leading unbounded number quantifier of polarity `isEx` (`∃ⁿ` for
`isEx = true`, `∀ⁿ` for `isEx = false`), passing the stripped body together with a
`sizeOf` decrease proof to `f`, or returning `base` otherwise. -/
def peelMatch {γ : Sort*} (isEx : Bool) {n s : ℕ}
    (χ : BoundedFormula L α β n s)
    (f : (θ : BoundedFormula L α β (n + 1) s) → sizeOf θ < sizeOf χ → γ) (base : γ) : γ :=
  if isEx then
    match χ with
    | .imp (.allN (.imp θ .falsum)) .falsum => f θ (by simp; omega)
    | _ => base
  else
    match χ with
    | .allN θ => f θ (by simp; omega)
    | _ => base

/-- On `∃ⁿ θ`, `peelMatch true` invokes the continuation on `θ`. -/
@[simp] theorem peelMatch_true_exN {γ : Sort*} {n s : ℕ}
    (θ : BoundedFormula L α β (n + 1) s)
    (f : (θ' : BoundedFormula L α β (n + 1) s) → sizeOf θ' < sizeOf (∃ⁿ θ) → γ)
    (base : γ) :
    peelMatch true (∃ⁿ θ) f base = f θ (sizeOf_lt_sizeOf_exN θ) := by
  rfl

/-- On `∀ⁿ θ`, `peelMatch false` invokes the continuation on `θ`. -/
@[simp] theorem peelMatch_false_allN {γ : Sort*} {n s : ℕ}
    (θ : BoundedFormula L α β (n + 1) s)
    (f : (θ' : BoundedFormula L α β (n + 1) s) → sizeOf θ' < sizeOf (∀ⁿ θ) → γ)
    (base : γ) :
    peelMatch false (∀ⁿ θ) f base = f θ (sizeOf_lt_sizeOf_allN θ) := by
  rfl

/-- On `wrapQ isEx θ`, `peelMatch isEx` invokes the continuation on `θ`. -/
@[simp] theorem peelMatch_wrapQ {γ : Sort*} (isEx : Bool) {n s : ℕ}
    (θ : BoundedFormula L α β (n + 1) s)
    (f : (θ' : BoundedFormula L α β (n + 1) s) → sizeOf θ' < sizeOf (wrapQ isEx θ) → γ)
    (base : γ) :
    peelMatch isEx (wrapQ isEx θ) f base = f θ (sizeOf_lt_sizeOf_wrapQ isEx θ) := by
  cases isEx
  · exact peelMatch_false_allN θ f base
  · exact peelMatch_true_exN θ f base

/-- On a formula not of the form `wrapQ isEx θ`, `peelMatch isEx` returns `base`. -/
theorem peelMatch_of_ne_wrapQ {γ : Sort*} (isEx : Bool) {n s : ℕ}
    (χ : BoundedFormula L α β n s)
    (f : (θ : BoundedFormula L α β (n + 1) s) → sizeOf θ < sizeOf χ → γ) (base : γ)
    (hne : ∀ θ, χ ≠ wrapQ isEx θ) :
    peelMatch isEx χ f base = base := by
  cases isEx <;> simp [peelMatch] <;> split
  · simp at hne
  · rfl
  · simp [exN_eq_imp_allN] at hne
  · rfl

/-- `∃ˢ φ` is `∼∀ˢ ∼φ`. -/
theorem exS_def {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) : ∃ˢ φ = ∼(∀ˢ (∼φ)) :=
  (rfl)

/-- `⊤` on second-order bounded formulas is `∼⊥`. -/
theorem top_def {n s : ℕ} : (⊤ : BoundedFormula L α β n s) = (∼(⊥ : BoundedFormula L α β n s)) :=
  (rfl)

/-- `φ ⊓ ψ` is `∼(φ ⟹ ∼ψ)`. -/
theorem inf_def {n s : ℕ} (φ ψ : BoundedFormula L α β n s) : φ ⊓ ψ = ∼(φ.imp (∼ψ)) :=
  (rfl)

/-- `φ ⊔ ψ` is `∼φ ⟹ ψ`. -/
theorem sup_def {n s : ℕ} (φ ψ : BoundedFormula L α β n s) : φ ⊔ ψ = (∼φ).imp ψ :=
  (rfl)

/-- `φ ⇔ ψ` is `(φ ⟹ ψ) ⊓ (ψ ⟹ φ)`. -/
theorem iff_def {n s : ℕ} (φ ψ : BoundedFormula L α β n s) : φ ⇔ ψ = (φ.imp ψ) ⊓ (ψ.imp φ) :=
  (rfl)

/-- `bdMem t X` is `.mem t (.inr X)`. -/
theorem bdMem_def {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    (bdMem t X : BoundedFormula L α β n s) = .mem t (.inr X) :=
  (rfl)

/-- Relabel free number variables along `f : α → α'` and free set variables along `g : β → β'`. -/
def relabel (f : α → α') (g : β → β') :
    {n s : ℕ} → BoundedFormula L α β n s → BoundedFormula L α' β' n s
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id))
  | _, _, .rel R ts => .rel R fun i => (ts i).relabel (Sum.map f id)
  | _, _, .mem t X => .mem (t.relabel (Sum.map f id)) (Sum.map g id X)
  | _, _, .imp φ ψ => .imp (φ.relabel f g) (ψ.relabel f g)
  | _, _, .allN φ => .allN (φ.relabel f g)
  | _, _, .allS φ => .allS (φ.relabel f g)

section RelabelSimp

variable (f : α → α') (g : β → β')

@[simp] theorem relabel_falsum {n s : ℕ} :
    (.falsum : BoundedFormula L α β n s).relabel f g = .falsum := (rfl)

@[simp] theorem relabel_bot {n s : ℕ} :
    (⊥ : BoundedFormula L α β n s).relabel f g = ⊥ := (rfl)

@[simp] theorem relabel_equal {n s : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (.equal t₁ t₂ : BoundedFormula L α β n s).relabel f g =
      .equal (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := (rfl)

@[simp] theorem relabel_rel {n s l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (.rel R ts : BoundedFormula L α β n s).relabel f g =
      .rel R fun i => (ts i).relabel (Sum.map f id) := (rfl)

@[simp] theorem relabel_mem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (.mem t X : BoundedFormula L α β n s).relabel f g =
      .mem (t.relabel (Sum.map f id)) (Sum.map g id X) := (rfl)

@[simp] theorem relabel_bdMem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    (bdMem t X : BoundedFormula L α β n s).relabel f g =
      bdMem (t.relabel (Sum.map f id)) X := (rfl)

@[simp] theorem relabel_imp {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⟹ ψ).relabel f g = φ.relabel f g ⟹ ψ.relabel f g := (rfl)

@[simp] theorem relabel_allN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (∀ⁿ φ).relabel f g = ∀ⁿ (φ.relabel f g) := (rfl)

@[simp] theorem relabel_allS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    (∀ˢ φ).relabel f g = ∀ˢ (φ.relabel f g) := (rfl)

@[simp] theorem relabel_not {n s : ℕ} (φ : BoundedFormula L α β n s) :
    (∼φ).relabel f g = ∼(φ.relabel f g) := (rfl)

@[simp] theorem relabel_top {n s : ℕ} :
    (⊤ : BoundedFormula L α β n s).relabel f g = ⊤ := (rfl)

@[simp] theorem relabel_inf {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⊓ ψ).relabel f g = φ.relabel f g ⊓ ψ.relabel f g := (rfl)

@[simp] theorem relabel_sup {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⊔ ψ).relabel f g = φ.relabel f g ⊔ ψ.relabel f g := (rfl)

@[simp] theorem relabel_iff {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⇔ ψ).relabel f g = (φ.relabel f g ⇔ ψ.relabel f g) := (rfl)

@[simp] theorem relabel_exN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (∃ⁿ φ).relabel f g = ∃ⁿ (φ.relabel f g) := (rfl)

@[simp] theorem relabel_exS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    (∃ˢ φ).relabel f g = ∃ˢ (φ.relabel f g) := (rfl)

@[simp] theorem relabel_id {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.relabel id id = φ := by
  induction φ with
  | falsum => rfl
  | equal => simp [Sum.map_id_id]
  | rel => simp [Sum.map_id_id]
  | mem => simp [Sum.map_id_id]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

/-- Relabelling first by `f, g` and then by `f', g'` agrees with relabelling by the composites
`f' ∘ f` and `g' ∘ g`. -/
theorem relabel_comp {α'' : Type*} {β'' : Type*} (f' : α' → α'') (g' : β' → β'')
    {n s : ℕ} (φ : BoundedFormula L α β n s) :
    (φ.relabel f g).relabel f' g' = φ.relabel (f' ∘ f) (g' ∘ g) := by
  induction φ with
  | falsum => rfl
  | equal => simp [Sum.map_comp_map]
  | rel => simp [Sum.map_comp_map]
  | mem => simp [Sum.map_comp_map]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

end RelabelSimp

/-- Substitute free number variables along `σ : α → L.Term α'`, leaving bound variables and free
set variables unchanged. -/
def subst (σ : α → L.Term α') :
    {n s : ℕ} → BoundedFormula L α β n s → BoundedFormula L α' β n s
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ =>
    .equal (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
      (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
  | _, _, .rel R ts =>
    .rel R fun i => (ts i).subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))
  | _, _, .mem t X =>
    .mem (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) X
  | _, _, .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | _, _, .allN φ => .allN (φ.subst σ)
  | _, _, .allS φ => .allS (φ.subst σ)

section SubstSimp

variable (σ : α → L.Term α')

@[simp] theorem subst_falsum {n s : ℕ} :
    (.falsum : BoundedFormula L α β n s).subst σ = .falsum := (rfl)

@[simp] theorem subst_bot {n s : ℕ} :
    (⊥ : BoundedFormula L α β n s).subst σ = ⊥ := (rfl)

@[simp] theorem subst_equal {n s : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (.equal t₁ t₂ : BoundedFormula L α β n s).subst σ =
      .equal (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := (rfl)

@[simp] theorem subst_rel {n s l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (.rel R ts : BoundedFormula L α β n s).subst σ =
      .rel R fun i => (ts i).subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) :=
  (rfl)

@[simp] theorem subst_mem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (.mem t X : BoundedFormula L α β n s).subst σ =
      .mem (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) X := (rfl)

@[simp] theorem subst_bdMem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    (bdMem t X : BoundedFormula L α β n s).subst σ =
      bdMem (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) X := (rfl)

@[simp] theorem subst_imp {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⟹ ψ).subst σ = φ.subst σ ⟹ ψ.subst σ := (rfl)

@[simp] theorem subst_allN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (∀ⁿ φ).subst σ = ∀ⁿ (φ.subst σ) := (rfl)

@[simp] theorem subst_allS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    (∀ˢ φ).subst σ = ∀ˢ (φ.subst σ) := (rfl)

@[simp] theorem subst_not {n s : ℕ} (φ : BoundedFormula L α β n s) :
    (∼φ).subst σ = ∼(φ.subst σ) := (rfl)

@[simp] theorem subst_top {n s : ℕ} :
    (⊤ : BoundedFormula L α β n s).subst σ = ⊤ := (rfl)

@[simp] theorem subst_inf {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⊓ ψ).subst σ = φ.subst σ ⊓ ψ.subst σ := (rfl)

@[simp] theorem subst_sup {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⊔ ψ).subst σ = φ.subst σ ⊔ ψ.subst σ := (rfl)

@[simp] theorem subst_iff {n s : ℕ} (φ ψ : BoundedFormula L α β n s) :
    (φ ⇔ ψ).subst σ = (φ.subst σ ⇔ ψ.subst σ) := (rfl)

@[simp] theorem subst_exN {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    (∃ⁿ φ).subst σ = ∃ⁿ (φ.subst σ) := (rfl)

@[simp] theorem subst_exS {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    (∃ˢ φ).subst σ = ∃ˢ (φ.subst σ) := (rfl)

@[simp] theorem subst_var {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.subst Term.var = φ := by
  have hvar {m : ℕ} :
      Sum.elim (Term.relabel Sum.inl ∘ (Term.var : α → L.Term α)) (Term.var ∘ Sum.inr) =
        (Term.var : α ⊕ Fin m → L.Term (α ⊕ Fin m)) :=
    Sum.elim_comp_inl_inr Term.var
  induction φ with
  | falsum => rfl
  | equal => simp [hvar]
  | rel => simp [hvar]
  | mem => simp [hvar]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

end SubstSimp

/-- Simultaneous substitution on bound number variables via `FirstOrder.Language.Term.subst`. -/
def substBoundN {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n)) :
    BoundedFormula L α β m s → BoundedFormula L α β n s
  | .falsum => .falsum
  | .equal t₁ t₂ =>
    .equal (t₁.subst (Sum.elim (.var ∘ .inl) σ)) (t₂.subst (Sum.elim (.var ∘ .inl) σ))
  | .rel R ts => .rel R fun i => (ts i).subst (Sum.elim (.var ∘ .inl) σ)
  | .mem t X => .mem (t.subst (Sum.elim (.var ∘ .inl) σ)) X
  | .imp φ ψ => .imp (φ.substBoundN σ) (ψ.substBoundN σ)
  | .allN φ => .allN (φ.substBoundN (Term.liftSubst σ))
  | .allS φ => .allS (φ.substBoundN σ)

section SubstBoundNSimp

@[simp] theorem substBoundN_falsum {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n)) :
    (.falsum : BoundedFormula L α β m s).substBoundN σ = .falsum := (rfl)

@[simp] theorem substBoundN_bot {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n)) :
    (⊥ : BoundedFormula L α β m s).substBoundN σ = ⊥ := (rfl)

@[simp] theorem substBoundN_equal {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (t₁ t₂ : L.Term (α ⊕ Fin m)) :
    (.equal t₁ t₂ : BoundedFormula L α β m s).substBoundN σ =
      .equal (t₁.subst (Sum.elim (.var ∘ .inl) σ)) (t₂.subst (Sum.elim (.var ∘ .inl) σ)) := (rfl)

@[simp] theorem substBoundN_rel {m n s l : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin m)) :
    (.rel R ts : BoundedFormula L α β m s).substBoundN σ =
      .rel R fun i => (ts i).subst (Sum.elim (.var ∘ .inl) σ) := (rfl)

@[simp] theorem substBoundN_mem {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (t : L.Term (α ⊕ Fin m)) (X : β ⊕ Fin s) :
    (.mem t X : BoundedFormula L α β m s).substBoundN σ =
      .mem (t.subst (Sum.elim (.var ∘ .inl) σ)) X := (rfl)

@[simp] theorem substBoundN_bdMem {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (t : L.Term (α ⊕ Fin m)) (X : Fin s) :
    (bdMem t X : BoundedFormula L α β m s).substBoundN σ =
      bdMem (t.subst (Sum.elim (.var ∘ .inl) σ)) X := (rfl)

@[simp] theorem substBoundN_imp {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ ψ : BoundedFormula L α β m s) :
    (φ ⟹ ψ).substBoundN σ = φ.substBoundN σ ⟹ ψ.substBoundN σ := (rfl)

@[simp] theorem substBoundN_allN {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ : BoundedFormula L α β (m + 1) s) :
    (∀ⁿ φ).substBoundN σ = ∀ⁿ (φ.substBoundN (Term.liftSubst σ)) := (rfl)

@[simp] theorem substBoundN_allS {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ : BoundedFormula L α β m (s + 1)) :
    (∀ˢ φ).substBoundN σ = ∀ˢ (φ.substBoundN σ) := (rfl)

@[simp] theorem substBoundN_not {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ : BoundedFormula L α β m s) :
    (∼φ).substBoundN σ = ∼(φ.substBoundN σ) := (rfl)

@[simp] theorem substBoundN_top {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n)) :
    (⊤ : BoundedFormula L α β m s).substBoundN σ = ⊤ := (rfl)

@[simp] theorem substBoundN_inf {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ ψ : BoundedFormula L α β m s) :
    (φ ⊓ ψ).substBoundN σ = φ.substBoundN σ ⊓ ψ.substBoundN σ := (rfl)

@[simp] theorem substBoundN_sup {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ ψ : BoundedFormula L α β m s) :
    (φ ⊔ ψ).substBoundN σ = φ.substBoundN σ ⊔ ψ.substBoundN σ := (rfl)

@[simp] theorem substBoundN_iff {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ ψ : BoundedFormula L α β m s) :
    (φ ⇔ ψ).substBoundN σ = (φ.substBoundN σ ⇔ ψ.substBoundN σ) := (rfl)

@[simp] theorem substBoundN_exN {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ : BoundedFormula L α β (m + 1) s) :
    (∃ⁿ φ).substBoundN σ = ∃ⁿ (φ.substBoundN (Term.liftSubst σ)) := (rfl)

@[simp] theorem substBoundN_exS {m n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ : BoundedFormula L α β m (s + 1)) :
    (∃ˢ φ).substBoundN σ = ∃ˢ (φ.substBoundN σ) := (rfl)

@[simp] theorem substBoundN_var {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.substBoundN (fun i : Fin n => Term.var (Sum.inr i)) = φ := by
  have hvar {m : ℕ} :
      Sum.elim (Term.var ∘ Sum.inl)
          (fun i : Fin m => (Term.var (Sum.inr i) : L.Term (α ⊕ Fin m))) = Term.var :=
    Sum.elim_comp_inl_inr Term.var
  induction φ with
  | falsum => rfl
  | equal => simp [hvar]
  | rel => simp [hvar]
  | mem => simp [hvar]
  | imp _ _ ih₁ ih₂ => rw [substBoundN_imp, ih₁, ih₂]
  | allN _ ih => rw [substBoundN_allN, Term.liftSubst_var, ih]
  | allS _ ih => rw [substBoundN_allS, ih]

/-- Two successive bound number-variable substitutions compose into a single substitution. -/
theorem substBoundN_substBoundN {m k n s : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    (τ : Fin k → L.Term (α ⊕ Fin n)) (φ : BoundedFormula L α β m s) :
    (φ.substBoundN σ).substBoundN τ =
      φ.substBoundN fun i => (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ) := by
  have hcomp {m k n : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (τ : Fin k → L.Term (α ⊕ Fin n)) :
      (fun x => (Sum.elim (Term.var ∘ Sum.inl) σ x).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) =
        Sum.elim (Term.var ∘ Sum.inl) fun i => (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ) := by
    funext x; cases x <;> rfl
  have hlift {m k n : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (τ : Fin k → L.Term (α ⊕ Fin n)) :
      (fun i => (Term.liftSubst σ i).subst (Sum.elim (Term.var ∘ Sum.inl) (Term.liftSubst τ))) =
        Term.liftSubst fun i => (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      simpa only [Term.liftSubst_castSucc, ← Term.liftAt_one_self] using
        Term.subst_liftAt_one_self_liftSubst τ (σ i)
  induction φ generalizing k n with
  | falsum => rfl
  | equal => simp [hcomp]
  | rel => simp [hcomp]
  | mem => simp [hcomp]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp only [substBoundN_allN, ih, hlift]
  | allS _ ih => simp [ih]

/-- Free number-variable substitution commutes with bound number-variable substitution,
substituting `σ` inside the bound-substitution terms. -/
theorem subst_substBoundN {m n s : ℕ} (σ : α → L.Term α')
    (τ : Fin m → L.Term (α ⊕ Fin n)) (φ : BoundedFormula L α β m s) :
    (φ.substBoundN τ).subst σ =
      (φ.subst σ).substBoundN fun i =>
        (τ i).subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) := by
  have hterm {m n : ℕ} (τ : Fin m → L.Term (α ⊕ Fin n)) :
      (fun x => (Sum.elim (Term.var ∘ Sum.inl) τ x).subst
          (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) =
        fun x => (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr) x).subst
          (Sum.elim (Term.var ∘ Sum.inl) fun i =>
            (τ i).subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
    funext x
    rcases x with a | i
    · simp [Term.relabel_eq_subst, Function.comp_def]
    · simp
  have hlift {m n : ℕ} (τ : Fin m → L.Term (α ⊕ Fin n)) :
      (fun i => (Term.liftSubst τ i).subst
          (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) =
        Term.liftSubst fun i =>
          (τ i).subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      simpa only [Term.liftSubst_castSucc] using
        (Term.relabel_sumMap_subst σ Fin.castSucc (τ i)).symm
  induction φ generalizing n with
  | falsum => rfl
  | equal => simp [hterm]
  | rel => simp [hterm]
  | mem => simp [hterm]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp only [substBoundN_allN, subst_allN, ih, hlift]
  | allS _ ih => simp [ih]

/-- Free-variable relabelling commutes with bound number-variable substitution, relabelling
the free number variables inside the bound-substitution terms. -/
theorem relabel_substBoundN {m n s : ℕ} (f : α → α') (g : β → β')
    (τ : Fin m → L.Term (α ⊕ Fin n)) (φ : BoundedFormula L α β m s) :
    (φ.substBoundN τ).relabel f g =
      (φ.relabel f g).substBoundN fun i => (τ i).relabel (Sum.map f id) := by
  have hterm {m n : ℕ} (τ : Fin m → L.Term (α ⊕ Fin n)) :
      (fun x => (Sum.elim (Term.var ∘ Sum.inl) τ x).relabel (Sum.map f id)) =
        (Sum.elim (Term.var ∘ Sum.inl) fun i => (τ i).relabel (Sum.map f id)) ∘ Sum.map f id := by
    funext x; rcases x with a | i <;> rfl
  have hlift {m n : ℕ} (τ : Fin m → L.Term (α ⊕ Fin n)) :
      (fun i => (Term.liftSubst τ i).relabel (Sum.map f id)) =
        Term.liftSubst fun i => (τ i).relabel (Sum.map f id) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [Term.relabel_relabel, Sum.map_comp_map]
  induction φ generalizing n with
  | falsum => rfl
  | equal => simp [hterm]
  | rel => simp [hterm]
  | mem => simp [hterm]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp only [substBoundN_allN, relabel_allN, ih, hlift]
  | allS _ ih => simp [ih]

end SubstBoundNSimp

/-- Substitute `t` for the most recently bound number variable (`Fin.last n`). -/
def substLast {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (φ : BoundedFormula L α β (n + 1) s) :
    BoundedFormula L α β n s :=
  φ.substBoundN (Fin.snoc (fun i => &i) t)

/-- Replace the last bound number variable `Fin.last n` of `φ` with `t`, a term over the same
`n + 1` bound variables, keeping the other bound variables in place. -/
def substLastShift {n s : ℕ} (t : L.Term (α ⊕ Fin (n + 1)))
    (φ : BoundedFormula L α β (n + 1) s) : BoundedFormula L α β (n + 1) s :=
  φ.substBoundN (Fin.snoc (fun i => &(i.castSucc)) t)

/-- Weaken a formula by appending an unused final bound number variable (`Fin.last n`) while
preserving all existing bound variable indices (`Fin.castSucc`). -/
def liftN {n s : ℕ} (φ : BoundedFormula L α β n s) : BoundedFormula L α β (n + 1) s :=
  φ.substBoundN (fun i => &(i.castSucc))

/-- Insert an unused bound number variable at position `p : Fin (n + 1)`, keeping bound
variables below `p` unchanged and shifting those at or above `p` up by `1` via
`Fin.succAbove`. -/
def insertN {n s : ℕ} (p : Fin (n + 1)) (φ : BoundedFormula L α β n s) :
    BoundedFormula L α β (n + 1) s :=
  φ.substBoundN (fun i => &(p.succAbove i))

theorem substLast_def {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (φ : BoundedFormula L α β (n + 1) s) :
    φ.substLast t = φ.substBoundN (Fin.snoc (fun i => &i) t) :=
  (rfl)

theorem substLastShift_def {n s : ℕ} (t : L.Term (α ⊕ Fin (n + 1)))
    (φ : BoundedFormula L α β (n + 1) s) :
    φ.substLastShift t = φ.substBoundN (Fin.snoc (fun i => &(i.castSucc)) t) :=
  (rfl)

theorem liftN_def {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.liftN = φ.substBoundN (fun i => &(i.castSucc)) :=
  (rfl)

theorem insertN_def {n s : ℕ} (p : Fin (n + 1)) (φ : BoundedFormula L α β n s) :
    φ.insertN p = φ.substBoundN (fun i => &(p.succAbove i)) :=
  (rfl)

/-- Inserting an unused bound number variable at `Fin.last n` agrees with `liftN`. -/
@[simp] theorem insertN_last {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.insertN (Fin.last n) = φ.liftN := by
  simp [insertN_def, liftN_def]

/-- Simultaneous renaming of bound set variables. -/
def renameS {n s s' : ℕ} (τ : Fin s → Fin s') :
    BoundedFormula L α β n s → BoundedFormula L α β n s'
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal t₁ t₂
  | .rel R ts => .rel R ts
  | .mem t (.inl Y) => .mem t (.inl Y)
  | .mem t (.inr X) => .mem t (.inr (τ X))
  | .imp φ ψ => .imp (φ.renameS τ) (ψ.renameS τ)
  | .allN φ => .allN (φ.renameS τ)
  | .allS φ => .allS (φ.renameS (Fin.snoc (fun i => (τ i).castSucc) (Fin.last s')))

section RenameSSimp

@[simp] theorem renameS_falsum {n s s' : ℕ} (τ : Fin s → Fin s') :
    (.falsum : BoundedFormula L α β n s).renameS τ = .falsum := (rfl)

@[simp] theorem renameS_bot {n s s' : ℕ} (τ : Fin s → Fin s') :
    (⊥ : BoundedFormula L α β n s).renameS τ = ⊥ := (rfl)

@[simp] theorem renameS_equal {n s s' : ℕ} (τ : Fin s → Fin s') (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (.equal t₁ t₂ : BoundedFormula L α β n s).renameS τ = .equal t₁ t₂ := (rfl)

@[simp] theorem renameS_rel {n s s' l : ℕ} (τ : Fin s → Fin s') (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (.rel R ts : BoundedFormula L α β n s).renameS τ = .rel R ts := (rfl)

@[simp] theorem renameS_mem_inl {n s s' : ℕ} (τ : Fin s → Fin s') (t : L.Term (α ⊕ Fin n))
    (Y : β) :
    (.mem t (.inl Y) : BoundedFormula L α β n s).renameS τ = .mem t (.inl Y) := (rfl)

@[simp] theorem renameS_mem_inr {n s s' : ℕ} (τ : Fin s → Fin s') (t : L.Term (α ⊕ Fin n))
    (X : Fin s) :
    (.mem t (.inr X) : BoundedFormula L α β n s).renameS τ = .mem t (.inr (τ X)) := (rfl)

@[simp] theorem renameS_bdMem {n s s' : ℕ} (τ : Fin s → Fin s') (t : L.Term (α ⊕ Fin n))
    (X : Fin s) :
    (bdMem t X : BoundedFormula L α β n s).renameS τ = bdMem t (τ X) := (rfl)

@[simp] theorem renameS_imp {n s s' : ℕ} (τ : Fin s → Fin s') (φ ψ : BoundedFormula L α β n s) :
    (φ ⟹ ψ).renameS τ = φ.renameS τ ⟹ ψ.renameS τ := (rfl)

@[simp] theorem renameS_allN {n s s' : ℕ} (τ : Fin s → Fin s')
    (φ : BoundedFormula L α β (n + 1) s) :
    (∀ⁿ φ).renameS τ = ∀ⁿ (φ.renameS τ) := (rfl)

@[simp] theorem renameS_allS {n s s' : ℕ} (τ : Fin s → Fin s')
    (φ : BoundedFormula L α β n (s + 1)) :
    (∀ˢ φ).renameS τ =
      ∀ˢ (φ.renameS (Fin.snoc (fun i => (τ i).castSucc) (Fin.last s'))) := (rfl)

@[simp] theorem renameS_not {n s s' : ℕ} (τ : Fin s → Fin s') (φ : BoundedFormula L α β n s) :
    (∼φ).renameS τ = ∼(φ.renameS τ) := (rfl)

@[simp] theorem renameS_top {n s s' : ℕ} (τ : Fin s → Fin s') :
    (⊤ : BoundedFormula L α β n s).renameS τ = ⊤ := (rfl)

@[simp] theorem renameS_inf {n s s' : ℕ} (τ : Fin s → Fin s') (φ ψ : BoundedFormula L α β n s) :
    (φ ⊓ ψ).renameS τ = φ.renameS τ ⊓ ψ.renameS τ := (rfl)

@[simp] theorem renameS_sup {n s s' : ℕ} (τ : Fin s → Fin s') (φ ψ : BoundedFormula L α β n s) :
    (φ ⊔ ψ).renameS τ = φ.renameS τ ⊔ ψ.renameS τ := (rfl)

@[simp] theorem renameS_iff {n s s' : ℕ} (τ : Fin s → Fin s') (φ ψ : BoundedFormula L α β n s) :
    (φ ⇔ ψ).renameS τ = (φ.renameS τ ⇔ ψ.renameS τ) := (rfl)

@[simp] theorem renameS_exN {n s s' : ℕ} (τ : Fin s → Fin s')
    (φ : BoundedFormula L α β (n + 1) s) :
    (∃ⁿ φ).renameS τ = ∃ⁿ (φ.renameS τ) := (rfl)

@[simp] theorem renameS_exS {n s s' : ℕ} (τ : Fin s → Fin s')
    (φ : BoundedFormula L α β n (s + 1)) :
    (∃ˢ φ).renameS τ =
      ∃ˢ (φ.renameS (Fin.snoc (fun i => (τ i).castSucc) (Fin.last s'))) := (rfl)

@[simp] theorem renameS_id {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.renameS id = φ := by
  induction φ with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | mem t X => cases X <;> rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | @allS _ s φ ih =>
    simp only [renameS_allS, id_eq]
    have hsnoc : Fin.snoc (fun i : Fin s => i.castSucc) (Fin.last s) = id := by
      simpa [Fin.init_def] using Fin.snoc_init_self (id : Fin (s + 1) → Fin (s + 1))
    rw [hsnoc, ih]

/-- Renaming bound set variables first by `τ` and then by `τ'` agrees with renaming by the
composite `τ' ∘ τ`. -/
theorem renameS_comp {n s s' s'' : ℕ} (τ : Fin s → Fin s') (τ' : Fin s' → Fin s'')
    (φ : BoundedFormula L α β n s) :
    (φ.renameS τ).renameS τ' = φ.renameS (τ' ∘ τ) := by
  induction φ generalizing s' s'' with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | mem t X => cases X <;> rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | @allS _ s _ ih =>
    simp only [renameS_allS, ih]
    congr 2
    exact Fin.snoc_comp_snoc_castSucc_comp (Fin.castSucc ∘ τ') (Fin.last _) τ

/-- Bound set-variable renaming commutes with bound number-variable substitution. -/
theorem renameS_substBoundN {m n s s' : ℕ} (τ : Fin s → Fin s')
    (σ : Fin m → L.Term (α ⊕ Fin n)) (φ : BoundedFormula L α β m s) :
    (φ.substBoundN σ).renameS τ = (φ.renameS τ).substBoundN σ := by
  induction φ generalizing n s' with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | mem t X => cases X <;> rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

end RenameSSimp

/-- Weaken a formula by appending an unused final bound set variable (`Fin.last s`) while
preserving all existing bound variable indices (`Fin.castSucc`). -/
def liftS {n s : ℕ} (φ : BoundedFormula L α β n s) : BoundedFormula L α β n (s + 1) :=
  φ.renameS Fin.castSucc

theorem liftS_def {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.liftS = φ.renameS Fin.castSucc :=
  (rfl)

/-- Universally close all `n` bound number variables. -/
def allsN : {n s : ℕ} → BoundedFormula L α β n s → BoundedFormula L α β 0 s
  | 0, _, φ => φ
  | _ + 1, _, φ => allsN (.allN φ)

/-- Universally close all `s` bound set variables. -/
def allsS : {n s : ℕ} → BoundedFormula L α β n s → BoundedFormula L α β n 0
  | _, 0, φ => φ
  | _, _ + 1, φ => allsS (.allS φ)

/-- Universal closure of all bound number and set variables. -/
def alls {n s : ℕ} (φ : BoundedFormula L α β n s) : Formula L α β :=
  allsS (allsN φ)

/-- Existentially close all `n` bound number variables. -/
def exsN : {n s : ℕ} → BoundedFormula L α β n s → BoundedFormula L α β 0 s
  | 0, _, φ => φ
  | _ + 1, _, φ => exsN (∃ⁿ φ)

/-- Existentially close all `s` bound set variables. -/
def exsS : {n s : ℕ} → BoundedFormula L α β n s → BoundedFormula L α β n 0
  | _, 0, φ => φ
  | _, _ + 1, φ => exsS (∃ˢ φ)

/-- Existential closure of all bound number and set variables. -/
def exs {n s : ℕ} (φ : BoundedFormula L α β n s) : Formula L α β :=
  exsS (exsN φ)

@[simp] theorem allsN_zero {s : ℕ} (φ : BoundedFormula L α β 0 s) :
    allsN φ = φ := (rfl)

@[simp] theorem allsN_succ {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    allsN φ = allsN (∀ⁿ φ) := (rfl)

@[simp] theorem allsS_zero {n : ℕ} (φ : BoundedFormula L α β n 0) :
    allsS φ = φ := (rfl)

@[simp] theorem allsS_succ {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    allsS φ = allsS (∀ˢ φ) := (rfl)

theorem alls_def {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.alls = allsS (allsN φ) := (rfl)

@[simp] theorem exsN_zero {s : ℕ} (φ : BoundedFormula L α β 0 s) :
    exsN φ = φ := (rfl)

@[simp] theorem exsN_succ {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s) :
    exsN φ = exsN (∃ⁿ φ) := (rfl)

@[simp] theorem exsS_zero {n : ℕ} (φ : BoundedFormula L α β n 0) :
    exsS φ = φ := (rfl)

@[simp] theorem exsS_succ {n s : ℕ} (φ : BoundedFormula L α β n (s + 1)) :
    exsS φ = exsS (∃ˢ φ) := (rfl)

theorem exs_def {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.exs = exsS (exsN φ) := (rfl)

section SetQF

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
  simp only [iff_def, isSetQF_inf_iff, isSetQF_imp_iff]
  exact ⟨fun h => h.1, fun ⟨h₁, h₂⟩ => ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩⟩

@[simp] theorem isSetQF_exN_iff {n s : ℕ} {φ : BoundedFormula L α β (n + 1) s} :
    (∃ⁿ φ).IsSetQF ↔ φ.IsSetQF := by simp [exN_def]

@[simp] theorem isSetQF_wrapQ_iff {isEx : Bool} {n s : ℕ} {φ : BoundedFormula L α β (n + 1) s} :
    (wrapQ isEx φ).IsSetQF ↔ φ.IsSetQF := by
  cases isEx <;> simp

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

/-- Inserting an unused bound number variable preserves `IsSetQF`. -/
theorem IsSetQF.insertN {n s : ℕ} {p : Fin (n + 1)} {φ : BoundedFormula L α β n s}
    (h : φ.IsSetQF) : (φ.insertN p).IsSetQF := by
  rw [insertN_def]; exact h.substBoundN _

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

end BoundedFormula

end TauCeti.SecondOrder

namespace FirstOrder.Language

open TauCeti.SecondOrder
open scoped TauCeti.SecondOrder

namespace BoundedFormula

/-- Embed a first-order bounded formula into monadic second-order bounded formulas with `s` bound
set variables and free set variables in `β`. -/
def toSecondOrder {L : Language.{u, v}} {α : Type u'} {β : Type v'} {s : ℕ} :
    {n : ℕ} → L.BoundedFormula α n → TauCeti.SecondOrder.BoundedFormula L α β n s
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ => .imp (φ.toSecondOrder) (ψ.toSecondOrder)
  | _, .all φ => .allN (φ.toSecondOrder)

section ToSecondOrderSimp

variable {L : Language.{u, v}} {α : Type u'} {β : Type v'} {s : ℕ}

@[simp] theorem toSecondOrder_falsum {n : ℕ} :
    (.falsum : L.BoundedFormula α n).toSecondOrder (β := β) (s := s) = .falsum := (rfl)

@[simp] theorem toSecondOrder_bot {n : ℕ} :
    (⊥ : L.BoundedFormula α n).toSecondOrder (β := β) (s := s) = ⊥ := (rfl)

@[simp] theorem toSecondOrder_equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂ : L.BoundedFormula α n).toSecondOrder (β := β) (s := s) =
      (t₁ =' t₂ : TauCeti.SecondOrder.BoundedFormula L α β n s) := (rfl)

@[simp] theorem toSecondOrder_rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts : L.BoundedFormula α n).toSecondOrder (β := β) (s := s) = .rel R ts := (rfl)

@[simp] theorem toSecondOrder_imp {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).toSecondOrder (β := β) (s := s) = φ.toSecondOrder ⟹ ψ.toSecondOrder := (rfl)

@[simp] theorem toSecondOrder_all {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    φ.all.toSecondOrder (β := β) (s := s) = ∀ⁿ φ.toSecondOrder := (rfl)

@[simp] theorem toSecondOrder_not {n : ℕ} (φ : L.BoundedFormula α n) :
    φ.not.toSecondOrder (β := β) (s := s) = ∼φ.toSecondOrder := (rfl)

@[simp] theorem toSecondOrder_top {n : ℕ} :
    (⊤ : L.BoundedFormula α n).toSecondOrder (β := β) (s := s) = ⊤ := (rfl)

@[simp] theorem toSecondOrder_inf {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).toSecondOrder (β := β) (s := s) = φ.toSecondOrder ⊓ ψ.toSecondOrder := (rfl)

@[simp] theorem toSecondOrder_sup {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    (φ ⊔ ψ).toSecondOrder (β := β) (s := s) = φ.toSecondOrder ⊔ ψ.toSecondOrder := (rfl)

@[simp] theorem toSecondOrder_iff {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    (φ.iff ψ).toSecondOrder (β := β) (s := s) = (φ.toSecondOrder ⇔ ψ.toSecondOrder) := (rfl)

@[simp] theorem toSecondOrder_ex {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    φ.ex.toSecondOrder (β := β) (s := s) = ∃ⁿ φ.toSecondOrder := (rfl)

@[simp] theorem toSecondOrder_alls {n : ℕ} (φ : L.BoundedFormula α n) :
    φ.alls.toSecondOrder (β := β) (s := s) =
      TauCeti.SecondOrder.BoundedFormula.allsN (φ.toSecondOrder (β := β) (s := s)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BoundedFormula.alls, ih]

@[simp] theorem toSecondOrder_exs {n : ℕ} (φ : L.BoundedFormula α n) :
    φ.exs.toSecondOrder (β := β) (s := s) =
      TauCeti.SecondOrder.BoundedFormula.exsN (φ.toSecondOrder (β := β) (s := s)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BoundedFormula.exs, ih]

/-- `toSecondOrder` is injective on first-order bounded formulas. -/
theorem toSecondOrder_injective {n : ℕ} :
    Function.Injective (toSecondOrder (L := L) (α := α) (β := β) (s := s) (n := n)) := by
  intro φ ψ h
  induction φ with
  | falsum =>
    cases ψ with
    | falsum => rfl
    | _ => simp at h
  | equal t₁ t₂ =>
    cases ψ with
    | equal t₁' t₂' =>
      simp only [toSecondOrder_equal, TauCeti.SecondOrder.BoundedFormula.equal.injEq] at h
      simp [h]
    | _ => simp at h
  | rel R ts =>
    cases ψ with
    | rel R' ts' =>
      simp only [toSecondOrder_rel, TauCeti.SecondOrder.BoundedFormula.rel.injEq] at h
      obtain ⟨rfl, hR, hts⟩ := h
      cases hR
      rw [eq_of_heq hts]
    | _ => simp at h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | imp ψ₁ ψ₂ =>
      simp only [toSecondOrder_imp, TauCeti.SecondOrder.BoundedFormula.imp.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp at h
  | all φ ih =>
    cases ψ with
    | all ψ' =>
      simp only [toSecondOrder_all, TauCeti.SecondOrder.BoundedFormula.allN.injEq] at h
      rw [ih h]
    | _ => simp at h

/-- Cancellation law for `BoundedFormula.toSecondOrder`. -/
@[simp] theorem toSecondOrder_inj {n : ℕ} {φ ψ : L.BoundedFormula α n} :
    φ.toSecondOrder (β := β) (s := s) = ψ.toSecondOrder (β := β) (s := s) ↔ φ = ψ :=
  toSecondOrder_injective.eq_iff

/-- Every embedded first-order bounded formula is second-order quantifier-free (`IsSetQF`). -/
@[simp] theorem isSetQF_toSecondOrder {n : ℕ} (φ : L.BoundedFormula α n) :
    (φ.toSecondOrder (β := β) (s := s)).IsSetQF := by
  induction φ <;> simp [*]

end ToSecondOrderSimp

end BoundedFormula

namespace Theory

/-- Embed a first-order theory into monadic second-order theories over `L`. -/
def toSecondOrder {L : Language.{u, v}} (T : L.Theory) : TauCeti.SecondOrder.Theory L :=
  (fun φ : L.Sentence => φ.toSecondOrder) '' T

/-- `Theory.toSecondOrder` is injective on first-order theories. -/
theorem toSecondOrder_injective {L : Language.{u, v}} :
    Function.Injective (toSecondOrder (L := L)) :=
  Set.image_injective.mpr BoundedFormula.toSecondOrder_injective

/-- Cancellation law for `Theory.toSecondOrder`. -/
@[simp] theorem toSecondOrder_inj {L : Language.{u, v}} {T₁ T₂ : L.Theory} :
    T₁.toSecondOrder = T₂.toSecondOrder ↔ T₁ = T₂ :=
  toSecondOrder_injective.eq_iff

/-- An embedded first-order sentence belongs to an embedded first-order theory iff the sentence
belongs to the original theory. -/
@[simp high] theorem toSecondOrder_mem_toSecondOrder {L : Language.{u, v}} {T : L.Theory}
    {φ : L.Sentence} : φ.toSecondOrder ∈ T.toSecondOrder ↔ φ ∈ T :=
  BoundedFormula.toSecondOrder_injective.mem_set_image

@[simp] theorem mem_toSecondOrder {L : Language.{u, v}} {T : L.Theory}
    {φ : TauCeti.SecondOrder.Sentence L} :
    φ ∈ T.toSecondOrder ↔ ∃ φ₀ ∈ T, φ₀.toSecondOrder = φ :=
  Set.mem_image _ _ _

@[simp] theorem toSecondOrder_empty {L : Language.{u, v}} :
    (∅ : L.Theory).toSecondOrder = ∅ :=
  Set.image_empty _

@[simp] theorem toSecondOrder_singleton {L : Language.{u, v}} (φ : L.Sentence) :
    ({φ} : L.Theory).toSecondOrder = {φ.toSecondOrder} :=
  Set.image_singleton

@[simp] theorem toSecondOrder_insert {L : Language.{u, v}} (φ : L.Sentence) (T : L.Theory) :
    (insert φ T).toSecondOrder = insert φ.toSecondOrder T.toSecondOrder :=
  Set.image_insert_eq

@[simp] theorem toSecondOrder_union {L : Language.{u, v}} (T T' : L.Theory) :
    (T ∪ T').toSecondOrder = T.toSecondOrder ∪ T'.toSecondOrder :=
  Set.image_union _ _ _

end Theory

namespace LHom

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- Map a monadic second-order bounded formula along a first-order language homomorphism. -/
def onSecondOrderBoundedFormula (g : L →ᴸ L') {α β : Type*} :
    {n s : ℕ} → TauCeti.SecondOrder.BoundedFormula L α β n s →
      TauCeti.SecondOrder.BoundedFormula L' α β n s
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal (g.onTerm t₁) (g.onTerm t₂)
  | _, _, .rel R ts => .rel (g.onRelation R) (g.onTerm ∘ ts)
  | _, _, .mem t X => .mem (g.onTerm t) X
  | _, _, .imp φ ψ => .imp (g.onSecondOrderBoundedFormula φ) (g.onSecondOrderBoundedFormula ψ)
  | _, _, .allN φ => .allN (g.onSecondOrderBoundedFormula φ)
  | _, _, .allS φ => .allS (g.onSecondOrderBoundedFormula φ)

section OnSecondOrderSimp

variable (g : L →ᴸ L') {α β : Type*}

@[simp] theorem onSecondOrderBoundedFormula_falsum {n s : ℕ} :
    g.onSecondOrderBoundedFormula (.falsum : TauCeti.SecondOrder.BoundedFormula L α β n s) =
      .falsum := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_bot {n s : ℕ} :
    g.onSecondOrderBoundedFormula (⊥ : TauCeti.SecondOrder.BoundedFormula L α β n s) = ⊥ := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_equal {n s : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    g.onSecondOrderBoundedFormula (t₁ =' t₂ : TauCeti.SecondOrder.BoundedFormula L α β n s) =
      (g.onTerm t₁ =' g.onTerm t₂ : TauCeti.SecondOrder.BoundedFormula L' α β n s) := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_rel {n s l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    g.onSecondOrderBoundedFormula (.rel R ts : TauCeti.SecondOrder.BoundedFormula L α β n s) =
      .rel (g.onRelation R) (g.onTerm ∘ ts) := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_mem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    g.onSecondOrderBoundedFormula (.mem t X : TauCeti.SecondOrder.BoundedFormula L α β n s) =
      .mem (g.onTerm t) X := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_bdMem {n s : ℕ} (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    g.onSecondOrderBoundedFormula
        (TauCeti.SecondOrder.BoundedFormula.bdMem t X :
          TauCeti.SecondOrder.BoundedFormula L α β n s) =
      TauCeti.SecondOrder.BoundedFormula.bdMem (g.onTerm t) X := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_imp {n s : ℕ}
    (φ ψ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula (φ ⟹ ψ) =
      g.onSecondOrderBoundedFormula φ ⟹ g.onSecondOrderBoundedFormula ψ := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_allN {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β (n + 1) s) :
    g.onSecondOrderBoundedFormula (∀ⁿ φ) = ∀ⁿ (g.onSecondOrderBoundedFormula φ) := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_allS {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n (s + 1)) :
    g.onSecondOrderBoundedFormula (∀ˢ φ) = ∀ˢ (g.onSecondOrderBoundedFormula φ) := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_not {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula (∼φ) = ∼(g.onSecondOrderBoundedFormula φ) := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_top {n s : ℕ} :
    g.onSecondOrderBoundedFormula (⊤ : TauCeti.SecondOrder.BoundedFormula L α β n s) = ⊤ := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_inf {n s : ℕ}
    (φ ψ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula (φ ⊓ ψ) =
      g.onSecondOrderBoundedFormula φ ⊓ g.onSecondOrderBoundedFormula ψ := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_sup {n s : ℕ}
    (φ ψ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula (φ ⊔ ψ) =
      g.onSecondOrderBoundedFormula φ ⊔ g.onSecondOrderBoundedFormula ψ := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_iff {n s : ℕ}
    (φ ψ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula (φ ⇔ ψ) =
      (g.onSecondOrderBoundedFormula φ ⇔ g.onSecondOrderBoundedFormula ψ) := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_exN {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β (n + 1) s) :
    g.onSecondOrderBoundedFormula (∃ⁿ φ) = ∃ⁿ (g.onSecondOrderBoundedFormula φ) := (rfl)

@[simp] theorem onSecondOrderBoundedFormula_exS {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n (s + 1)) :
    g.onSecondOrderBoundedFormula (∃ˢ φ) = ∃ˢ (g.onSecondOrderBoundedFormula φ) := (rfl)

@[simp] theorem id_onSecondOrderBoundedFormula {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    (LHom.id L).onSecondOrderBoundedFormula φ = φ := by
  induction φ with
  | falsum => rfl
  | equal => simp
  | rel => simp [Function.comp_def]
  | mem => simp
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

@[simp] theorem comp_onSecondOrderBoundedFormula (g' : L' →ᴸ L'') {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    (g'.comp g).onSecondOrderBoundedFormula φ =
      g'.onSecondOrderBoundedFormula (g.onSecondOrderBoundedFormula φ) := by
  induction φ with
  | falsum => rfl
  | equal => simp
  | rel => simp [Function.comp_def]
  | mem => simp
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

@[simp] theorem onSecondOrderBoundedFormula_toSecondOrder {n s : ℕ}
    (φ : L.BoundedFormula α n) :
    g.onSecondOrderBoundedFormula (φ.toSecondOrder (β := β) (s := s)) =
      (g.onBoundedFormula φ).toSecondOrder := by
  induction φ with
  | falsum => rfl
  | equal => rfl
  | rel => simp [Relations.boundedFormula, Function.comp_def]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

@[simp] theorem onSecondOrderBoundedFormula_relabel {α' β' : Type*} (f : α → α') (h : β → β')
    {n s : ℕ} (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula (φ.relabel f h) =
      (g.onSecondOrderBoundedFormula φ).relabel f h := by
  induction φ with
  | falsum => rfl
  | equal => simp [onTerm_relabel]
  | rel => simp [Function.comp_def, onTerm_relabel]
  | mem => simp [onTerm_relabel]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

@[simp] theorem onSecondOrderBoundedFormula_renameS {n s s' : ℕ} (τ : Fin s → Fin s')
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula (φ.renameS τ) =
      (g.onSecondOrderBoundedFormula φ).renameS τ := by
  induction φ generalizing s' with
  | falsum => rfl
  | equal => rfl
  | rel => rfl
  | mem t X => cases X <;> rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

@[simp] theorem onSecondOrderBoundedFormula_liftS {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula φ.liftS = (g.onSecondOrderBoundedFormula φ).liftS :=
  g.onSecondOrderBoundedFormula_renameS Fin.castSucc φ

@[simp] theorem onSecondOrderBoundedFormula_allsN {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula φ.allsN = (g.onSecondOrderBoundedFormula φ).allsN := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] theorem onSecondOrderBoundedFormula_allsS {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula φ.allsS = (g.onSecondOrderBoundedFormula φ).allsS := by
  induction s with
  | zero => rfl
  | succ s ih => simp [ih]

@[simp] theorem onSecondOrderBoundedFormula_alls {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula φ.alls = (g.onSecondOrderBoundedFormula φ).alls := by
  simp [TauCeti.SecondOrder.BoundedFormula.alls_def]

@[simp] theorem onSecondOrderBoundedFormula_exsN {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula φ.exsN = (g.onSecondOrderBoundedFormula φ).exsN := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] theorem onSecondOrderBoundedFormula_exsS {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula φ.exsS = (g.onSecondOrderBoundedFormula φ).exsS := by
  induction s with
  | zero => rfl
  | succ s ih => simp [ih]

@[simp] theorem onSecondOrderBoundedFormula_exs {n s : ℕ}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    g.onSecondOrderBoundedFormula φ.exs = (g.onSecondOrderBoundedFormula φ).exs := by
  simp [TauCeti.SecondOrder.BoundedFormula.exs_def]

/-- First-order language homomorphisms preserve `IsSetQF`. -/
theorem isSetQF_onSecondOrderBoundedFormula {n s : ℕ}
    {φ : TauCeti.SecondOrder.BoundedFormula L α β n s} (h : φ.IsSetQF) :
    (g.onSecondOrderBoundedFormula φ).IsSetQF := by
  induction h <;> simp [*]

end OnSecondOrderSimp

/-- Map a second-order theory along a first-order language homomorphism. -/
def onSecondOrderTheory (g : L →ᴸ L') (T : TauCeti.SecondOrder.Theory L) :
    TauCeti.SecondOrder.Theory L' :=
  g.onSecondOrderBoundedFormula '' T

@[simp] theorem mem_onSecondOrderTheory {g : L →ᴸ L'} {T : TauCeti.SecondOrder.Theory L}
    {φ : TauCeti.SecondOrder.Sentence L'} :
    φ ∈ g.onSecondOrderTheory T ↔ ∃ φ₀ ∈ T, g.onSecondOrderBoundedFormula φ₀ = φ :=
  Set.mem_image _ _ _

@[simp] theorem onSecondOrderTheory_empty (g : L →ᴸ L') :
    g.onSecondOrderTheory ∅ = ∅ :=
  Set.image_empty _

@[simp] theorem onSecondOrderTheory_singleton (g : L →ᴸ L')
    (φ : TauCeti.SecondOrder.Sentence L) :
    g.onSecondOrderTheory {φ} = {g.onSecondOrderBoundedFormula φ} :=
  Set.image_singleton

@[simp] theorem onSecondOrderTheory_insert (g : L →ᴸ L')
    (φ : TauCeti.SecondOrder.Sentence L) (T : TauCeti.SecondOrder.Theory L) :
    g.onSecondOrderTheory (insert φ T) =
      insert (g.onSecondOrderBoundedFormula φ) (g.onSecondOrderTheory T) :=
  Set.image_insert_eq

@[simp] theorem onSecondOrderTheory_union (g : L →ᴸ L') (T T' : TauCeti.SecondOrder.Theory L) :
    g.onSecondOrderTheory (T ∪ T') = g.onSecondOrderTheory T ∪ g.onSecondOrderTheory T' :=
  Set.image_union _ _ _

@[simp] theorem id_onSecondOrderTheory (T : TauCeti.SecondOrder.Theory L) :
    (LHom.id L).onSecondOrderTheory T = T := by
  ext φ
  simp

@[simp] theorem comp_onSecondOrderTheory (g' : L' →ᴸ L'') (g : L →ᴸ L')
    (T : TauCeti.SecondOrder.Theory L) :
    (g'.comp g).onSecondOrderTheory T = g'.onSecondOrderTheory (g.onSecondOrderTheory T) := by
  ext φ
  simp

@[simp] theorem onSecondOrderTheory_toSecondOrder (g : L →ᴸ L') (T : L.Theory) :
    g.onSecondOrderTheory T.toSecondOrder = (g.onTheory T).toSecondOrder := by
  ext φ
  simp [LHom.onSentence, LHom.onFormula]

end LHom

end FirstOrder.Language
