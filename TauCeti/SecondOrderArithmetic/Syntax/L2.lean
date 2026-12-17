/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Semantics
import TauCeti.ModelTheory.Semantics
import TauCeti.Data.Fin.VecNotation

/-!
# The language `L₂` of second-order arithmetic and ω-models

This file defines the first-order language `L2` of arithmetic (`0`, `1`, `+`, `·`, `<`), its
finite symbol signature, standard numerals `L2.numTerm` and `L2.numOfNat`, bounded number
quantifiers `L2.bAllN` and `L2.bExN`, the compatibility typeclass `L2.CompatibleArith` linking
`L2.Structure` to standard arithmetic operations (paralleling Mathlib's
`FirstOrder.Ring.CompatibleRing`), and the `ω`-model constructor `omegaModel` together with the
standard model `stdModel`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.L2Func`, `TauCeti.SecondOrderArithmetic.L2Rel`, and
  `TauCeti.SecondOrderArithmetic.L2`: the signature `{0, 1, +, ·, <}` of arithmetic.
* `TauCeti.SecondOrderArithmetic.L2.ltFormula`, `L2.leFormula`, `L2.bAllN`, `L2.bExN`: order
  formulas and bounded number quantifiers in second-order `L₂`-formulas.
* `TauCeti.SecondOrderArithmetic.L2.CompatibleArith` and
  `TauCeti.SecondOrderArithmetic.L2.instCompatibleArithNat`: compatibility between `L2.Structure`
  and standard algebraic/order typeclasses, with the `ℕ`-instance scoped to `L2`.
* `TauCeti.SecondOrderArithmetic.omegaModel` and `TauCeti.SecondOrderArithmetic.stdModel`:
  `ω`-models `(ℕ, S)` and the full standard model `(ℕ, P(ℕ))`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.1–I.2.2, II.1.1.
-/

public section

universe u' u'' v' w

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
def bAllN {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ∀ⁿ (ltFormula (&(Fin.last n)) (t.liftAt 1 n) ⟹ φ)

/-- Bounded existential number quantifier `(∃ x < t) φ` in `L2`. -/
def bExN {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ∼(bAllN t (∼φ))

theorem ltFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s) = .rel ltRel ![t₁, t₂] :=
  (rfl)

theorem leFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s) =
      ltFormula t₁ t₂ ⊔ (t₁ =' t₂ : SecondOrder.BoundedFormula L2 α β n s) :=
  (rfl)

theorem bAllN_def {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    bAllN t φ = ∀ⁿ (ltFormula (&(Fin.last n)) (t.liftAt 1 n) ⟹ φ) :=
  (rfl)

theorem bExN_def {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    bExN t φ = ∼(bAllN t (∼φ)) :=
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

/-- Free number-variable substitution commutes with the bounded universal quantifier `bAllN`,
substituting into the bound term and into the body. -/
@[simp] theorem subst_bAllN {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (bAllN t φ).subst σ =
      bAllN (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (φ.subst σ) := by
  simp [bAllN_def, Term.subst_liftAt]

/-- Bound number-variable substitution commutes with the bounded universal quantifier `bAllN`,
lifting `σ` via `Term.liftSubst` into the body and substituting `σ` into the bound term. -/
@[simp] theorem substBoundN_bAllN {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t : L2.Term (α ⊕ Fin m))
    (φ : SecondOrder.BoundedFormula L2 α β (m + 1) s) :
    (bAllN t φ).substBoundN σ =
      bAllN (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBoundN (Term.liftSubst σ)) := by
  simp [bAllN_def, Term.subst_liftAt_one_self_liftSubst]

/-- Free number-variable substitution commutes with the bounded existential quantifier `bExN`,
substituting into the bound term and into the body. -/
@[simp] theorem subst_bExN {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (bExN t φ).subst σ =
      bExN (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (φ.subst σ) := by
  simp [bExN_def]

/-- Bound number-variable substitution commutes with the bounded existential quantifier `bExN`,
lifting `σ` via `Term.liftSubst` into the body and substituting `σ` into the bound term. -/
@[simp] theorem substBoundN_bExN {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t : L2.Term (α ⊕ Fin m))
    (φ : SecondOrder.BoundedFormula L2 α β (m + 1) s) :
    (bExN t φ).substBoundN σ =
      bExN (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBoundN (Term.liftSubst σ)) := by
  simp [bExN_def]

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

/-- The bounded universal quantifier `bAllN t φ` holds iff `φ` holds at every `x` with
`L2.lt x (t.realize (Sum.elim v xs))`. -/
@[simp] theorem realize_bAllN {α : Type u'} {β : Type v'} {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (bAllN t φ).Realize M v xs V Xs ↔
      ∀ x : N, lt x (t.realize (Sum.elim v xs)) → φ.Realize M v (Fin.snoc xs x) V Xs := by
  rw [bAllN_def, SecondOrder.BoundedFormula.realize_allN]
  simp

/-- The bounded existential quantifier `bExN t φ` holds iff `φ` holds at some `x` with
`L2.lt x (t.realize (Sum.elim v xs))`. -/
@[simp] theorem realize_bExN {α : Type u'} {β : Type v'} {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (bExN t φ).Realize M v xs V Xs ↔
      ∃ x : N, lt x (t.realize (Sum.elim v xs)) ∧ φ.Realize M v (Fin.snoc xs x) V Xs := by
  rw [bExN_def, SecondOrder.BoundedFormula.realize_not, realize_bAllN]
  simp

end RealizeSimp

end L2

section OmegaModels

open scoped L2

/-- The ω-model `(ℕ, S)` for any nonempty collection `S : Set (Set ℕ)`. This determines only the
second-order domain; interpreting `L2`-sentences with standard arithmetic on `ℕ` requires the
scoped `L2.instCompatibleArithNat` instance (`open scoped L2`). -/
def omegaModel (S : Set (Set ℕ)) (hS : S.Nonempty) : SecondOrder.Model ℕ where
  sets := S
  nonempty_sets := hS

@[simp] theorem sets_omegaModel (S : Set (Set ℕ)) (hS : S.Nonempty) :
    (omegaModel S hS).sets = S :=
  (rfl)

theorem mem_sets_omegaModel (S : Set (Set ℕ)) (hS : S.Nonempty) {X : Set ℕ} :
    X ∈ (omegaModel S hS).sets ↔ X ∈ S :=
  (Iff.rfl)

/-- The intended standard model `(ℕ, P(ℕ))`. This determines only the second-order domain;
interpreting `L2`-sentences with standard arithmetic on `ℕ` requires the scoped
`L2.instCompatibleArithNat` instance (`open scoped L2`). -/
def stdModel : SecondOrder.Model ℕ :=
  omegaModel Set.univ ⟨∅, Set.mem_univ _⟩

theorem stdModel_def : stdModel = omegaModel Set.univ ⟨∅, Set.mem_univ _⟩ :=
  (rfl)

@[simp] theorem sets_stdModel : stdModel.sets = Set.univ :=
  (rfl)

theorem mem_sets_stdModel (X : Set ℕ) : X ∈ stdModel.sets :=
  Set.mem_univ X

section Witness

open scoped FirstOrder SecondOrder

/-- In `stdModel`, every number less than `2` equals `0` or `1`. -/
private theorem stdModel_models_forall_lt_two_eq_zero_or_eq_one :
    stdModel ⊨
      (L2.bAllN (L2.numTerm 2)
        (((&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) ⊔
          (&0 =' (1 : L2.Term (Empty ⊕ Fin 1))) :
          SecondOrder.BareFormula L2 1 0)) : SecondOrder.Sentence L2) := by
  simp [SecondOrder.Sentence.realize_def, Fin.snoc_zero]
  omega

-- The sentence asserting that every element less than `2` is `0` or `1` is satisfiable.
example :
    SecondOrder.Theory.IsSatisfiable
      ({(L2.bAllN (L2.numTerm 2)
        (((&0 =' (0 : L2.Term (Empty ⊕ Fin 1))) ⊔
          (&0 =' (1 : L2.Term (Empty ⊕ Fin 1))) :
          SecondOrder.BareFormula L2 1 0)) : SecondOrder.Sentence L2)} :
        SecondOrder.Theory L2) :=
  SecondOrder.Theory.isSatisfiable_def.mpr
    ⟨ℕ, inferInstance, stdModel, (SecondOrder.Theory.model_singleton_iff _ _).mpr
      stdModel_models_forall_lt_two_eq_zero_or_eq_one⟩

end Witness

end OmegaModels

end TauCeti.SecondOrderArithmetic
