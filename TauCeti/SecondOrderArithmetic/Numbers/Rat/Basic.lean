/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Pairing
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Canonical coded rationals in models of `RCA₀`

This file develops the canonical encoding of rational numbers inside any model of the basic
arithmetic axioms and `Σ⁰₀` induction, using the quadratic pairing map `L2.pair` [S, II.4.2].

A triple `(a, b, d)` with `0 < d` represents the signed fraction `(a - b) / d` via the nested
pair code `q = ((a, b), d)` (`L2.RatRep`). Two representatives are compared by cross-multiplication:
`L2.RatEq` (`a₁ · d₂ + b₂ · d₁ = a₂ · d₁ + b₁ · d₂`), `L2.RatLt`
(`a₁ · d₂ + b₂ · d₁ < a₂ · d₁ + b₁ · d₂`), and `L2.RatLe`
(`a₁ · d₂ + b₂ · d₁ ≤ a₂ · d₁ + b₁ · d₂`). A
code `q` is a canonical coded rational (`L2.IsCodedRat`) when it is the `<`-least representative
in its `L2.RatEq`-equivalence class.

The predicates `L2.RatRep`, `L2.RatEq`, and `L2.IsCodedRat` are expressed as bounded `Σ⁰₀` formulas
(`L2.ratRepFormula`, `L2.ratEqFormula`, `L2.isCodedRatFormula`). Using `Σ⁰₀` minimization, every
triple `(a, b, d)` with `0 < d` has a unique canonical coded rational in its equivalence class
(`L2.existsUnique_isCodedRat_ratEq`). Using `Σ⁰₀` comprehension, the collection of all canonical
coded rationals forms a coded set (`L2.exists_codedSet_isCodedRat`).

## Main definitions

* `TauCeti.SecondOrderArithmetic.L2.RatRep` and `L2.ratRepFormula`: signed rational
  representative predicate and its `Σ⁰₀` formula.
* `TauCeti.SecondOrderArithmetic.L2.RatEq` and `L2.ratEqFormula`: cross-multiplied rational
  equivalence predicate and its `Σ⁰₀` formula.
* `TauCeti.SecondOrderArithmetic.L2.RatLt` and `L2.RatLe`: cross-multiplied strict and non-strict
  order predicates on signed rational representatives.
* `TauCeti.SecondOrderArithmetic.L2.IsCodedRat` and `L2.isCodedRatFormula`: canonical coded
  rational predicate and its `Σ⁰₀` formula.

## Main results

* `TauCeti.SecondOrderArithmetic.L2.ratEq_trans`: transitivity of `L2.RatEq` for nonzero middle
  denominator.
* `TauCeti.SecondOrderArithmetic.L2.ratLt_congr`: `L2.RatLt` respects `L2.RatEq` in both arguments
  for positive denominators.
* `TauCeti.SecondOrderArithmetic.L2.IsCodedRat.eq_of_ratEq`: canonical representatives of
  equivalent triples coincide.
* `TauCeti.SecondOrderArithmetic.L2.isCodedRat_natRep`: the standard codes `((n, 0), 1)` of
  natural numbers (in particular `0` and `1`) are canonical.
* `TauCeti.SecondOrderArithmetic.L2.existsUnique_isCodedRat_ratEq`: unique canonical coded
  rational for any triple with positive denominator.
* `TauCeti.SecondOrderArithmetic.L2.exists_codedSet_isCodedRat`: the carrier of canonical coded
  rationals exists as a coded set in models of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀`
  comprehension.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.4.2.
-/

public section

universe u' u'' v' v'' w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-! ### Rational representatives and equivalence -/

/-- `q` represents the signed fraction `(a - b) / d` (`0 < d`) as the nested pair
`((a, b), d)` [S, II.4.2]. -/
def RatRep {N : Type w} [L2.Structure N] (q a b d : N) : Prop :=
  q = pair (pair a b) d ∧ lt zero d

theorem ratRep_def {N : Type w} [L2.Structure N] (q a b d : N) :
    RatRep q a b d ↔ q = pair (pair a b) d ∧ lt zero d :=
  (Iff.rfl)

/-- Equality of signed rational representatives `(a₁ - b₁) / d₁ = (a₂ - b₂) / d₂`, expressed
without subtraction as `a₁ · d₂ + b₂ · d₁ = a₂ · d₁ + b₁ · d₂` [S, II.4.2]. -/
def RatEq {N : Type w} [L2.Structure N] (a₁ b₁ d₁ a₂ b₂ d₂ : N) : Prop :=
  add (mul a₁ d₂) (mul b₂ d₁) = add (mul a₂ d₁) (mul b₁ d₂)

theorem ratEq_def {N : Type w} [L2.Structure N] (a₁ b₁ d₁ a₂ b₂ d₂ : N) :
    RatEq a₁ b₁ d₁ a₂ b₂ d₂ ↔ add (mul a₁ d₂) (mul b₂ d₁) = add (mul a₂ d₁) (mul b₁ d₂) :=
  (Iff.rfl)

/-- In a `CompatibleArith` structure, `L2.RatEq` agrees with
`a₁ * d₂ + b₂ * d₁ = a₂ * d₁ + b₁ * d₂`. -/
@[simp] theorem ratEq_iff {M : Type w} [Zero M] [One M] [Add M] [Mul M] [LT M]
    [CompatibleArith M] (a₁ b₁ d₁ a₂ b₂ d₂ : M) :
    RatEq a₁ b₁ d₁ a₂ b₂ d₂ ↔ a₁ * d₂ + b₂ * d₁ = a₂ * d₁ + b₁ * d₂ := by
  simp only [ratEq_def, add_eq, mul_eq]

/-- `L2.RatEq` is reflexive. -/
@[simp] theorem ratEq_refl {N : Type w} [L2.Structure N] (a b d : N) : RatEq a b d a b d :=
  (ratEq_def _ _ _ _ _ _).mpr rfl

/-- `L2.RatEq` is symmetric. -/
theorem ratEq_symm {N : Type w} [L2.Structure N] {a₁ b₁ d₁ a₂ b₂ d₂ : N}
    (h : RatEq a₁ b₁ d₁ a₂ b₂ d₂) : RatEq a₂ b₂ d₂ a₁ b₁ d₁ :=
  h.symm

/-- Strict order on signed rational representatives `(a₁ - b₁) / d₁ < (a₂ - b₂) / d₂`, expressed
without subtraction as `a₁ · d₂ + b₂ · d₁ < a₂ · d₁ + b₁ · d₂` [S, II.4.2]. -/
def RatLt {N : Type w} [L2.Structure N] (a₁ b₁ d₁ a₂ b₂ d₂ : N) : Prop :=
  lt (add (mul a₁ d₂) (mul b₂ d₁)) (add (mul a₂ d₁) (mul b₁ d₂))

theorem ratLt_def {N : Type w} [L2.Structure N] (a₁ b₁ d₁ a₂ b₂ d₂ : N) :
    RatLt a₁ b₁ d₁ a₂ b₂ d₂ ↔ lt (add (mul a₁ d₂) (mul b₂ d₁)) (add (mul a₂ d₁) (mul b₁ d₂)) :=
  (Iff.rfl)

/-- In a `CompatibleArith` structure, `L2.RatLt` agrees with
`a₁ * d₂ + b₂ * d₁ < a₂ * d₁ + b₁ * d₂`. -/
@[simp] theorem ratLt_iff {M : Type w} [Zero M] [One M] [Add M] [Mul M] [LT M]
    [CompatibleArith M] (a₁ b₁ d₁ a₂ b₂ d₂ : M) :
    RatLt a₁ b₁ d₁ a₂ b₂ d₂ ↔ a₁ * d₂ + b₂ * d₁ < a₂ * d₁ + b₁ * d₂ := by
  simp only [ratLt_def, add_eq, mul_eq, lt_iff]

/-- Non-strict order on signed rational representatives `(a₁ - b₁) / d₁ ≤ (a₂ - b₂) / d₂`,
expressed without subtraction as `a₁ · d₂ + b₂ · d₁ ≤ a₂ · d₁ + b₁ · d₂` [S, II.4.2]. -/
def RatLe {N : Type w} [L2.Structure N] (a₁ b₁ d₁ a₂ b₂ d₂ : N) : Prop :=
  le (add (mul a₁ d₂) (mul b₂ d₁)) (add (mul a₂ d₁) (mul b₁ d₂))

theorem ratLe_def {N : Type w} [L2.Structure N] (a₁ b₁ d₁ a₂ b₂ d₂ : N) :
    RatLe a₁ b₁ d₁ a₂ b₂ d₂ ↔ le (add (mul a₁ d₂) (mul b₂ d₁)) (add (mul a₂ d₁) (mul b₁ d₂)) :=
  (Iff.rfl)

/-- In a `CompatibleArith` partial order, `L2.RatLe` agrees with
`a₁ * d₂ + b₂ * d₁ ≤ a₂ * d₁ + b₁ * d₂`. -/
@[simp] theorem ratLe_iff {M : Type w} [Zero M] [One M] [Add M] [Mul M] [PartialOrder M]
    [CompatibleArith M] (a₁ b₁ d₁ a₂ b₂ d₂ : M) :
    RatLe a₁ b₁ d₁ a₂ b₂ d₂ ↔ a₁ * d₂ + b₂ * d₁ ≤ a₂ * d₁ + b₁ * d₂ := by
  simp only [ratLe_def, add_eq, mul_eq, le_iff]

theorem ratLe_iff_ratLt_or_ratEq {N : Type w} [L2.Structure N] (a₁ b₁ d₁ a₂ b₂ d₂ : N) :
    RatLe a₁ b₁ d₁ a₂ b₂ d₂ ↔ RatLt a₁ b₁ d₁ a₂ b₂ d₂ ∨ RatEq a₁ b₁ d₁ a₂ b₂ d₂ := by
  rw [ratLe_def, ratLt_def, ratEq_def, le_def]

/-- `q` is a canonical coded rational if it represents some signed fraction `(a - b) / d` with
`0 < d` and no strictly smaller code represents an equivalent fraction [S, II.4.2]. -/
def IsCodedRat {N : Type w} [L2.Structure N] (q : N) : Prop :=
  ∃ a b d : N, RatRep q a b d ∧
    ∀ q' a' b' d' : N, RatRep q' a' b' d' → RatEq a b d a' b' d' → ¬ lt q' q

theorem isCodedRat_def {N : Type w} [L2.Structure N] (q : N) :
    IsCodedRat q ↔
      ∃ a b d : N, RatRep q a b d ∧
        ∀ q' a' b' d' : N, RatRep q' a' b' d' → RatEq a b d a' b' d' → ¬ lt q' q :=
  (Iff.rfl)

section Properties

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- A code represents at most one triple `(a, b, d)`. -/
theorem RatRep.eq_of_ratRep {q a₁ b₁ d₁ a₂ b₂ d₂ : N}
    (h₁ : RatRep q a₁ b₁ d₁) (h₂ : RatRep q a₂ b₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by
  obtain ⟨hp, rfl⟩ := (pair_inj hB hI).mp (h₁.1.symm.trans h₂.1)
  obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp hp
  exact ⟨rfl, rfl, rfl⟩

/-- Every coordinate of a rational representative `q = ((a, b), d)` is strictly below `q + 1`. -/
theorem RatRep.lt_add_one {q a b d : N} (h : RatRep q a b d) :
    lt a (add q one) ∧ lt b (add q one) ∧ lt d (add q one) := by
  have h1 := h.1
  subst h1
  exact ⟨(lt_add_one_iff hB).mpr
      (le_trans hB hI (left_le_pair hB hI a b) (left_le_pair hB hI (pair a b) d)),
    (lt_add_one_iff hB).mpr
      (le_trans hB hI (right_le_pair hB hI a b) (left_le_pair hB hI (pair a b) d)),
    (lt_add_one_iff hB).mpr (right_le_pair hB hI (pair a b) d)⟩

/-- `L2.RatEq` is transitive whenever the middle denominator is nonzero. -/
theorem ratEq_trans {a₁ b₁ d₁ a₂ b₂ d₂ a₃ b₃ d₃ : N} (hd₂ : d₂ ≠ zero)
    (h₁₂ : RatEq a₁ b₁ d₁ a₂ b₂ d₂) (h₂₃ : RatEq a₂ b₂ d₂ a₃ b₃ d₃) :
    RatEq a₁ b₁ d₁ a₃ b₃ d₃ := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [ratEq_iff] at h₁₂ h₂₃ ⊢
  have hcancel :
      (a₁ * d₃ + b₃ * d₁) * d₂ + (a₂ * d₁ * d₃ + b₂ * d₁ * d₃) =
        (a₃ * d₁ + b₁ * d₃) * d₂ + (a₂ * d₁ * d₃ + b₂ * d₁ * d₃) :=
    calc
      (a₁ * d₃ + b₃ * d₁) * d₂ + (a₂ * d₁ * d₃ + b₂ * d₁ * d₃)
          = (a₁ * d₂ + b₂ * d₁) * d₃ + (a₂ * d₃ + b₃ * d₂) * d₁ := by
              simp only [_root_.add_mul]; ac_rfl
      _ = (a₂ * d₁ + b₁ * d₂) * d₃ + (a₃ * d₂ + b₂ * d₃) * d₁ := by
              rw [h₁₂, h₂₃]
      _ = (a₃ * d₁ + b₁ * d₃) * d₂ + (a₂ * d₁ * d₃ + b₂ * d₁ * d₃) := by
              simp only [_root_.add_mul]; ac_rfl
  have hmul : (a₁ * d₃ + b₃ * d₁) * d₂ = (a₃ * d₁ + b₁ * d₃) * d₂ :=
    add_right_cancel hB hI hcancel
  exact mul_right_cancel₀ hB hI hd₂ hmul

/-- `L2.RatLt` is irreflexive in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem ratLt_irrefl (a b d : N) : ¬ RatLt a b d a b d :=
  lt_irrefl hB hI _

/-- `L2.RatLt` respects `L2.RatEq` in both arguments for positive denominators. -/
theorem ratLt_congr {a₁ b₁ d₁ a₁' b₁' d₁' a₂ b₂ d₂ a₂' b₂' d₂' : N}
    (hd₁ : lt zero d₁) (hd₁' : lt zero d₁') (hd₂ : lt zero d₂) (hd₂' : lt zero d₂')
    (h₁ : RatEq a₁ b₁ d₁ a₁' b₁' d₁') (h₂ : RatEq a₂ b₂ d₂ a₂' b₂' d₂') :
    RatLt a₁ b₁ d₁ a₂ b₂ d₂ ↔ RatLt a₁' b₁' d₁' a₂' b₂' d₂' := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  rw [ratEq_iff] at h₁ h₂
  rw [ratLt_iff, ratLt_iff]
  have hp : (0 : N) < d₁' * d₂' :=
    mul_pos ((lt_iff _ _).mp (by rwa [zero_eq] at hd₁'))
      ((lt_iff _ _).mp (by rwa [zero_eq] at hd₂'))
  have hq : (0 : N) < d₁ * d₂ :=
    mul_pos ((lt_iff _ _).mp (by rwa [zero_eq] at hd₁))
      ((lt_iff _ _).mp (by rwa [zero_eq] at hd₂))
  have hid :
      (a₁ * d₂ + b₂ * d₁) * (d₁' * d₂') + (a₂' * d₁' + b₁' * d₂') * (d₁ * d₂) =
        (a₂ * d₁ + b₁ * d₂) * (d₁' * d₂') + (a₁' * d₂' + b₂' * d₁') * (d₁ * d₂) :=
    calc
      (a₁ * d₂ + b₂ * d₁) * (d₁' * d₂') + (a₂' * d₁' + b₁' * d₂') * (d₁ * d₂)
          = (a₁ * d₁' + b₁' * d₁) * (d₂ * d₂') + (a₂' * d₂ + b₂ * d₂') * (d₁ * d₁') := by
              simp only [_root_.add_mul]; ac_rfl
      _ = (a₁' * d₁ + b₁ * d₁') * (d₂ * d₂') + (a₂ * d₂' + b₂' * d₂) * (d₁ * d₁') := by
              rw [h₁, ← h₂]
      _ = (a₂ * d₁ + b₁ * d₂) * (d₁' * d₂') + (a₁' * d₂' + b₂' * d₁') * (d₁ * d₂) := by
              simp only [_root_.add_mul]; ac_rfl
  rw [← mul_lt_mul_iff_left₀ hp,
    ← _root_.add_lt_add_iff_right ((a₂' * d₁' + b₁' * d₂') * (d₁ * d₂)),
    hid, _root_.add_lt_add_iff_left, mul_lt_mul_iff_left₀ hq]

/-- `L2.RatLt` satisfies trichotomy modulo `L2.RatEq` in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
theorem ratLt_trichotomy (a₁ b₁ d₁ a₂ b₂ d₂ : N) :
    RatLt a₁ b₁ d₁ a₂ b₂ d₂ ∨ RatEq a₁ b₁ d₁ a₂ b₂ d₂ ∨ RatLt a₂ b₂ d₂ a₁ b₁ d₁ :=
  lt_trichotomy hB hI _ _

/-- Two canonical coded rationals representing equivalent triples are equal. -/
theorem IsCodedRat.eq_of_ratEq {q₁ q₂ a₁ b₁ d₁ a₂ b₂ d₂ : N}
    (h₁ : IsCodedRat q₁) (h₂ : IsCodedRat q₂)
    (hr₁ : RatRep q₁ a₁ b₁ d₁) (hr₂ : RatRep q₂ a₂ b₂ d₂)
    (heq : RatEq a₁ b₁ d₁ a₂ b₂ d₂) : q₁ = q₂ := by
  obtain ⟨a₁', b₁', d₁', hr₁', hmin₁⟩ := h₁
  obtain ⟨a₂', b₂', d₂', hr₂', hmin₂⟩ := h₂
  obtain ⟨rfl, rfl, rfl⟩ := hr₁.eq_of_ratRep hB hI hr₁'
  obtain ⟨rfl, rfl, rfl⟩ := hr₂.eq_of_ratRep hB hI hr₂'
  rcases lt_trichotomy hB hI q₁ q₂ with hlt | heq_q | hgt
  · exact absurd hlt (hmin₂ q₁ a₁ b₁ d₁ hr₁ (ratEq_symm heq))
  · exact heq_q
  · exact absurd hgt (hmin₁ q₂ a₂ b₂ d₂ hr₂ heq)

/-- The standard representative `((n, 0), 1)` of any element `n` is a canonical coded
rational. -/
theorem isCodedRat_natRep (n : N) : IsCodedRat (pair (pair n zero) one) := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  have := canonicallyOrderedAdd hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  refine ⟨n, zero, one, ⟨rfl, zero_lt_one hB hI⟩, fun q' a' b' d' hr' heq hlt => ?_⟩
  simp only [ratEq_iff, zero_eq, one_eq, _root_.mul_one, MulZeroClass.zero_mul,
    _root_.add_zero] at heq
  have hd_ge : (1 : N) ≤ d' :=
    (le_iff 1 d').mp (by
      rw [← one_eq]; exact (one_le_iff_ne_zero hB hI).mpr (ne_of_lt hB hI hr'.2).symm)
  have ha_ge : n ≤ a' := by
    rw [← heq]
    exact _root_.le_trans (le_mul_of_one_le_right _root_.zero_le hd_ge) le_self_add
  have hmono : ∀ {i j i' j' : N}, i ≤ i' → j ≤ j' → pair i j ≤ pair i' j' := fun hi hj => by
    rw [pair_eq, pair_eq]
    exact add_le_add (mul_self_le_mul_self _root_.zero_le (add_le_add hi hj)) hi
  rw [hr'.1, lt_iff, zero_eq, one_eq] at hlt
  exact not_lt_of_ge (hmono (hmono ha_ge _root_.zero_le) hd_ge) hlt

end Properties

/-! ### Bounded `Σ⁰₀` formulas -/

/-- Bounded `Σ⁰₀` formula expressing `L2.RatRep q a b d` on open terms. -/
def ratRepFormula {α : Type u'} {β : Type v'} {n s : ℕ} (q a b d : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  (q =' pairTerm (pairTerm a b) d : SecondOrder.BoundedFormula L2 α β n s) ⊓ ltFormula 0 d

theorem ratRepFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (q a b d : L2.Term (α ⊕ Fin n)) :
    (ratRepFormula (β := β) (s := s) q a b d) =
      ((q =' pairTerm (pairTerm a b) d : SecondOrder.BoundedFormula L2 α β n s) ⊓ ltFormula 0 d) :=
  (rfl)

@[simp] theorem subst_ratRepFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (q a b d : L2.Term (α ⊕ Fin n)) :
    (ratRepFormula q a b d : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      ratRepFormula (q.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (a.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (b.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (d.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [ratRepFormula_def, term_zero_def]

@[simp] theorem substBoundN_ratRepFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (q a b d : L2.Term (α ⊕ Fin m)) :
    (ratRepFormula q a b d : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      ratRepFormula (q.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (a.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (b.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (d.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [ratRepFormula_def, term_zero_def]

@[simp] theorem relabel_ratRepFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (q a b d : L2.Term (α ⊕ Fin n)) :
    (ratRepFormula q a b d : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      ratRepFormula (q.relabel (Sum.map f id)) (a.relabel (Sum.map f id))
        (b.relabel (Sum.map f id)) (d.relabel (Sum.map f id)) := by
  simp [ratRepFormula_def, term_zero_def, Term.relabel_eq_subst, Function.comp_def]

@[simp] theorem renameS_ratRepFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (q a b d : L2.Term (α ⊕ Fin n)) :
    (ratRepFormula q a b d : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      ratRepFormula q a b d := by
  simp [ratRepFormula_def]

@[simp] theorem isSigma00_ratRepFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (q a b d : L2.Term (α ⊕ Fin n)) :
    (ratRepFormula (β := β) (s := s) q a b d).IsSigma00 := by
  rw [ratRepFormula_def]
  simp

@[simp] theorem realize_ratRepFormula {α : Type u'} {β : Type v'} {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (q a b d : L2.Term (α ⊕ Fin n)) :
    (ratRepFormula q a b d).Realize M v xs V Xs ↔
      RatRep (q.realize (Sum.elim v xs)) (a.realize (Sum.elim v xs))
        (b.realize (Sum.elim v xs)) (d.realize (Sum.elim v xs)) := by
  simp [ratRepFormula_def, ratRep_def]

/-- Bounded `Σ⁰₀` formula expressing `L2.RatEq a₁ b₁ d₁ a₂ b₂ d₂` on open terms. -/
def ratEqFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (a₁ b₁ d₁ a₂ b₂ d₂ : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  ((a₁ * d₂ + b₂ * d₁) =' (a₂ * d₁ + b₁ * d₂) : SecondOrder.BoundedFormula L2 α β n s)

theorem ratEqFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (a₁ b₁ d₁ a₂ b₂ d₂ : L2.Term (α ⊕ Fin n)) :
    (ratEqFormula (β := β) (s := s) a₁ b₁ d₁ a₂ b₂ d₂) =
      ((a₁ * d₂ + b₂ * d₁) =' (a₂ * d₁ + b₁ * d₂) : SecondOrder.BoundedFormula L2 α β n s) :=
  (rfl)

@[simp] theorem subst_ratEqFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (a₁ b₁ d₁ a₂ b₂ d₂ : L2.Term (α ⊕ Fin n)) :
    (ratEqFormula a₁ b₁ d₁ a₂ b₂ d₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      ratEqFormula (a₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (b₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (d₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (a₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (b₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (d₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [ratEqFormula_def, term_add_def, term_mul_def]

@[simp] theorem substBoundN_ratEqFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (a₁ b₁ d₁ a₂ b₂ d₂ : L2.Term (α ⊕ Fin m)) :
    (ratEqFormula a₁ b₁ d₁ a₂ b₂ d₂ : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      ratEqFormula (a₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (b₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (d₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (a₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (b₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (d₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [ratEqFormula_def, term_add_def, term_mul_def]

@[simp] theorem relabel_ratEqFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (a₁ b₁ d₁ a₂ b₂ d₂ : L2.Term (α ⊕ Fin n)) :
    (ratEqFormula a₁ b₁ d₁ a₂ b₂ d₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      ratEqFormula (a₁.relabel (Sum.map f id)) (b₁.relabel (Sum.map f id))
        (d₁.relabel (Sum.map f id)) (a₂.relabel (Sum.map f id))
        (b₂.relabel (Sum.map f id)) (d₂.relabel (Sum.map f id)) := by
  simp [ratEqFormula_def, term_add_def, term_mul_def, Term.relabel_eq_subst, Function.comp_def]

@[simp] theorem renameS_ratEqFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (a₁ b₁ d₁ a₂ b₂ d₂ : L2.Term (α ⊕ Fin n)) :
    (ratEqFormula a₁ b₁ d₁ a₂ b₂ d₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      ratEqFormula a₁ b₁ d₁ a₂ b₂ d₂ := by
  simp [ratEqFormula_def]

@[simp] theorem isSigma00_ratEqFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (a₁ b₁ d₁ a₂ b₂ d₂ : L2.Term (α ⊕ Fin n)) :
    (ratEqFormula (β := β) (s := s) a₁ b₁ d₁ a₂ b₂ d₂).IsSigma00 := by
  rw [ratEqFormula_def]
  simp

@[simp] theorem realize_ratEqFormula {α : Type u'} {β : Type v'} {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (a₁ b₁ d₁ a₂ b₂ d₂ : L2.Term (α ⊕ Fin n)) :
    (ratEqFormula a₁ b₁ d₁ a₂ b₂ d₂).Realize M v xs V Xs ↔
      RatEq (a₁.realize (Sum.elim v xs)) (b₁.realize (Sum.elim v xs))
        (d₁.realize (Sum.elim v xs)) (a₂.realize (Sum.elim v xs))
        (b₂.realize (Sum.elim v xs)) (d₂.realize (Sum.elim v xs)) := by
  simp [ratEqFormula_def, ratEq_def]

private def isCanonRatRepFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (q a b d : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  ratRepFormula q a b d ⊓
    allLtN q
      (allLtN (&(Fin.last n) + 1)
        (allLtN (&(Fin.last n).castSucc + 1)
          (allLtN (&(Fin.last n).castSucc.castSucc + 1)
            (ratRepFormula (&(Fin.last n).castSucc.castSucc.castSucc)
                (&(Fin.last (n + 1)).castSucc.castSucc)
                (&(Fin.last (n + 2)).castSucc)
                (&(Fin.last (n + 3))) ⟹
              ∼(ratEqFormula (a.liftAt 4 n) (b.liftAt 4 n) (d.liftAt 4 n)
                  (&(Fin.last (n + 1)).castSucc.castSucc)
                  (&(Fin.last (n + 2)).castSucc)
                  (&(Fin.last (n + 3))))))))

private theorem subst_isCanonRatRepFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (q a b d : L2.Term (α ⊕ Fin n)) :
    (isCanonRatRepFormula q a b d : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      isCanonRatRepFormula (q.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (a.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (b.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (d.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isCanonRatRepFormula, term_one_def, term_add_def, Term.subst_liftAt]

private theorem substBoundN_isCanonRatRepFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (q a b d : L2.Term (α ⊕ Fin m)) :
    (isCanonRatRepFormula q a b d : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      isCanonRatRepFormula (q.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (a.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (b.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (d.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isCanonRatRepFormula, term_one_def, term_add_def, Term.liftAt_add_one 3,
    Term.liftAt_add_one 2, Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

private theorem relabel_isCanonRatRepFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (q a b d : L2.Term (α ⊕ Fin n)) :
    (isCanonRatRepFormula q a b d : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      isCanonRatRepFormula (q.relabel (Sum.map f id)) (a.relabel (Sum.map f id))
        (b.relabel (Sum.map f id)) (d.relabel (Sum.map f id)) := by
  simp only [isCanonRatRepFormula, SecondOrder.BoundedFormula.relabel_inf, relabel_ratRepFormula,
    relabel_allLtN, SecondOrder.BoundedFormula.relabel_imp, SecondOrder.BoundedFormula.relabel_not,
    relabel_ratEqFormula, term_one_def, term_add_def, Term.relabel_eq_subst,
    Term.subst_functions_apply₂, Term.subst_constants, Term.subst, Function.comp_apply,
    Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst]
  rw [Term.relabel_liftAt 4 n f a, Term.relabel_liftAt 4 n f b, Term.relabel_liftAt 4 n f d]

private theorem renameS_isCanonRatRepFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (q a b d : L2.Term (α ⊕ Fin n)) :
    (isCanonRatRepFormula q a b d : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      isCanonRatRepFormula q a b d := by
  simp [isCanonRatRepFormula]

private theorem isSigma00_isCanonRatRepFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (q a b d : L2.Term (α ⊕ Fin n)) :
    (isCanonRatRepFormula (β := β) (s := s) q a b d).IsSigma00 := by
  rw [isCanonRatRepFormula]
  simp

private theorem realize_isCanonRatRepFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (q a b d : L2.Term (α ⊕ Fin n)) :
    (isCanonRatRepFormula q a b d).Realize M v xs V Xs ↔
      RatRep (q.realize (Sum.elim v xs)) (a.realize (Sum.elim v xs))
          (b.realize (Sum.elim v xs)) (d.realize (Sum.elim v xs)) ∧
        ∀ q' a' b' d' : N, RatRep q' a' b' d' →
          RatEq (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs))
            (d.realize (Sum.elim v xs)) a' b' d' →
          ¬ lt q' (q.realize (Sum.elim v xs)) := by
  simp only [isCanonRatRepFormula, SecondOrder.BoundedFormula.realize_inf, realize_ratRepFormula,
    realize_allLtN, SecondOrder.BoundedFormula.realize_imp, SecondOrder.BoundedFormula.realize_not,
    realize_ratEqFormula, realize_add, realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 4), Fin.snoc_comp_castAdd (m := 3),
    Fin.snoc_comp_castAdd (m := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h q' a' b' d' hr' heq hlt
    obtain ⟨ha, hb, hd⟩ := hr'.lt_add_one hB hI
    exact h q' hlt a' ha b' hb d' hd hr' heq
  · intro h q' hlt a' _ b' _ d' _ hr' heq
    exact h q' a' b' d' hr' heq hlt

/-- Bounded `Σ⁰₀` formula expressing `L2.IsCodedRat q` on an open term `q`. -/
def isCodedRatFormula {α : Type u'} {β : Type v'} {n s : ℕ} (q : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  exLtN (q + 1)
    (exLtN (q.liftAt 1 n + 1)
      (exLtN (q.liftAt 2 n + 1)
        (isCanonRatRepFormula (q.liftAt 3 n)
          (&(Fin.last n).castSucc.castSucc)
          (&(Fin.last (n + 1)).castSucc)
          (&(Fin.last (n + 2))))))

theorem isCodedRatFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (q : L2.Term (α ⊕ Fin n)) :
    (isCodedRatFormula (β := β) (s := s) q) =
      exLtN (q + 1)
        (exLtN (q.liftAt 1 n + 1)
          (exLtN (q.liftAt 2 n + 1)
            (ratRepFormula (q.liftAt 3 n)
                (&(Fin.last n).castSucc.castSucc)
                (&(Fin.last (n + 1)).castSucc)
                (&(Fin.last (n + 2))) ⊓
              allLtN (q.liftAt 3 n)
                (allLtN (&(Fin.last (n + 3)) + 1)
                  (allLtN (&(Fin.last (n + 3)).castSucc + 1)
                    (allLtN (&(Fin.last (n + 3)).castSucc.castSucc + 1)
                      (ratRepFormula (&(Fin.last (n + 3)).castSucc.castSucc.castSucc)
                          (&(Fin.last (n + 3 + 1)).castSucc.castSucc)
                          (&(Fin.last (n + 3 + 2)).castSucc)
                          (&(Fin.last (n + 3 + 3))) ⟹
                        ∼(ratEqFormula
                            ((&(Fin.last n).castSucc.castSucc :
                              L2.Term (α ⊕ Fin (n + 3))).liftAt 4 (n + 3))
                            ((&(Fin.last (n + 1)).castSucc :
                              L2.Term (α ⊕ Fin (n + 3))).liftAt 4 (n + 3))
                            ((&(Fin.last (n + 2)) :
                              L2.Term (α ⊕ Fin (n + 3))).liftAt 4 (n + 3))
                            (&(Fin.last (n + 3 + 1)).castSucc.castSucc)
                            (&(Fin.last (n + 3 + 2)).castSucc)
                            (&(Fin.last (n + 3 + 3))))))))))) :=
  (rfl)

@[simp] theorem subst_isCodedRatFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (q : L2.Term (α ⊕ Fin n)) :
    (isCodedRatFormula q : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      isCodedRatFormula (q.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isCodedRatFormula, subst_isCanonRatRepFormula, term_one_def, term_add_def,
    Term.subst_liftAt]

@[simp] theorem substBoundN_isCodedRatFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (q : L2.Term (α ⊕ Fin m)) :
    (isCodedRatFormula q : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      isCodedRatFormula (q.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isCodedRatFormula, substBoundN_isCanonRatRepFormula, term_one_def, term_add_def,
    Term.liftAt_add_one 2, Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_isCodedRatFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (q : L2.Term (α ⊕ Fin n)) :
    (isCodedRatFormula q : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      isCodedRatFormula (q.relabel (Sum.map f id)) := by
  simp only [isCodedRatFormula, relabel_exLtN, relabel_isCanonRatRepFormula,
    term_one_def, term_add_def, Term.relabel_eq_subst, Term.subst_functions_apply₂,
    Term.subst_constants, Term.subst, Function.comp_apply, Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst]
  rw [Term.relabel_liftAt 1 n f q, Term.relabel_liftAt 2 n f q, Term.relabel_liftAt 3 n f q]

@[simp] theorem renameS_isCodedRatFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (q : L2.Term (α ⊕ Fin n)) :
    (isCodedRatFormula q : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      isCodedRatFormula q := by
  simp [isCodedRatFormula, renameS_isCanonRatRepFormula]

@[simp] theorem isSigma00_isCodedRatFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (q : L2.Term (α ⊕ Fin n)) :
    (isCodedRatFormula (β := β) (s := s) q).IsSigma00 := by
  rw [isCodedRatFormula]
  simp [isSigma00_isCanonRatRepFormula]

/-- `isCodedRatFormula` realizes `L2.IsCodedRat` in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
@[simp] theorem realize_isCodedRatFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (q : L2.Term (α ⊕ Fin n)) :
    (isCodedRatFormula q).Realize M v xs V Xs ↔ IsCodedRat (q.realize (Sum.elim v xs)) := by
  simp only [isCodedRatFormula, isCodedRat_def, realize_exLtN,
    realize_isCanonRatRepFormula hB hI, realize_add, realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc, Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Term.realize_liftAt_self (k := 3), Fin.snoc_comp_castAdd (m := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  constructor
  · rintro ⟨a, -, b, -, d, -, hr, hmin⟩
    exact ⟨a, b, d, hr, hmin⟩
  · rintro ⟨a, b, d, hr, hmin⟩
    obtain ⟨ha, hb, hd⟩ := hr.lt_add_one hB hI
    exact ⟨a, ha, b, hb, d, hd, hr, hmin⟩

/-! ### Canonicalization and coded-set existence -/

section Existence

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Every triple `(a, b, d)` with `0 < d` has a unique canonical coded rational in its
`L2.RatEq`-equivalence class [S, II.4.2]. -/
theorem existsUnique_isCodedRat_ratEq (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {a b d : N} (hd : lt zero d) :
    ∃! q : N, IsCodedRat q ∧ ∃ a' b' d' : N, RatRep q a' b' d' ∧ RatEq a' b' d' a b d := by
  let P : N → Prop := fun q => ∃ a' b' d' : N, RatRep q a' b' d' ∧ RatEq a' b' d' a b d
  let φ : BareFormula L2 4 0 :=
    exLtN (&3 + 1)
      (exLtN (&3 + 1)
        (exLtN (&3 + 1)
          (ratRepFormula (&3) (&4) (&5) (&6) ⊓ ratEqFormula (&4) (&5) (&6) (&0) (&1) (&2))))
  have hφ : ∀ q : N, φ.Realize M (Fin.snoc ![a, b, d] q) Fin.elim0 ↔ P q := by
    intro q
    simp only [φ, P, BareFormula.Realize, realize_exLtN, SecondOrder.BoundedFormula.realize_inf,
      realize_ratRepFormula, realize_ratEqFormula, realize_add, realize_one,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr]
    constructor
    · rintro ⟨a', -, b', -, d', -, hr, heq⟩
      exact ⟨a', b', d', hr, heq⟩
    · rintro ⟨a', b', d', hr, heq⟩
      obtain ⟨ha', hb', hd'⟩ := hr.lt_add_one hB hI
      exact ⟨a', ha', b', hb', d', hd', hr, heq⟩
  obtain ⟨q, ⟨a', b', d', hr, heq⟩, hmin⟩ :=
    exists_least_of_models_sigma0kInd hB hI φ (.of_isSigma00 (by simp [φ])) ![a, b, d] Fin.elim0 hφ
      ⟨pair (pair a b) d, a, b, d, ⟨rfl, hd⟩, ratEq_refl a b d⟩
  have hq : IsCodedRat q :=
    ⟨a', b', d', hr, fun q' a'' b'' d'' hr' heq' hlt =>
      hmin q' hlt ⟨a'', b'', d'', hr',
        ratEq_trans hB hI (ne_of_lt hB hI hr.2).symm (ratEq_symm heq') heq⟩⟩
  refine ⟨q, ⟨hq, a', b', d', hr, heq⟩, fun q₁ ⟨hq₁, a₁, b₁, d₁, hr₁, heq₁⟩ => ?_⟩
  have heq₁' : RatEq a₁ b₁ d₁ a' b' d' :=
    ratEq_trans hB hI (ne_of_lt hB hI hd).symm heq₁ (ratEq_symm heq)
  exact hq₁.eq_of_ratEq hB hI hq hr₁ hr heq₁'

/-- In any model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension, the canonical coded
rationals form a coded set [S, II.4.2]. -/
theorem exists_codedSet_isCodedRat (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) : ∃ Q : CodedSet M, ∀ q : N, q ∈ Q ↔ IsCodedRat q := by
  let φ : BareFormula L2 1 0 := isCodedRatFormula (&0)
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨Q, hQ⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
  exact ⟨Q, fun q => by simpa [φ, realize_isCodedRatFormula hB hI, Fin.snoc_zero] using hQ q⟩

end Existence

end TauCeti.SecondOrderArithmetic.L2
