/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Arithmetic
import TauCeti.ModelTheory.Semantics
import Mathlib.Tactic.Ring

/-!
# Quadratic pairing in models of second-order arithmetic

The polynomial `(x + y)² + x` codes pairs in the number domain of a model of recursive
comprehension. Both coordinates are bounded by their code, and distinct pairs have distinct
codes. These facts allow number quantifiers over coordinates to be bounded, as required for
finite-set and sequence coding. The polynomial is not surjective; decoding must check that a
number is a pair code.

This file provides the term `L2.pairTerm`, its interpretation `L2.pair`, and bounded formulas
for decoding pairs, including a bounded existential combinator that retains the decoding guard.
The arithmetic results use only the basic arithmetic axioms and bounded induction.

The pairing convention follows S. G. Simpson, *Subsystems of Second Order Arithmetic*,
2nd ed., Cambridge University Press, 2009, Definition II.2.2.
-/

public section

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

universe u v w

/-- The quadratic pairing polynomial as a term of the language of arithmetic. -/
def pairTerm {α : Type u} (x y : L2.Term α) : L2.Term α :=
  (x + y) * (x + y) + x

/-- The defining polynomial for the pairing term. -/
theorem pairTerm_def {α : Type u} (x y : L2.Term α) :
    pairTerm x y = (x + y) * (x + y) + x :=
  (rfl)

/-- Substitution commutes with the pairing term. -/
@[simp] theorem subst_pairTerm {α : Type u} {γ : Type v} (σ : α → L2.Term γ)
    (x y : L2.Term α) :
    (pairTerm x y).subst σ = pairTerm (x.subst σ) (y.subst σ) := by
  simp [pairTerm, term_add_def, term_mul_def]

/-- Relabeling variables commutes with the pairing term. -/
@[simp] theorem relabel_pairTerm {α : Type u} {γ : Type v} (f : α → γ) (x y : L2.Term α) :
    (pairTerm x y).relabel f = pairTerm (x.relabel f) (y.relabel f) := by
  simp only [Term.relabel_eq_subst, subst_pairTerm]

/-- The quadratic pairing polynomial interpreted in an arithmetic structure. -/
def pair {N : Type w} [L2.Structure N] (x y : N) : N :=
  add (mul (add x y) (add x y)) x

/-- The defining polynomial for interpreted pairing. -/
theorem pair_def {N : Type w} [L2.Structure N] (x y : N) :
    pair x y = add (mul (add x y) (add x y)) x :=
  (rfl)

/-- Interpreting the pairing term gives the interpreted pairing polynomial. -/
@[simp] theorem realize_pairTerm {N : Type w} [L2.Structure N] {α : Type u}
    (v : α → N) (x y : L2.Term α) :
    (pairTerm x y).realize v = pair (x.realize v) (y.realize v) := by
  simp [pairTerm, pair_def]

/-- In a compatible arithmetic structure, pairing is the usual polynomial. -/
@[simp] theorem pair_eq {N : Type w} [Semiring N] [LT N] [CompatibleArith N] (x y : N) :
    pair x y = (x + y) ^ 2 + x := by
  simp [pair_def, pow_two]

/-- Bounded existential quantification over the two coordinates of a pair code `z`.
The last two number variables of `φ` are its decoded coordinates, in that order. The equality
guard excludes numbers outside the range of the quadratic pairing polynomial. -/
def exPair {α : Type u} {β : Type v} {n s : ℕ} (z : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 2) s) : BoundedFormula L2 α β n s :=
  exLtN (z + 1) (exLtN ((z + 1).liftAt 1 n)
    ((pairTerm (&((Fin.last n).castSucc)) (&(Fin.last (n + 1))) ='
      ((z.liftAt 1 n).liftAt 1 (n + 1))) ⊓ φ))

/-- The guarded bounded quantifiers defining pair decoding. -/
theorem exPair_def {α : Type u} {β : Type v} {n s : ℕ} (z : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 2) s) :
    exPair z φ = exLtN (z + 1) (exLtN ((z + 1).liftAt 1 n)
      ((pairTerm (&((Fin.last n).castSucc)) (&(Fin.last (n + 1))) ='
        ((z.liftAt 1 n).liftAt 1 (n + 1))) ⊓ φ)) :=
  (rfl)

/-- Free number-variable substitution commutes with pair decoding. -/
@[simp] theorem subst_exPair {α : Type u} {γ : Type*} {β : Type v} {n s : ℕ}
    (σ : α → L2.Term γ) (z : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 2) s) :
    (exPair z φ).subst σ =
      exPair (z.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (φ.subst σ) := by
  simp [exPair_def, Term.subst_liftAt, term_add_def, term_one_def]

/-- Bound number-variable substitution lifts twice through the decoded coordinates. -/
@[simp] theorem substBoundN_exPair {α : Type u} {β : Type v} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (z : L2.Term (α ⊕ Fin m))
    (φ : BoundedFormula L2 α β (m + 2) s) :
    (exPair z φ).substBoundN σ =
      exPair (z.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBoundN (Term.liftSubst (Term.liftSubst σ))) := by
  simp [exPair_def, Term.subst_liftAt_one_self_liftSubst, term_add_def, term_one_def]

/-- Relabeling free variables commutes with pair decoding. -/
@[simp] theorem relabel_exPair {α : Type u} {γ : Type*} {β : Type v} {δ : Type*}
    {n s : ℕ} (f : α → γ) (g : β → δ) (z : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 2) s) :
    (exPair z φ).relabel f g = exPair (z.relabel (Sum.map f id)) (φ.relabel f g) := by
  simp [exPair_def, Term.liftAt_one_self, term_add_def, term_one_def,
    Term.relabel_eq_subst]

/-- Renaming bound set variables commutes with pair decoding. -/
@[simp] theorem renameS_exPair {α : Type u} {β : Type v} {n s s' : ℕ}
    (τ : Fin s → Fin s') (z : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 2) s) :
    (exPair z φ).renameS τ = exPair z (φ.renameS τ) := by
  simp [exPair_def]

/-- Decoding a pair preserves the absence of set quantifiers. -/
@[simp] theorem isSetQF_exPair_iff {α : Type u} {β : Type v} {n s : ℕ}
    (z : L2.Term (α ⊕ Fin n)) (φ : BoundedFormula L2 α β (n + 2) s) :
    (exPair z φ).IsSetQF ↔ φ.IsSetQF := by
  simp [exPair_def]

/-- Decoding a pair preserves boundedness of formulas. -/
@[simp] theorem isSigma00_exPair_iff {α : Type u} {β : Type v} {n s : ℕ}
    (z : L2.Term (α ⊕ Fin n)) (φ : BoundedFormula L2 α β (n + 2) s) :
    (exPair z φ).IsSigma00 ↔ φ.IsSigma00 := by
  simp [exPair]

/-- The semantics of bounded pair decoding, without any arithmetic axioms. -/
theorem realize_exPair_bounded {α : Type u} {β : Type v} {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (z : L2.Term (α ⊕ Fin n)) (φ : BoundedFormula L2 α β (n + 2) s) :
    (exPair z φ).Realize M v xs V Xs ↔
      ∃ x, lt x (add (z.realize (Sum.elim v xs)) one) ∧
        ∃ y, lt y (add (z.realize (Sum.elim v xs)) one) ∧
          pair x y = z.realize (Sum.elim v xs) ∧
            φ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs := by
  simp only [exPair, realize_exLtN, realize_add, realize_one,
    SecondOrder.BoundedFormula.realize_inf, SecondOrder.BoundedFormula.realize_equal,
    realize_pairTerm, Term.realize_liftAt_one_snoc, Term.realize_var, Function.comp_apply,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]

/-- A bounded formula testing whether a number is a quadratic pair code. -/
def isPairFormula {α : Type u} {β : Type v} {n s : ℕ} (z : L2.Term (α ⊕ Fin n)) :
    BoundedFormula L2 α β n s :=
  exPair z ⊤

/-- The pair-code test is pair decoding with a trivial matrix. -/
theorem isPairFormula_def {α : Type u} {β : Type v} {n s : ℕ}
    (z : L2.Term (α ⊕ Fin n)) :
    (isPairFormula z : BoundedFormula L2 α β n s) = exPair z ⊤ :=
  (rfl)

/-- Free number-variable substitution commutes with the pair-code test. -/
@[simp] theorem subst_isPairFormula {α : Type u} {γ : Type*} {β : Type v} {n s : ℕ}
    (σ : α → L2.Term γ) (z : L2.Term (α ⊕ Fin n)) :
    (isPairFormula z : BoundedFormula L2 α β n s).subst σ =
      isPairFormula (z.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isPairFormula_def]

/-- Bound number-variable substitution commutes with the pair-code test. -/
@[simp] theorem substBoundN_isPairFormula {α : Type u} {β : Type v} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (z : L2.Term (α ⊕ Fin m)) :
    (isPairFormula z : BoundedFormula L2 α β m s).substBoundN σ =
      isPairFormula (z.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isPairFormula_def]

/-- Relabeling free variables commutes with the pair-code test. -/
@[simp] theorem relabel_isPairFormula {α : Type u} {γ : Type*} {β : Type v} {δ : Type*}
    {n s : ℕ} (f : α → γ) (g : β → δ) (z : L2.Term (α ⊕ Fin n)) :
    (isPairFormula z : BoundedFormula L2 α β n s).relabel f g =
      isPairFormula (z.relabel (Sum.map f id)) := by
  simp [isPairFormula_def]

/-- Renaming bound set variables leaves the pair-code test unchanged. -/
@[simp] theorem renameS_isPairFormula {α : Type u} {β : Type v} {n s s' : ℕ}
    (τ : Fin s → Fin s') (z : L2.Term (α ⊕ Fin n)) :
    (isPairFormula z : BoundedFormula L2 α β n s).renameS τ = isPairFormula z := by
  simp [isPairFormula_def]

/-- The pair-code test has no set quantifiers. -/
@[simp] theorem isSetQF_isPairFormula {α : Type u} {β : Type v} {n s : ℕ}
    (z : L2.Term (α ⊕ Fin n)) : (isPairFormula (β := β) (s := s) z).IsSetQF := by
  simp [isPairFormula_def]

/-- The pair-code test is bounded. -/
@[simp] theorem isSigma00_isPairFormula {α : Type u} {β : Type v} {n s : ℕ}
    (z : L2.Term (α ⊕ Fin n)) : (isPairFormula (β := β) (s := s) z).IsSigma00 := by
  simp [isPairFormula]

section Arithmetic

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- The sum of the two coordinates is bounded by the pair code. -/
theorem add_le_pair (x y : N) : le (add x y) (pair x y) := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  let := isStrictOrderedRing hB hI
  let := canonicallyOrderedAdd hB hI
  let : CompatibleArith N := compatibleArithOfStructure
  have hs : x + y = 0 ∨ 1 ≤ x + y := by
    by_cases h : x + y = 0
    · exact Or.inl h
    · refine Or.inr ?_
      have hp := (add_one_le_iff hB hI).mpr (zero_lt_of_ne_zero hB hI h)
      simpa using hp
  rw [le_iff, add_eq, pair_eq]
  rcases hs with hs | hs
  · simp [hs]
  · exact (le_self_pow₀ hs two_ne_zero).trans le_self_add

/-- The first coordinate is bounded by its pair code. -/
theorem left_le_pair (x y : N) : le x (pair x y) :=
  le_trans hB hI (le_add_right hB hI x y) (add_le_pair hB hI x y)

/-- The second coordinate is bounded by its pair code. -/
theorem right_le_pair (x y : N) : le y (pair x y) :=
  le_trans hB hI (le_add_left hB hI x y) (add_le_pair hB hI x y)

/-- Codes from a smaller coordinate sum precede every code from a larger sum. -/
theorem pair_lt_pair_of_add_lt_add {x y x' y' : N} (h : lt (add x y) (add x' y')) :
    lt (pair x y) (pair x' y') := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  let := isStrictOrderedRing hB hI
  let := canonicallyOrderedAdd hB hI
  let : CompatibleArith N := compatibleArithOfStructure
  have hs := (add_one_le_iff hB hI).mpr h
  simp only [le_iff, add_eq, one_eq] at hs
  rw [lt_iff, pair_eq, pair_eq, pow_two, pow_two]
  calc
    (x + y) * (x + y) + x ≤ (x + y) * (x + y) + (x + y) :=
      _root_.add_le_add _root_.le_rfl _root_.le_self_add
    _ = (x + y) * (x + y + 1) := by ring
    _ < (x + y + 1) * (x + y + 1) :=
      _root_.mul_lt_mul_of_pos_right (_root_.lt_add_one _)
        (_root_.add_pos_of_nonneg_of_pos _root_.zero_le _root_.zero_lt_one)
    _ ≤ (x' + y') * (x' + y') := mul_self_le_mul_self _root_.zero_le hs
    _ ≤ (x' + y') * (x' + y') + x' := le_self_add

/-- Quadratic pairing is injective in both coordinates in every model of bounded induction. -/
theorem pair_inj (x y x' y' : N) :
    pair x y = pair x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hs : add x y = add x' y' := by
    rcases lt_trichotomy hB hI (add x y) (add x' y') with hlt | heq | hgt
    · exact False.elim (ne_of_lt hB hI (pair_lt_pair_of_add_lt_add hB hI hlt) h)
    · exact heq
    · exact False.elim (ne_of_lt hB hI (pair_lt_pair_of_add_lt_add hB hI hgt) h.symm)
  have hx : x = x' := by
    rw [pair_def, pair_def, hs] at h
    exact add_left_cancel hB hI h
  exact ⟨hx, add_left_cancel hB hI (hx ▸ hs)⟩

/-- The map from ordered pairs to quadratic codes is injective. -/
theorem pair_injective : Function.Injective (fun p : N × N => pair p.1 p.2) := by
  intro p q h
  exact Prod.ext ((pair_inj hB hI _ _ _ _).mp h).1
    ((pair_inj hB hI _ _ _ _).mp h).2

/-- In a model of bounded induction, pair decoding needs no additional coordinate bounds. -/
@[simp] theorem realize_exPair {α : Type u} {β : Type v} {n s : ℕ} {v : α → N}
    {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (z : L2.Term (α ⊕ Fin n)) (φ : BoundedFormula L2 α β (n + 2) s) :
    (exPair z φ).Realize M v xs V Xs ↔
      ∃ x y, pair x y = z.realize (Sum.elim v xs) ∧
        φ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs := by
  rw [realize_exPair_bounded]
  refine ⟨fun ⟨x, _, y, _, h, hφ⟩ => ⟨x, y, h, hφ⟩, ?_⟩
  rintro ⟨x, y, h, hφ⟩
  exact ⟨x, (lt_add_one_iff hB).mpr (h ▸ left_le_pair hB hI x y),
    y, (lt_add_one_iff hB).mpr (h ▸ right_le_pair hB hI x y), h, hφ⟩

/-- The pair-code test holds exactly on the range of quadratic pairing. -/
@[simp] theorem realize_isPairFormula {α : Type u} {β : Type v} {n s : ℕ} {v : α → N}
    {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (z : L2.Term (α ⊕ Fin n)) :
    (isPairFormula z).Realize M v xs V Xs ↔
      ∃ x y, pair x y = z.realize (Sum.elim v xs) := by
  simp only [isPairFormula, realize_exPair hB hI, SecondOrder.BoundedFormula.realize_top, and_true]

/-- Bounded comprehension supplies pair codes satisfying any bounded formula with parameters.
The last three number variables of `φ` are the code and its two coordinates. -/
theorem exists_pairSet_of_isSigma00 (hCA : M ⊨ sigma0kCA 0) {n s : ℕ}
    {φ : BareFormula L2 (n + 1 + 2) s} (hφ : φ.IsSigma00)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) :
    ∃ P : CodedSet M, ∀ z, z ∈ P ↔ ∃ x y, pair x y = z ∧
      φ.Realize M (Fin.snoc (Fin.snoc (Fin.snoc ρ z) x) y) σ := by
  have hψ := (models_sigma0kCA_iff.mp hCA) n s
    (exPair (&(Fin.last n)) φ) (.sigma00 (by simpa using hφ))
  obtain ⟨P, hP⟩ := (M.satisfies_caInstance _).mp hψ ρ σ
  refine ⟨P, fun z => ?_⟩
  simpa only [BareFormula.Realize, realize_exPair hB hI,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last] using hP z

end Arithmetic

end TauCeti.SecondOrderArithmetic.L2
