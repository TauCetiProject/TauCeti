/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Arithmetic
import TauCeti.ModelTheory.Semantics

/-!
# Quadratic pairing in models of `RCA₀`

This file defines the quadratic pairing term `L2.pairTerm i j := (i + j) * (i + j) + i` in the
language `L₂` of second-order arithmetic and its semantic interpretation `L2.pair i j` in any
`L2.Structure` [S, II.2.2].

In any model of the basic axioms and `Σ⁰₀` induction, `L2.pair` dominates both arguments
(`L2.left_le_pair`, `L2.right_le_pair`), is strictly monotone in the sum `i + j`
(`L2.pair_lt_pair_of_add_lt_add`), and is injective (`L2.pair_inj`). This pairing map is not
surjective (for example `3` is not in its image over `ℕ`), but because it is given by an `L₂`-term
and dominates its coordinates, testing whether a given code represents a pair and quantifying over
the possible coordinates of a bounded pair code are bounded (`Σ⁰₀`) operations.

## Main definitions

* `TauCeti.SecondOrderArithmetic.L2.pairTerm`: the quadratic pairing term `(i + j) * (i + j) + i`.
* `TauCeti.SecondOrderArithmetic.L2.pair`: its interpretation in an `L2.Structure`.

## Main results

* `TauCeti.SecondOrderArithmetic.L2.left_le_pair`, `L2.right_le_pair`, and
  `L2.lt_add_one_of_eq_pair_pair`: `i ≤ (i, j)`, `j ≤ (i, j)`, and every coordinate of a nested
  pair `c = (k, (m, n))` lies strictly below `c + 1`.
* `TauCeti.SecondOrderArithmetic.L2.pair_lt_pair_of_add_lt_add`:
  `i + j < i' + j' → (i, j) < (i', j')`.
* `TauCeti.SecondOrderArithmetic.L2.pair_inj`: `(i, j) = (i', j') ↔ i = i' ∧ j = j'`.
* `TauCeti.SecondOrderArithmetic.L2.exPairFormula`: bounded `Σ⁰₀` existential decoding of a pair
  code `t = (a, b)`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.2.2.
-/

public section

universe u' u'' v' v'' w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-- Quadratic pairing term `(i + j) * (i + j) + i` in `L2.Term` [S, II.2.2]. -/
def pairTerm {α : Type*} (i j : L2.Term α) : L2.Term α :=
  (i + j) * (i + j) + i

theorem pairTerm_def {α : Type*} (i j : L2.Term α) :
    pairTerm i j = (i + j) * (i + j) + i :=
  (rfl)

/-- Quadratic pairing `(i, j) = (i + j)² + i` in an `L2.Structure` [S, II.2.2]. -/
def pair {N : Type w} [L2.Structure N] (i j : N) : N :=
  add (mul (add i j) (add i j)) i

theorem pair_def {N : Type w} [L2.Structure N] (i j : N) :
    pair i j = add (mul (add i j) (add i j)) i :=
  (rfl)

/-- Substituting terms commutes with `pairTerm`. -/
@[simp] theorem subst_pairTerm {α β : Type*} (σ : α → L2.Term β) (t₁ t₂ : L2.Term α) :
    (pairTerm t₁ t₂).subst σ = pairTerm (t₁.subst σ) (t₂.subst σ) := by
  simp [pairTerm_def, term_add_def, term_mul_def, Term.subst_functions_apply₂]

/-- Relabelling variables commutes with `pairTerm`. -/
@[simp] theorem relabel_pairTerm {α β : Type*} (g : α → β) (t₁ t₂ : L2.Term α) :
    (pairTerm t₁ t₂).relabel g = pairTerm (t₁.relabel g) (t₂.relabel g) := by
  simp [Term.relabel_eq_subst, subst_pairTerm]

/-- Lifting bound-variable indices commutes with `pairTerm`. -/
@[simp] theorem liftAt_pairTerm {α : Type*} {n : ℕ} (k m : ℕ) (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (pairTerm t₁ t₂).liftAt k m = pairTerm (t₁.liftAt k m) (t₂.liftAt k m) := by
  simp [Term.liftAt]

/-- Realizing `pairTerm t₁ t₂` yields `pair` of the realized terms. -/
@[simp] theorem realize_pairTerm {N : Type w} [L2.Structure N] {α : Type*} (v : α → N)
    (t₁ t₂ : L2.Term α) :
    (pairTerm t₁ t₂).realize v = pair (t₁.realize v) (t₂.realize v) := by
  simp [pairTerm_def, pair_def]

/-- In a `CompatibleArith` structure, `L2.pair i j` agrees with `(i + j) * (i + j) + i`. -/
@[simp] theorem pair_eq {M : Type w} [Zero M] [One M] [Add M] [Mul M] [LT M] [CompatibleArith M]
    (i j : M) : pair i j = (i + j) * (i + j) + i := by
  simp [pair_def]

section Properties

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- The first coordinate is bounded by the pair: `i ≤ (i, j)`. -/
theorem left_le_pair (i j : N) : le i (pair i j) := by
  rw [pair_def]
  exact le_add_left hB hI _ i

/-- The second coordinate is bounded by the pair: `j ≤ (i, j)`. -/
theorem right_le_pair (i j : N) : le j (pair i j) := by
  rw [pair_def]
  by_cases h : add i j = zero
  · have hj : j = zero := le_antisymm hB hI (h ▸ le_add_left hB hI i j) (zero_le hB hI j)
    rw [hj]
    exact zero_le hB hI _
  · exact le_trans hB hI (le_add_left hB hI i j)
      (le_trans hB hI (le_mul_of_ne_zero_right hB hI h) (le_add_right hB hI _ i))

/-- Every coordinate of a nested pair code `c = (k, (m, n))` is strictly below `c + 1`. -/
theorem lt_add_one_of_eq_pair_pair {c k m n : N} (hc : c = pair k (pair m n)) :
    lt k (add c one) ∧ lt m (add c one) ∧ lt n (add c one) := by
  subst hc
  exact ⟨(lt_add_one_iff hB).mpr (left_le_pair hB hI k (pair m n)),
    (lt_add_one_iff hB).mpr
      (le_trans hB hI (left_le_pair hB hI m n) (right_le_pair hB hI k (pair m n))),
    (lt_add_one_iff hB).mpr
      (le_trans hB hI (right_le_pair hB hI m n) (right_le_pair hB hI k (pair m n)))⟩

/-- Pairing is strictly monotone in the sum of its coordinates:
`i + j < i' + j' → (i, j) < (i', j')`. -/
theorem pair_lt_pair_of_add_lt_add {i j i' j' : N} (h : lt (add i j) (add i' j')) :
    lt (pair i j) (pair i' j') := by
  rw [pair_def, pair_def]
  set s := add i j
  set s' := add i' j'
  have h1 : le (add (mul s s) i) (add (mul s s) s) :=
    (le_iff_exists_add hB hI).mpr ⟨j, (add_assoc hB hI _ i j).symm⟩
  have h2 : lt (add (mul s s) s) (mul (add s one) (add s one)) := by
    rw [← mul_add_one hB]
    exact mul_lt_mul_of_pos_right hB hI (lt_add_one hB s)
      (lt_of_le_of_lt hB hI (zero_le hB hI s) (lt_add_one hB s))
  have h3 : le (mul (add s one) (add s one)) (mul s' s') := by
    let := commSemiring hB hI
    let := linearOrder hB hI
    have := isStrictOrderedRing hB hI
    let : CompatibleArith N := compatibleArithOfStructure (N := N)
    rw [le_iff, mul_eq, mul_eq]
    exact mul_self_le_mul_self
      ((le_iff (0 : N) _).mp (by rw [← zero_eq]; exact zero_le hB hI _))
      ((le_iff _ _).mp ((add_one_le_iff hB hI).mpr h))
  exact lt_of_lt_of_le hB hI (lt_of_le_of_lt hB hI h1 h2)
    (le_trans hB hI h3 (le_add_right hB hI _ i'))

/-- The quadratic pairing map is injective: `(i, j) = (i', j') ↔ i = i' ∧ j = j'`. -/
theorem pair_inj {i j i' j' : N} : pair i j = pair i' j' ↔ i = i' ∧ j = j' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rcases lt_trichotomy hB hI (add i j) (add i' j') with hlt | heq | hgt
  · exact absurd h (ne_of_lt hB hI (pair_lt_pair_of_add_lt_add hB hI hlt))
  · have hi : i = i' := by
      rw [pair_def, pair_def, heq] at h
      exact add_left_cancel hB hI h
    subst hi
    exact ⟨rfl, add_left_cancel hB hI heq⟩
  · exact absurd h.symm (ne_of_lt hB hI (pair_lt_pair_of_add_lt_add hB hI hgt))

end Properties

/-! ### Bounded pair-decoding combinator -/

/-- Existential decoding of a quadratic pair `t = pair a b` with coordinates bounded by `t + 1`.
Inside `φ`, `a` is bound at `(Fin.last n).castSucc` and `b` is bound at `Fin.last (n + 1)`. -/
def exPairFormula {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    SecondOrder.BoundedFormula L2 α β n s :=
  exLtN (t + 1) (exLtN (t.liftAt 1 n + 1)
    (.equal (t.liftAt 2 n) (pairTerm (&(Fin.last n).castSucc) (&(Fin.last (n + 1)))) ⊓ φ))

theorem exPairFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    exPairFormula t φ =
      exLtN (t + 1) (exLtN (t.liftAt 1 n + 1)
        (.equal (t.liftAt 2 n) (pairTerm (&(Fin.last n).castSucc) (&(Fin.last (n + 1)))) ⊓ φ)) :=
  (rfl)

@[simp] theorem subst_exPairFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    (exPairFormula t φ).subst σ =
      exPairFormula (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (φ.subst σ) := by
  simp [exPairFormula_def, term_one_def, term_add_def, Term.subst_liftAt]

@[simp] theorem substBoundN_exPairFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (t : L2.Term (α ⊕ Fin m'))
    (φ : SecondOrder.BoundedFormula L2 α β (m' + 2) s) :
    (exPairFormula t φ).substBoundN σ =
      exPairFormula (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBoundN (Term.liftSubst (Term.liftSubst σ))) := by
  simp [exPairFormula_def, term_one_def, term_add_def, Term.liftAt_add_one 1,
    Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_exPairFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    (exPairFormula t φ).relabel f g =
      exPairFormula (t.relabel (Sum.map f id)) (φ.relabel f g) := by
  simp only [exPairFormula_def, relabel_exLtN, SecondOrder.BoundedFormula.relabel_inf,
    SecondOrder.BoundedFormula.relabel_equal, term_one_def, term_add_def, Term.relabel_eq_subst,
    Term.subst_functions_apply₂, Term.subst_constants, Function.comp_apply]
  simp only [← Term.relabel_eq_subst, relabel_pairTerm]
  rw [Term.relabel_liftAt 1 n f t, Term.relabel_liftAt 2 n f t]
  simp only [Term.relabel, Sum.map_inr, id_eq]

@[simp] theorem renameS_exPairFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    (exPairFormula t φ).renameS τ = exPairFormula t (φ.renameS τ) := by
  simp [exPairFormula_def]

@[simp] theorem isSigma00_exPairFormula_iff {α : Type u'} {β : Type v'} {n s : ℕ}
    (t : L2.Term (α ⊕ Fin n)) (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    (exPairFormula t φ).IsSigma00 ↔ φ.IsSigma00 := by
  simp [exPairFormula_def]

@[simp] theorem realize_exPairFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    (exPairFormula t φ).Realize M v xs V Xs ↔
      ∃ a b : N, t.realize (Sum.elim v xs) = pair a b ∧
        φ.Realize M v (Fin.snoc (Fin.snoc xs a) b) V Xs := by
  simp only [exPairFormula_def, realize_exLtN, SecondOrder.BoundedFormula.realize_inf,
    SecondOrder.BoundedFormula.realize_equal, realize_pairTerm, realize_add, realize_one,
    Function.comp_apply, FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc, Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  constructor
  · rintro ⟨a, -, b, -, ht, hφ⟩
    exact ⟨a, b, ht, hφ⟩
  · rintro ⟨a, b, ht, hφ⟩
    exact ⟨a, (lt_add_one_iff hB).mpr (ht ▸ left_le_pair hB hI a b),
      b, (lt_add_one_iff hB).mpr (ht ▸ right_le_pair hB hI a b), ht, hφ⟩

end TauCeti.SecondOrderArithmetic.L2
