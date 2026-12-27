/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Arithmetic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Quadratic pairing in models of `RCA₀`

This file defines the quadratic pairing term `L2.pairTerm i j := (i + j) * (i + j) + i` in the
language `L₂` of second-order arithmetic and its semantic interpretation `L2.pair i j` in any
`L2.Structure` [S, II.2.2].

In any model of the basic axioms and `Σ⁰₀` induction, `L2.pair` dominates both arguments
(`L2.le_pair_left`, `L2.le_pair_right`), is strictly monotone in the sum `i + j`
(`L2.pair_lt_of_add_lt`), and is injective (`L2.pair_inj`). This pairing map is not surjective
(for example `3` is not in its image over `ℕ`), but because it is given by an `L₂`-term and
dominates its coordinates, membership and quantification over pairs remain bounded (`Σ⁰₀`).

## Main definitions

* `TauCeti.SecondOrderArithmetic.L2.pairTerm`: the quadratic pairing term `(i + j) * (i + j) + i`.
* `TauCeti.SecondOrderArithmetic.L2.pair`: its interpretation in an `L2.Structure`.

## Main results

* `TauCeti.SecondOrderArithmetic.L2.le_pair_left` and `L2.le_pair_right`: `i ≤ (i, j)` and
  `j ≤ (i, j)`.
* `TauCeti.SecondOrderArithmetic.L2.pair_lt_of_add_lt`: `i + j < i' + j' → (i, j) < (i', j')`.
* `TauCeti.SecondOrderArithmetic.L2.pair_inj`: `(i, j) = (i', j') ↔ i = i' ∧ j = j'`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.2.2.
-/

public section

universe w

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
theorem le_pair_left (i j : N) : le i (pair i j) := by
  rw [pair_def]
  exact le_add_left hB hI _ i

/-- The second coordinate is bounded by the pair: `j ≤ (i, j)`. -/
theorem le_pair_right (i j : N) : le j (pair i j) := by
  rw [pair_def]
  by_cases h : add i j = zero
  · have hj : j = zero := le_antisymm hB hI (h ▸ le_add_left hB hI i j) (zero_le hB hI j)
    rw [hj]
    exact zero_le hB hI _
  · have hpos : lt zero (add i j) := zero_lt_of_ne_zero hB hI h
    have h1 : le one (add i j) := by
      have := (add_one_le_iff hB hI).mpr hpos
      rwa [zero_add hB hI] at this
    have hsq : le (add i j) (mul (add i j) (add i j)) := by
      rcases (le_def one (add i j)).mp h1 with hlt | heq
      · have := mul_lt_mul_of_pos_right hB hI hlt hpos
        rw [one_mul hB hI] at this
        exact le_of_lt this
      · rw [← heq, one_mul hB hI]
        exact le_refl one
    exact le_trans hB hI (le_add_left hB hI i j) (le_trans hB hI hsq (le_add_right hB hI _ i))

/-- Pairing is strictly monotone in the sum of its coordinates:
`i + j < i' + j' → (i, j) < (i', j')`. -/
theorem pair_lt_of_add_lt {i j i' j' : N} (h : lt (add i j) (add i' j')) :
    lt (pair i j) (pair i' j') := by
  rw [pair_def, pair_def]
  set s := add i j
  set s' := add i' j'
  have h1 : le (add (mul s s) i) (add (mul s s) s) := by
    obtain ⟨k, hk⟩ := (le_iff_exists_add hB hI).mp (le_add_right hB hI i j)
    have hsk : s = add i k := hk
    rw [hsk, ← add_assoc hB hI]
    exact le_add_right hB hI _ k
  have h2 : lt (add (mul s s) s) (mul (add s one) (add s one)) := by
    have heq : mul (add s one) (add s one) = add (add (mul s s) s) (add s one) := by
      rw [add_one_mul hB hI, mul_add_one hB, add_assoc hB hI]
    rw [heq]
    have hpos : lt zero (add s one) := lt_of_le_of_lt hB hI (zero_le hB hI s) (lt_add_one hB s)
    have := add_lt_add_right hB hI hpos (add (mul s s) s)
    rwa [add_zero hB] at this
  have h3 : le (mul (add s one) (add s one)) (mul s' s') := by
    rcases (le_def (add s one) s').mp ((add_one_le_iff hB hI).mpr h) with hlt | heq
    · have hpos1 : lt zero (add s one) := lt_of_le_of_lt hB hI (zero_le hB hI s) (lt_add_one hB s)
      have hpos2 : lt zero s' := lt_trans hB hI hpos1 hlt
      exact le_of_lt (lt_trans hB hI (mul_lt_mul_of_pos_right hB hI hlt hpos1)
        (mul_lt_mul_of_pos_left hB hI hlt hpos2))
    · rw [heq]; exact le_refl _
  exact lt_of_lt_of_le hB hI (lt_of_le_of_lt hB hI h1 h2)
    (le_trans hB hI h3 (le_add_right hB hI _ i'))

/-- The quadratic pairing map is injective: `(i, j) = (i', j') ↔ i = i' ∧ j = j'`. -/
theorem pair_inj {i j i' j' : N} : pair i j = pair i' j' ↔ i = i' ∧ j = j' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rcases lt_trichotomy hB hI (add i j) (add i' j') with hlt | heq | hgt
  · exact absurd h (ne_of_lt hB hI (pair_lt_of_add_lt hB hI hlt))
  · have hi : i = i' := by
      rw [pair_def, pair_def, heq] at h
      exact add_left_cancel hB hI h
    subst hi
    exact ⟨rfl, add_left_cancel hB hI heq⟩
  · exact absurd h.symm (ne_of_lt hB hI (pair_lt_of_add_lt hB hI hgt))

end Properties

end TauCeti.SecondOrderArithmetic.L2
