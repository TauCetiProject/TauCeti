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
* `TauCeti.SecondOrderArithmetic.L2.exPair`: bounded pair decoding with an explicit equality
  guard, since quadratic pairing is not surjective.
* `TauCeti.SecondOrderArithmetic.L2.isPairFormula`: a bounded test for pair codes.

## Main results

* `TauCeti.SecondOrderArithmetic.L2.left_le_pair`, `L2.right_le_pair`, and
  `L2.lt_add_one_of_eq_pair_pair`: `i ≤ (i, j)`, `j ≤ (i, j)`, and every coordinate of a nested
  pair `c = (k, (m, n))` lies strictly below `c + 1`.
* `TauCeti.SecondOrderArithmetic.L2.pair_lt_pair_of_add_lt_add`:
  `i + j < i' + j' → (i, j) < (i', j')`.
* `TauCeti.SecondOrderArithmetic.L2.pair_inj`: `(i, j) = (i', j') ↔ i = i' ∧ j = j'`.
* `TauCeti.SecondOrderArithmetic.L2.realize_exPair`: exact semantics of guarded decoding.
* `TauCeti.SecondOrderArithmetic.L2.exists_pairSet_of_isSigma00`: bounded comprehension of
  pair codes satisfying a bounded formula with number and set parameters.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.2.2.
-/

public section

universe u v w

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

section Properties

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
  rw [le_iff, add_eq, pair_eq, ← pow_two]
  rcases hs with hs | hs
  · simp [hs]
  · exact (le_self_pow₀ hs two_ne_zero).trans le_self_add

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

/-- The map from ordered pairs to quadratic codes is injective. -/
theorem pair_injective : Function.Injective (fun p : N × N => pair p.1 p.2) := by
  intro p q h
  exact Prod.ext ((pair_inj hB hI).mp h).1
    ((pair_inj hB hI).mp h).2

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

end Properties

end TauCeti.SecondOrderArithmetic.L2
