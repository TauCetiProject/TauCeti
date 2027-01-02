/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Arithmetic
public import TauCeti.SecondOrderArithmetic.Syntax.Prenex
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

* `TauCeti.SecondOrderArithmetic.L2.left_le_pair`, `L2.right_le_pair`, `L2.lt_of_pair_pair_lt`,
  and `L2.lt_add_one_of_eq_pair_pair`: `i ≤ (i, j)`, `j ≤ (i, j)`, and bounds on the coordinates
  of a nested pair `(k, (m, n))`.
* `TauCeti.SecondOrderArithmetic.L2.pair_lt_pair_of_add_lt_add` and `L2.pair_lt_pair_of_lt`:
  `i + j < i' + j' → (i, j) < (i', j')`, and in particular `i < i' → j < j' → (i, j) < (i', j')`.
* `TauCeti.SecondOrderArithmetic.L2.pair_inj`: `(i, j) = (i', j') ↔ i = i' ∧ j = j'`.
* `TauCeti.SecondOrderArithmetic.L2.exPairFormula`: bounded existential decoding of a pair
  code `t = (a, b)`, preserving `Σ⁰₀` (`L2.isSigma00_exPairFormula_iff`).
* `TauCeti.SecondOrderArithmetic.L2.boundedPairRelFormula`: bounded pair-graph formula
  `{p | ∃ i < l, ∃ j < k, p = pair i j ∧ φ(i, j)}`, which is `Σ⁰₁` whenever `φ` is `Σ⁰₁`
  (`L2.isSigma01_boundedPairRelFormula`), with realization equivalence
  `L2.realize_boundedPairRelFormula`.
* `TauCeti.SecondOrderArithmetic.L2.exists_codedSet_pair_rel` and
  `TauCeti.SecondOrderArithmetic.L2.exists_codedSet_pair_pair_rel`: coded-set existence for
  `Σ⁰₀`-definable binary and ternary relations encoded via `L2.pair` in models of `basicAxioms`,
  `Σ⁰₀` induction, and `Σ⁰₀` comprehension.
* `TauCeti.SecondOrderArithmetic.L2.exists_codedSet_projection_of_isSigma0_one` and
  `TauCeti.SecondOrderArithmetic.L2.exists_codedSet_ternary_of_isPi0_one`: every
  `Σ⁰₁` predicate is the first projection of a coded binary relation, and every binary `Π⁰₁`
  predicate is the universal projection of a coded ternary relation under the same assumptions.
* `TauCeti.SecondOrderArithmetic.L2.exists_fst_proj_of_models_sigma0kCA_one` and
  `TauCeti.SecondOrderArithmetic.L2.exists_snd_proj_of_models_sigma0kCA_one`: coded first- and
  second-coordinate projections of arbitrary coded sets under `Σ⁰₁` comprehension.
* `TauCeti.SecondOrderArithmetic.L2.exists_separating_codedSet_of_disjoint_fst_proj` and
  `TauCeti.SecondOrderArithmetic.L2.exists_separating_codedSet_of_disjoint_snd_proj`:
  separation of disjoint first or second projections under `Σ⁰₁` separation.
* `TauCeti.SecondOrderArithmetic.L2.exists_apply_pair`: every binary function factors through
  `L2.pair`.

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

/-- Every coordinate of a nested pair `(k, (m, n))` bounded by `c` is strictly below `c`. -/
theorem lt_of_pair_pair_lt {c k m n : N} (h : lt (pair k (pair m n)) c) :
    lt k c ∧ lt m c ∧ lt n c :=
  ⟨lt_of_le_of_lt hB hI (left_le_pair hB hI k (pair m n)) h,
    lt_of_le_of_lt hB hI
      (le_trans hB hI (left_le_pair hB hI m n) (right_le_pair hB hI k (pair m n))) h,
    lt_of_le_of_lt hB hI
      (le_trans hB hI (right_le_pair hB hI m n) (right_le_pair hB hI k (pair m n))) h⟩

/-- Every coordinate of a nested pair code `c = (k, (m, n))` is strictly below `c + 1`. -/
theorem lt_add_one_of_eq_pair_pair {c k m n : N} (hc : c = pair k (pair m n)) :
    lt k (add c one) ∧ lt m (add c one) ∧ lt n (add c one) :=
  lt_of_pair_pair_lt hB hI (hc ▸ lt_add_one hB c)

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

/-- Pairing is strictly monotone in both coordinates: `i < i' → j < j' → (i, j) < (i', j')`. -/
theorem pair_lt_pair_of_lt {i i' j j' : N} (hi : lt i i') (hj : lt j j') :
    lt (pair i j) (pair i' j') :=
  pair_lt_pair_of_add_lt_add hB hI (add_lt_add hB hI hi hj)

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

/-- Every binary function `g : N → N → α` factors through quadratic pairing `L2.pair` in any
model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem exists_apply_pair {α : Type*} (g : N → N → α) :
    ∃ G : N → α, ∀ x y : N, G (pair x y) = g x y := by
  have hinj : Function.Injective (Function.uncurry (pair : N → N → N)) :=
    Function.Injective2.uncurry fun _ _ _ _ h => (pair_inj hB hI).mp h
  obtain ⟨G, hG⟩ := hinj.surjective_comp_right' (fun _ => g zero zero) (Function.uncurry g)
  exact ⟨G, fun x y => congrFun hG (x, y)⟩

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

/-- `exPairFormula t φ` is `Σ⁰₀` if and only if its body `φ` is `Σ⁰₀`. -/
@[simp] theorem isSigma00_exPairFormula_iff {α : Type u'} {β : Type v'} {n s : ℕ}
    (t : L2.Term (α ⊕ Fin n)) (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    (exPairFormula t φ).IsSigma00 ↔ φ.IsSigma00 := by
  simp [exPairFormula_def]

/-- In any model of `basicAxioms` and `Σ⁰₀` induction, `exPairFormula t φ` holds iff `t`
realizes a pair `pair a b` such that `φ` holds with `a` and `b` appended to the bound-variable
valuation. -/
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
    Fin.snoc_castSucc, Term.liftAt_add_one 1, Term.realize_liftAt_one_snoc]
  constructor
  · rintro ⟨a, -, b, -, ht, hφ⟩
    exact ⟨a, b, ht, hφ⟩
  · rintro ⟨a, b, ht, hφ⟩
    exact ⟨a, (lt_add_one_iff hB).mpr (ht ▸ left_le_pair hB hI a b),
      b, (lt_add_one_iff hB).mpr (ht ▸ right_le_pair hB hI a b), ht, hφ⟩

/-- Formula defining the bounded pair relation
`{p | ∃ i < l, ∃ j < k, p = pair i j ∧ φ(i, j)}` in bound-variable context `(xs, l, k, p)`.
It is `Σ⁰₁` whenever `φ` is `Σ⁰₁` (`isSigma01_boundedPairRelFormula`). -/
def boundedPairRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    SecondOrder.BoundedFormula L2 α β (n + 3) s :=
  let σ : Fin (n + 2) → L2.Term (α ⊕ Fin (n + 5)) :=
    Fin.snoc
      (Fin.snoc (fun i : Fin n => &(Fin.castAdd 5 i)) (&(Fin.last (n + 3)).castSucc))
      (&(Fin.last (n + 4)))
  SecondOrder.BoundedFormula.prenexExLtN 0 (&(Fin.last n).castSucc.castSucc)
    (SecondOrder.BoundedFormula.prenexExLtN 0 (&(Fin.last (n + 1)).castSucc.castSucc)
      (SecondOrder.BoundedFormula.prenexInf true 1
        (&(Fin.last (n + 2)).castSucc.castSucc ='
          pairTerm (&(Fin.last (n + 3)).castSucc) (&(Fin.last (n + 4))))
        (φ.substBoundN σ)))

theorem boundedPairRelFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) :
    boundedPairRelFormula φ =
      SecondOrder.BoundedFormula.prenexExLtN 0 (&(Fin.last n).castSucc.castSucc)
        (SecondOrder.BoundedFormula.prenexExLtN 0 (&(Fin.last (n + 1)).castSucc.castSucc)
          (SecondOrder.BoundedFormula.prenexInf true 1
            (&(Fin.last (n + 2)).castSucc.castSucc ='
              pairTerm (&(Fin.last (n + 3)).castSucc) (&(Fin.last (n + 4))))
            (φ.substBoundN
              (Fin.snoc
                (Fin.snoc (fun i : Fin n => &(Fin.castAdd 5 i))
                  (&(Fin.last (n + 3)).castSucc))
                (&(Fin.last (n + 4))))))) :=
  (rfl)

/-- If `φ` is `Σ⁰₁`, then `boundedPairRelFormula φ` is `Σ⁰₁`. -/
theorem isSigma01_boundedPairRelFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    {φ : SecondOrder.BoundedFormula L2 α β (n + 2) s} (hφ : φ.IsSigma0 1) :
    (boundedPairRelFormula φ).IsSigma0 1 := by
  rw [boundedPairRelFormula_def]
  exact .prenexExLtN _ (.prenexExLtN _
    ((SecondOrder.BoundedFormula.IsArithLevel.of_isSigma00 (by simp)).prenexInf
      (hφ.substBoundN _)))

/-- In any `L2`-model, `boundedPairRelFormula φ` holds at `(xs, l, k, p)` iff `p = pair i j` for
some `i < l` and `j < k` satisfying `φ(xs, i, j)`. -/
@[simp] theorem realize_boundedPairRelFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : SecondOrder.BoundedFormula L2 α β (n + 2) s) (l k p : N) :
    (boundedPairRelFormula φ).Realize M v (Fin.snoc (Fin.snoc (Fin.snoc xs l) k) p) V Xs ↔
      ∃ i j : N, lt i l ∧ lt j k ∧ p = pair i j ∧
        φ.Realize M v (Fin.snoc (Fin.snoc xs i) j) V Xs := by
  simp only [boundedPairRelFormula_def, SecondOrder.BoundedFormula.realize_prenexExLtN,
    SecondOrder.BoundedFormula.realize_prenexInf, SecondOrder.BoundedFormula.realize_equal,
    realize_pairTerm, SecondOrder.BoundedFormula.realize_substBoundN_snoc_snoc,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, ← exists_and_left]
  refine exists_congr fun i => exists_congr fun j =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hxs :
      (fun a : Fin n =>
        Fin.snoc (α := fun _ => N)
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs l) k) p) i) j (Fin.castAdd 5 a)) = xs := by
    funext a
    simp [Fin.snoc_castAdd (m := 4), Fin.snoc_castAdd (m := 3), Fin.snoc_castAdd (m := 2),
      Fin.snoc_castAdd (m := 1), Fin.snoc_castAdd (m := 0), Fin.castAdd_zero]
  rw [hxs]

section PairCodedSets

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ sigma0kCA 0)
include hB hI hCA

/-- In any model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension, every binary relation
defined by a `Σ⁰₀` formula exists as a coded set of quadratic pairs `pair z₁ z₂`. -/
theorem exists_codedSet_pair_rel {n s : ℕ} (φ : BareFormula L2 (n + 2) s) (hφ : φ.IsSigma00)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) {R : N → N → Prop}
    (hR : ∀ z₁ z₂ : N, φ.Realize M (Fin.snoc (Fin.snoc ρ z₁) z₂) σ ↔ R z₁ z₂) :
    ∃ G : CodedSet M, ∀ p : N, p ∈ G ↔ ∃ z₁ z₂ : N, p = pair z₁ z₂ ∧ R z₁ z₂ := by
  let φ' : BareFormula L2 (n + 3) s :=
    φ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
      (&(Fin.last (n + 1)).castSucc)) (&(Fin.last (n + 2))))
  let ψ : BareFormula L2 (n + 1) s := exPairFormula (&(Fin.last n)) φ'
  have hψ : ψ.IsSigma0 0 := .of_isSigma00 (by simp [ψ, φ', hφ.substBoundN])
  obtain ⟨G, hG⟩ :=
    (M.satisfies_caInstance ψ).mp (models_sigma0kCA_iff.mp hCA n s ψ hψ) ρ σ
  refine ⟨G, fun p => (hG p).trans ?_⟩
  simp only [ψ, BareFormula.Realize, realize_exPairFormula hB hI, Function.comp_apply,
    FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  refine exists_congr fun z₁ => exists_congr fun z₂ => and_congr_right fun _ => ?_
  have hreal : φ'.Realize M (Fin.snoc (Fin.snoc (Fin.snoc ρ p) z₁) z₂) σ ↔
      φ.Realize M (Fin.snoc (Fin.snoc ρ z₁) z₂) σ := by
    refine (SecondOrder.BoundedFormula.realize_substBoundN_snoc_snoc _ _ _ φ).trans ?_
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  exact hreal.trans (hR z₁ z₂)

/-- In any model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension, every ternary relation
defined by a `Σ⁰₀` formula exists as a coded set of nested quadratic pairs
`pair (pair z₁ z₂) z₃`. -/
theorem exists_codedSet_pair_pair_rel {n s : ℕ} (φ : BareFormula L2 (n + 3) s) (hφ : φ.IsSigma00)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) {R : N → N → N → Prop}
    (hR : ∀ z₁ z₂ z₃ : N,
      φ.Realize M (Fin.snoc (Fin.snoc (Fin.snoc ρ z₁) z₂) z₃) σ ↔ R z₁ z₂ z₃) :
    ∃ G : CodedSet M, ∀ p : N, p ∈ G ↔
      ∃ z₁ z₂ z₃ : N, p = pair (pair z₁ z₂) z₃ ∧ R z₁ z₂ z₃ := by
  let φ' : BareFormula L2 (n + 4) s :=
    φ.substBoundN (Fin.snoc (Fin.snoc (Fin.snoc
      (fun i : Fin n => &(i.castSucc.castSucc.castSucc.castSucc))
      (&(Fin.last (n + 2)).castSucc)) (&(Fin.last (n + 3))))
      (&(Fin.last (n + 1)).castSucc.castSucc))
  let ψ : BareFormula L2 (n + 2) s := exPairFormula (&(Fin.last n).castSucc) φ'
  have hψ : ψ.IsSigma00 := by simp [ψ, φ', hφ.substBoundN]
  have hRψ : ∀ w z₃ : N, ψ.Realize M (Fin.snoc (Fin.snoc ρ w) z₃) σ ↔
      ∃ z₁ z₂ : N, w = pair z₁ z₂ ∧ R z₁ z₂ z₃ := fun w z₃ => by
    simp only [ψ, BareFormula.Realize, realize_exPairFormula hB hI, Function.comp_apply,
      FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
    refine exists_congr fun z₁ => exists_congr fun z₂ => and_congr_right fun _ => ?_
    have hreal : φ'.Realize M (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ρ w) z₃) z₁) z₂) σ ↔
        φ.Realize M (Fin.snoc (Fin.snoc (Fin.snoc ρ z₁) z₂) z₃) σ := by
      refine (SecondOrder.BoundedFormula.realize_substBoundN_snoc_snoc _ _ _ φ).trans ?_
      refine (iff_of_eq (congrArg
        (fun ys => SecondOrder.BoundedFormula.Realize φ M Empty.elim
          (Fin.snoc (Fin.snoc ys _) _) Empty.elim σ)
        (Fin.comp_snoc (FirstOrder.Language.Term.realize (Sum.elim Empty.elim _)) _ _))).trans ?_
      simp [BareFormula.Realize, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last]
    exact hreal.trans (hR z₁ z₂ z₃)
  obtain ⟨G, hG⟩ := exists_codedSet_pair_rel hB hI hCA ψ hψ ρ σ hRψ
  refine ⟨G, fun p => (hG p).trans ?_⟩
  constructor
  · rintro ⟨w, z₃, hp, z₁, z₂, hw, hrel⟩
    exact ⟨z₁, z₂, z₃, hw ▸ hp, hrel⟩
  · rintro ⟨z₁, z₂, z₃, hp, hrel⟩
    exact ⟨pair z₁ z₂, z₃, hp, z₁, z₂, rfl, hrel⟩

/-- Every `Σ⁰₁` predicate with parameters is the first projection of a coded binary relation.
Only the relation of inputs to witness bounds needs comprehension. Its projection need not
itself be a coded set. -/
theorem exists_codedSet_projection_of_isSigma0_one {n s : ℕ}
    {φ : BareFormula L2 (n + 1) s} (hφ : φ.IsSigma0 1)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) :
    ∃ A : CodedSet M, ∀ i : N, φ.Realize M (Fin.snoc ρ i) σ ↔ ∃ u : N, pair i u ∈ A := by
  obtain ⟨A, hA⟩ := exists_codedSet_pair_rel hB hI hCA φ.boundExN hφ.isSigma00_boundExN
    ρ σ (fun _ _ => Iff.rfl)
  refine ⟨A, fun i => ?_⟩
  rw [BareFormula.Realize, SecondOrder.BoundedFormula.realize_iff_exists_boundExN hB hI]
  exact exists_congr fun u => by simp [hA, pair_inj hB hI, BareFormula.Realize]

/-- Every binary `Π⁰₁` predicate with parameters is the universal projection
`∀ z, pair (pair i y) z ∈ A` of a coded ternary relation `A`. -/
theorem exists_codedSet_ternary_of_isPi0_one {n s : ℕ}
    {φ : BareFormula L2 (n + 2) s} (hφ : φ.IsPi0 1)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) :
    ∃ A : CodedSet M, ∀ i y : N,
      φ.Realize M (Fin.snoc (Fin.snoc ρ i) y) σ ↔ ∀ z : N, pair (pair i y) z ∈ A := by
  obtain ⟨θ, hθ, -, heq⟩ := exists_antitone_isSigma00_of_isPi0_one hB hI hφ
  obtain ⟨A, hA⟩ := exists_codedSet_pair_pair_rel hB hI hCA θ hθ ρ σ (fun _ _ _ => Iff.rfl)
  refine ⟨A, fun i y => (heq (Fin.snoc (Fin.snoc ρ i) y) σ).trans (forall_congr' fun z => ?_)⟩
  simp [hA, pair_inj hB hI, BareFormula.Realize]

end PairCodedSets

section PairProjections

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- In any model of `Σ⁰₁` comprehension, every coded set `Y` has a coded first-coordinate
projection `{x | ∃ y, pair x y ∈ Y}`. -/
theorem exists_fst_proj_of_models_sigma0kCA_one (hCA1 : M ⊨ sigma0kCA 1) (Y : CodedSet M) :
    ∃ X : CodedSet M, ∀ x : N, x ∈ X ↔ ∃ y : N, pair x y ∈ Y := by
  let φ : BareFormula L2 1 1 :=
    ∃ⁿ (BoundedFormula.bdMem (pairTerm (&(Fin.last 0).castSucc) (&(Fin.last 1))) 0)
  have hφ : φ.IsSigma0 1 := .exN (.of_isSigma00 (by simp))
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA1 0 1 φ hφ)
    Fin.elim0 ![Y]
  exact ⟨X, fun x => by
    simpa [φ, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_zero, Fin.snoc] using hX x⟩

/-- In any model of `Σ⁰₁` comprehension, every coded set `Y` has a coded second-coordinate
projection (in particular, the coded range of a coded relation or function)
`{y | ∃ x, pair x y ∈ Y}`. -/
theorem exists_snd_proj_of_models_sigma0kCA_one (hCA1 : M ⊨ sigma0kCA 1) (Y : CodedSet M) :
    ∃ X : CodedSet M, ∀ y : N, y ∈ X ↔ ∃ x : N, pair x y ∈ Y := by
  let φ : BareFormula L2 1 1 :=
    ∃ⁿ (BoundedFormula.bdMem (pairTerm (&(Fin.last 1)) (&(Fin.last 0).castSucc)) 0)
  have hφ : φ.IsSigma0 1 := .exN (.of_isSigma00 (by simp))
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA1 0 1 φ hφ)
    Fin.elim0 ![Y]
  exact ⟨X, fun y => by
    simpa [φ, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_zero, Fin.snoc] using hX y⟩

-- In the context (x, i), x is the projected coordinate and i is the witness.
private theorem exists_separating_codedSet_of_disjoint_proj (hS : M ⊨ sigma01Sep)
    (F G : CodedSet M) (a b : Fin 2) :
    let p (x i : N) := pair (![x, i] a) (![x, i] b)
    (∀ i j x : N, p x i ∈ F → p x j ∉ G) →
      ∃ X : CodedSet M, ∀ x : N, (∀ i, p x i ∈ F → x ∈ X) ∧ (∀ j, p x j ∈ G → x ∉ X) := by
  intro p hd
  let φ (k : Fin 2) : BareFormula L2 1 2 :=
    ∃ⁿ BoundedFormula.bdMem (pairTerm (&a) (&b)) k
  have hφ (k : Fin 2) : (φ k).IsSigma0 1 := .exN (.of_isSigma00 (by simp))
  have h := (M.satisfies_sepInstance (φ 0) (φ 1)).mp
    (models_sigma01Sep_iff.mp hS 0 2 _ _ (hφ 0) (hφ 1)) ![] ![F, G]
  have hdisj (x i : N) (hi : p x i ∈ F) (j : N) := hd i j x hi
  simpa [φ, p] using h (by simpa [φ, p] using hdisj)

/-- In a model of `Σ⁰₁` separation, disjoint first projections (domains) of any two coded
relations can be separated by a coded set. -/
theorem exists_separating_codedSet_of_disjoint_fst_proj (hS : M ⊨ sigma01Sep)
    (F G : CodedSet M)
    (hd : ∀ i j x : N, pair x i ∈ F → pair x j ∉ G) :
    ∃ X : CodedSet M, ∀ x : N, (∀ i, pair x i ∈ F → x ∈ X) ∧
      (∀ j, pair x j ∈ G → x ∉ X) :=
  exists_separating_codedSet_of_disjoint_proj hS F G 0 1 hd

/-- In a model of `Σ⁰₁` separation, disjoint second projections of any two coded relations
can be separated by a coded set. -/
theorem exists_separating_codedSet_of_disjoint_snd_proj (hS : M ⊨ sigma01Sep)
    (F G : CodedSet M)
    (hd : ∀ i j y : N, pair i y ∈ F → pair j y ∉ G) :
    ∃ X : CodedSet M, ∀ y : N, (∀ i, pair i y ∈ F → y ∈ X) ∧
      (∀ j, pair j y ∈ G → y ∉ X) :=
  exists_separating_codedSet_of_disjoint_proj hS F G 1 0 hd

end PairProjections

end TauCeti.SecondOrderArithmetic.L2
