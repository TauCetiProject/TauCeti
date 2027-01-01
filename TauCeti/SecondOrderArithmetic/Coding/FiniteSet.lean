/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Divisibility
public import TauCeti.SecondOrderArithmetic.Coding.Pairing
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Gödel's `β`-coding of finite sets in models of `RCA₀`

This file develops Gödel's `β`-encoding of bounded subsets of an `L₂`-structure `N` using the
quadratic pairing map `L2.pair` and divisibility `L2.dvd` [S, II.2.5; DM, 5.5.5–5.5.9].

A triple `(k, m, n)` encodes the bounded set `{i < k | m · (i + 1) + 1 ∣ n}` (`L2.BetaMem`), and
its numeric code is `c = (k, (m, n))` (`L2.RepresentsFiniteSet`). A canonical code of a bounded
set `X` is a `<`-minimal representative, meaning no strictly smaller code represents `X`
(`L2.CodesFiniteSet`); in any model of the basic axioms and `Σ⁰₀` induction, such a code is the
unique `<`-least representative (`L2.CodesFiniteSet.unique`). The purely first-order bounded
predicate `L2.IsCanonBeta c k m n` asserts that `c = (k, (m, n))` has no strictly smaller
representative of the set it encodes, and both `L2.BetaMem` and `L2.IsCanonBeta` are expressed as
`Σ⁰₀` formulas (`L2.betaMemFormula` and `L2.isCanonBetaFormula`).

In any model of the basic axioms and `Σ⁰₁` induction, every bounded `Σ⁰₀`-definable subset has a
representative (`L2.exists_representsFiniteSet_of_isSigma00`); in particular, every bounded coded
set has a representative and a unique least code (`L2.exists_representsFiniteSet`,
`L2.existsUnique_codesFiniteSet`), and canonical code extraction from any representative requires
only `basicAxioms` and `Σ⁰₀` induction (`L2.existsUnique_codesFiniteSet_of_representsFiniteSet`).
Conversely, in any model of the basic axioms, `Σ⁰₀` induction, and `Σ⁰₀` comprehension, every
triple `(k, m, n)` defines a unique coded set represented by `(k, (m, n))`
(`L2.exists_codedSet_betaMem`, `L2.existsUnique_codedSet_representsFiniteSet`), and hence every set
admitting a `β`-representative is a coded set (`L2.exists_codedSet_of_representsFiniteSet`).

## Main definitions

* `TauCeti.SecondOrderArithmetic.L2.BetaMem` and `L2.betaMemFormula`: `β`-membership predicate and
  its `Σ⁰₀` formula.
* `TauCeti.SecondOrderArithmetic.L2.BetaCodeMem` and `L2.betaCodeMemFormula`: membership in a
  `β`-code `c = (k, (m, n))` and its `Σ⁰₀` formula.
* `TauCeti.SecondOrderArithmetic.L2.RepresentsFiniteSet` and `L2.CodesFiniteSet`:
  representatives and `<`-minimal (canonical) codes of bounded sets.
* `TauCeti.SecondOrderArithmetic.L2.IsCanonBeta` and `L2.isCanonBetaFormula`: bounded
  first-order canonicity predicate and its `Σ⁰₀` formula.

## Main results

* `TauCeti.SecondOrderArithmetic.L2.left_lt_of_betaMem_pair` and
  `L2.right_lt_of_betaMem_pair`: coordinate bounds for pairs in a `β`-coded set.
* `TauCeti.SecondOrderArithmetic.L2.exists_representsFiniteSet_of_isSigma00` and
  `L2.exists_representsFiniteSet`: every bounded `Σ⁰₀`-definable subset (and in particular every
  bounded coded set) in a model of `basicAxioms` and `Σ⁰₁` induction has a `β`-representative.
* `TauCeti.SecondOrderArithmetic.L2.exists_representsFiniteSet_insert_pairRestrict`: extending a
  pair-restricted `β`-set by a new element yields a `β`-representative.
* `TauCeti.SecondOrderArithmetic.L2.existsUnique_codesFiniteSet_of_representsFiniteSet` and
  `L2.existsUnique_codesFiniteSet`: every set with a `β`-representative has a unique least
  `β`-code under `basicAxioms` and `Σ⁰₀` induction, yielding unique least codes for bounded
  coded sets under `Σ⁰₁` induction.
* `TauCeti.SecondOrderArithmetic.L2.exists_codedSet_betaMem`,
  `L2.existsUnique_codedSet_representsFiniteSet`, and `L2.exists_codedSet_of_representsFiniteSet`:
  every triple `(k, m, n)` codes a unique bounded set, and hence every set with a
  `β`-representative is a coded set, in a model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀`
  comprehension.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.2.5.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§5.5.5–5.5.9.
-/

public section

universe u' u'' v' v'' w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-! ### `β`-membership -/

/-- Membership predicate `i ∈ (k, m, n)` for Gödel's `β`-encoding:
`i < k ∧ m · (i + 1) + 1 ∣ n` [S, II.2.5; DM, 5.5.5]. -/
def BetaMem {N : Type w} [L2.Structure N] (k m n i : N) : Prop :=
  lt i k ∧ dvd (add (mul m (add i one)) one) n

theorem betaMem_def {N : Type w} [L2.Structure N] (k m n i : N) :
    BetaMem k m n i ↔ lt i k ∧ dvd (add (mul m (add i one)) one) n :=
  (Iff.rfl)

/-- Any element of a `β`-coded set `(k, m, n)` is strictly below `k`. -/
theorem BetaMem.lt {N : Type w} [L2.Structure N] {k m n i : N} (h : BetaMem k m n i) :
    lt i k :=
  h.1

/-- In a `CompatibleArith` semigroup, `L2.BetaMem` agrees with `i < k ∧ m * (i + 1) + 1 ∣ n`. -/
@[simp] theorem betaMem_iff {M : Type w} [Zero M] [One M] [Add M] [Semigroup M] [LT M]
    [CompatibleArith M] (k m n i : M) :
    BetaMem k m n i ↔ i < k ∧ m * (i + 1) + 1 ∣ n := by
  simp only [betaMem_def, lt_iff, dvd_iff, add_eq, mul_eq, one_eq]

/-- Bounded `Σ⁰₀` formula expressing `L2.BetaMem` on open terms. -/
def betaMemFormula {α : Type u'} {β : Type v'} {n s : ℕ} (k m nr i : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ltFormula i k ⊓ dvdFormula (m * (i + 1) + 1) nr

theorem betaMemFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (k m nr i : L2.Term (α ⊕ Fin n)) :
    (betaMemFormula (β := β) (s := s) k m nr i) =
      ltFormula i k ⊓ dvdFormula (m * (i + 1) + 1) nr :=
  (rfl)

/-- Free number-variable substitution commutes with `betaMemFormula`. -/
@[simp] theorem subst_betaMemFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (k m nr i : L2.Term (α ⊕ Fin n)) :
    (betaMemFormula k m nr i : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      betaMemFormula (k.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (m.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (nr.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (i.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [betaMemFormula_def, term_one_def, term_add_def, term_mul_def]

/-- Bound number-variable substitution commutes with `betaMemFormula`. -/
@[simp] theorem substBoundN_betaMemFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (k m nr i : L2.Term (α ⊕ Fin m')) :
    (betaMemFormula k m nr i : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      betaMemFormula (k.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (m.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (nr.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (i.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [betaMemFormula_def, term_one_def, term_add_def, term_mul_def]

/-- Relabelling free variables commutes with `betaMemFormula`. -/
@[simp] theorem relabel_betaMemFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (k m nr i : L2.Term (α ⊕ Fin n)) :
    (betaMemFormula k m nr i : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      betaMemFormula (k.relabel (Sum.map f id)) (m.relabel (Sum.map f id))
        (nr.relabel (Sum.map f id)) (i.relabel (Sum.map f id)) := by
  simp [betaMemFormula_def, term_one_def, term_add_def, term_mul_def, Term.relabel_eq_subst,
    Function.comp_def]

/-- Renaming bound set variables leaves `betaMemFormula` unchanged. -/
@[simp] theorem renameS_betaMemFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (k m nr i : L2.Term (α ⊕ Fin n)) :
    (betaMemFormula k m nr i : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      betaMemFormula k m nr i := by
  simp [betaMemFormula_def]

/-- `betaMemFormula` is a `Σ⁰₀` formula. -/
@[simp] theorem isSigma00_betaMemFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (k m nr i : L2.Term (α ⊕ Fin n)) :
    (betaMemFormula (β := β) (s := s) k m nr i).IsSigma00 := by
  rw [betaMemFormula_def]
  simp

/-- `betaMemFormula` realizes `L2.BetaMem` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
@[simp] theorem realize_betaMemFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (k m nr i : L2.Term (α ⊕ Fin n)) :
    (betaMemFormula k m nr i).Realize M v xs V Xs ↔
      BetaMem (k.realize (Sum.elim v xs)) (m.realize (Sum.elim v xs))
        (nr.realize (Sum.elim v xs)) (i.realize (Sum.elim v xs)) := by
  simp [betaMemFormula_def, betaMem_def, realize_dvdFormula hB hI]

/-- The first coordinate of any pair in a `β`-coded set `(k, m, n)` lies strictly below `k`. -/
theorem left_lt_of_betaMem_pair {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) {k m n i j : N}
    (hb : BetaMem k m n (pair i j)) : lt i k :=
  lt_of_le_of_lt hB hI (left_le_pair hB hI i j) ((betaMem_def _ _ _ _).mp hb).1

/-- The second coordinate of any pair in a `β`-coded set `(k, m, n)` lies strictly below `k`. -/
theorem right_lt_of_betaMem_pair {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) {k m n i j : N}
    (hb : BetaMem k m n (pair i j)) : lt j k :=
  lt_of_le_of_lt hB hI (right_le_pair hB hI i j) ((betaMem_def _ _ _ _).mp hb).1

/-! ### Membership in a `β`-code -/

/-- Membership predicate `i ∈ c` for a numeric `β`-code `c = (k, (m, n))`. -/
def BetaCodeMem {N : Type w} [L2.Structure N] (c i : N) : Prop :=
  ∃ k m n : N, c = pair k (pair m n) ∧ BetaMem k m n i

theorem betaCodeMem_def {N : Type w} [L2.Structure N] (c i : N) :
    BetaCodeMem c i ↔ ∃ k m n : N, c = pair k (pair m n) ∧ BetaMem k m n i :=
  (Iff.rfl)

/-- For a nested pair `c = (k, (m, n))`, `BetaCodeMem` agrees with `BetaMem`. -/
theorem betaCodeMem_pair_iff {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) {k m n i : N} :
    BetaCodeMem (pair k (pair m n)) i ↔ BetaMem k m n i := by
  constructor
  · rintro ⟨k', m', n', hc, hb⟩
    obtain ⟨rfl, hp⟩ := (pair_inj hB hI).mp hc
    obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp hp
    exact hb
  · intro hb
    exact ⟨k, m, n, rfl, hb⟩

/-- Bounded `Σ⁰₀` formula expressing `L2.BetaCodeMem c i`. -/
def betaCodeMemFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (c i : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  exLtN (c + 1)
    (exLtN (c.liftAt 1 n + 1)
      (exLtN (c.liftAt 2 n + 1)
        ((c.liftAt 3 n =' pairTerm (&(Fin.last n).castSucc.castSucc)
            (pairTerm (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2))))) ⊓
          betaMemFormula (&(Fin.last n).castSucc.castSucc)
            (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2))) (i.liftAt 3 n))))

theorem betaCodeMemFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (c i : L2.Term (α ⊕ Fin n)) :
    (betaCodeMemFormula (β := β) (s := s) c i) =
      exLtN (c + 1)
        (exLtN (c.liftAt 1 n + 1)
          (exLtN (c.liftAt 2 n + 1)
            ((c.liftAt 3 n =' pairTerm (&(Fin.last n).castSucc.castSucc)
                (pairTerm (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2))))) ⊓
              betaMemFormula (&(Fin.last n).castSucc.castSucc)
                (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2))) (i.liftAt 3 n)))) :=
  (rfl)

/-- Free number-variable substitution commutes with `betaCodeMemFormula`. -/
@[simp] theorem subst_betaCodeMemFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (c i : L2.Term (α ⊕ Fin n)) :
    (betaCodeMemFormula c i : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      betaCodeMemFormula (c.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (i.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [betaCodeMemFormula_def, term_one_def, term_add_def, Term.subst_liftAt]

/-- Bound number-variable substitution commutes with `betaCodeMemFormula`. -/
@[simp] theorem substBoundN_betaCodeMemFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (c i : L2.Term (α ⊕ Fin m')) :
    (betaCodeMemFormula c i : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      betaCodeMemFormula (c.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (i.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [betaCodeMemFormula_def, term_one_def, term_add_def, Term.liftAt_add_one 2,
    Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

/-- Relabelling free variables commutes with `betaCodeMemFormula`. -/
@[simp] theorem relabel_betaCodeMemFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (c i : L2.Term (α ⊕ Fin n)) :
    (betaCodeMemFormula c i : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      betaCodeMemFormula (c.relabel (Sum.map f id)) (i.relabel (Sum.map f id)) := by
  simp only [betaCodeMemFormula_def, relabel_exLtN, SecondOrder.BoundedFormula.relabel_inf,
    SecondOrder.BoundedFormula.relabel_equal, relabel_betaMemFormula,
    term_one_def, term_add_def, Term.relabel_eq_subst, Term.subst_functions_apply₂,
    Term.subst_constants, Term.subst, Function.comp_apply, Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst, relabel_pairTerm]
  rw [Term.relabel_liftAt 1 n f c, Term.relabel_liftAt 2 n f c,
    Term.relabel_liftAt 3 n f c, Term.relabel_liftAt 3 n f i]
  simp only [Term.relabel, Sum.map_inr, id_eq]

/-- Renaming bound set variables leaves `betaCodeMemFormula` unchanged. -/
@[simp] theorem renameS_betaCodeMemFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (c i : L2.Term (α ⊕ Fin n)) :
    (betaCodeMemFormula c i : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      betaCodeMemFormula c i := by
  simp [betaCodeMemFormula_def]

/-- `betaCodeMemFormula` is a `Σ⁰₀` formula. -/
@[simp] theorem isSigma00_betaCodeMemFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (c i : L2.Term (α ⊕ Fin n)) :
    (betaCodeMemFormula (β := β) (s := s) c i).IsSigma00 := by
  rw [betaCodeMemFormula_def]
  simp

/-- `betaCodeMemFormula` realizes `L2.BetaCodeMem` in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
@[simp] theorem realize_betaCodeMemFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (c i : L2.Term (α ⊕ Fin n)) :
    (betaCodeMemFormula c i).Realize M v xs V Xs ↔
      BetaCodeMem (c.realize (Sum.elim v xs)) (i.realize (Sum.elim v xs)) := by
  simp only [betaCodeMemFormula_def, betaCodeMem_def, realize_exLtN,
    SecondOrder.BoundedFormula.realize_inf, SecondOrder.BoundedFormula.realize_equal,
    realize_pairTerm, realize_betaMemFormula hB hI, realize_add, realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Term.realize_liftAt_self (k := 3),
    Fin.snoc_comp_castAdd (m := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  constructor
  · rintro ⟨k, -, m, -, nr, -, hc, hb⟩
    exact ⟨k, m, nr, hc, hb⟩
  · rintro ⟨k, m, nr, hc, hb⟩
    obtain ⟨hk, hm, hnr⟩ := lt_add_one_of_eq_pair_pair hB hI hc
    exact ⟨k, hk, m, hm, nr, hnr, hc, hb⟩

end TauCeti.SecondOrderArithmetic.L2

/-! ### Bounded sets, representatives, and canonical codes -/

namespace TauCeti.SecondOrder.CodedSet

open TauCeti.SecondOrderArithmetic
open scoped TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Internal infinitude means having elements above every number of the model. A bounded
initial segment of a nonstandard model can still be infinite as an ambient set. -/
protected def Infinite (X : CodedSet M) : Prop :=
  ∀ a : N, ∃ x ∈ X, L2.lt a x

theorem infinite_def (X : CodedSet M) : X.Infinite ↔ ∀ a : N, ∃ x ∈ X, L2.lt a x :=
  (Iff.rfl)

/-- Internal infinitude is the negation of the bound used in finite-set coding. -/
theorem infinite_iff_not_bounded (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (X : CodedSet M) : X.Infinite ↔ ¬ Set.Bounded L2.lt (X : Set N) := by
  rw [infinite_def, Set.not_bounded_iff]
  constructor
  · intro h a
    obtain ⟨x, hx, ha⟩ := h a
    exact ⟨x, hx, L2.lt_asymm hB hI ha⟩
  · intro h a
    obtain ⟨x, hx, ha⟩ := h (L2.add a L2.one)
    exact ⟨x, hx, (L2.add_one_le_iff hB hI).mp ((L2.not_lt hB hI).mp ha)⟩

end TauCeti.SecondOrder.CodedSet

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-- The set encoded by any `β`-triple `(k, m, n)` is bounded by `k`. -/
theorem bounded_lt_setOf_betaMem {N : Type w} [L2.Structure N] (k m n : N) :
    Set.Bounded lt {i : N | BetaMem k m n i} :=
  ⟨k, fun _ h => h.1⟩

/-- `c = (k, (m, n))` represents `X : Set N` via Gödel's `β`-encoding [S, II.2.5; DM, 5.5.5]. -/
def RepresentsFiniteSet {N : Type w} [L2.Structure N] (c : N) (X : Set N) : Prop :=
  ∃ k m n : N, c = pair k (pair m n) ∧ ∀ i : N, i ∈ X ↔ BetaMem k m n i

theorem representsFiniteSet_def {N : Type w} [L2.Structure N] (c : N) (X : Set N) :
    RepresentsFiniteSet c X ↔
      ∃ k m n : N, c = pair k (pair m n) ∧ ∀ i : N, i ∈ X ↔ BetaMem k m n i :=
  (Iff.rfl)

/-- Any set represented by a `β`-code is bounded. -/
theorem RepresentsFiniteSet.bounded_lt {N : Type w} [L2.Structure N] {c : N} {X : Set N}
    (h : RepresentsFiniteSet c X) : Set.Bounded lt X := by
  obtain ⟨k, m, n, -, hmem⟩ := h
  exact ⟨k, fun i hi => ((hmem i).mp hi).1⟩

/-- Membership in a set represented by a `β`-code `c` agrees with `BetaCodeMem c` in any model
of `basicAxioms` and `Σ⁰₀` induction. -/
theorem RepresentsFiniteSet.mem_iff_betaCodeMem {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {c : N} {X : Set N} (h : RepresentsFiniteSet c X) {i : N} :
    i ∈ X ↔ BetaCodeMem c i := by
  obtain ⟨k, m, n, rfl, hmem⟩ := h
  exact (hmem i).trans (betaCodeMem_pair_iff hB hI).symm

/-- A `β`-code represents at most one set in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem RepresentsFiniteSet.eq_of_representsFiniteSet {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {c : N} {X Y : Set N} (hX : RepresentsFiniteSet c X) (hY : RepresentsFiniteSet c Y) :
    X = Y :=
  Set.ext fun _ => (hX.mem_iff_betaCodeMem hB hI).trans (hY.mem_iff_betaCodeMem hB hI).symm

/-- The initial segment `{i | i < k}` is represented by `(k, (m, 0))` for any `m` in any model
of `basicAxioms`. -/
theorem representsFiniteSet_Iio {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (k m : N) :
    RepresentsFiniteSet (pair k (pair m zero)) {i : N | lt i k} :=
  ⟨k, m, zero, rfl, fun _ =>
    ⟨fun h => ⟨h, (dvd_def _ zero).mpr ⟨zero, mul_zero hB _⟩⟩, fun h => h.1⟩⟩

/-- `c` is a `<`-minimal `β`-representative (a canonical code) of `X`: no strictly smaller code
represents `X` [S, II.2.5; DM, 5.5.5]. In models of `basicAxioms` and `Σ⁰₀` induction, this is the
unique `<`-least representative (`CodesFiniteSet.unique`). -/
def CodesFiniteSet {N : Type w} [L2.Structure N] (c : N) (X : Set N) : Prop :=
  RepresentsFiniteSet c X ∧ ∀ c' : N, lt c' c → ¬ RepresentsFiniteSet c' X

theorem codesFiniteSet_def {N : Type w} [L2.Structure N] (c : N) (X : Set N) :
    CodesFiniteSet c X ↔
      RepresentsFiniteSet c X ∧ ∀ c' : N, lt c' c → ¬ RepresentsFiniteSet c' X :=
  (Iff.rfl)

/-- A set has at most one canonical `β`-code in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem CodesFiniteSet.unique {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {c₁ c₂ : N} {X : Set N} (h₁ : CodesFiniteSet c₁ X) (h₂ : CodesFiniteSet c₂ X) :
    c₁ = c₂ := by
  rcases lt_trichotomy hB hI c₁ c₂ with hlt | heq | hgt
  · exact absurd h₁.1 (h₂.2 c₁ hlt)
  · exact heq
  · exact absurd h₂.1 (h₁.2 c₂ hgt)

/-- `0` is a canonical `β`-code of the empty set in any model of `basicAxioms`. -/
theorem codesFiniteSet_zero_empty {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) :
    CodesFiniteSet zero (∅ : Set N) := by
  refine ⟨⟨zero, zero, zero, ?_, fun i => ?_⟩, fun c' hc' => absurd hc' (not_lt_zero hB c')⟩
  · simp [pair_def, add_zero hB, mul_zero hB]
  · simp [betaMem_def, not_lt_zero hB]

/-- `c = (k, (m, n))` is a `<`-minimal `β`-code for the set it represents: no strictly smaller
`c' = (k', (m', n'))` encodes the same set. In models of `basicAxioms` and `Σ⁰₀` induction, this
means `c` is the unique `<`-least representative. -/
def IsCanonBeta {N : Type w} [L2.Structure N] (c k m n : N) : Prop :=
  c = pair k (pair m n) ∧
    ∀ c' k' m' n' : N, lt c' c → c' = pair k' (pair m' n') →
      ¬ ∀ i : N, BetaMem k' m' n' i ↔ BetaMem k m n i

theorem isCanonBeta_def {N : Type w} [L2.Structure N] (c k m n : N) :
    IsCanonBeta c k m n ↔
      c = pair k (pair m n) ∧
        ∀ c' k' m' n' : N, lt c' c → c' = pair k' (pair m' n') →
          ¬ ∀ i : N, BetaMem k' m' n' i ↔ BetaMem k m n i :=
  (Iff.rfl)

/-- A canonical `β`-code determines its triple `(k, m, n)` uniquely. -/
theorem IsCanonBeta.eq_of_isCanonBeta {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {c k₁ m₁ n₁ k₂ m₂ n₂ : N}
    (h₁ : IsCanonBeta c k₁ m₁ n₁) (h₂ : IsCanonBeta c k₂ m₂ n₂) :
    k₁ = k₂ ∧ m₁ = m₂ ∧ n₁ = n₂ := by
  have heq₁ := ((isCanonBeta_def c k₁ m₁ n₁).mp h₁).1
  have heq₂ := ((isCanonBeta_def c k₂ m₂ n₂).mp h₂).1
  obtain ⟨rfl, hp⟩ := (pair_inj hB hI).mp (heq₁.symm.trans heq₂)
  obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp hp
  exact ⟨rfl, rfl, rfl⟩

/-- A code `c` canonically codes `X` iff it satisfies `IsCanonBeta c k m n` for some triple
`(k, m, n)` representing `X`. -/
theorem codesFiniteSet_iff_exists_isCanonBeta {N : Type w} [L2.Structure N]
    {c : N} {X : Set N} :
    CodesFiniteSet c X ↔
      ∃ k m n : N, IsCanonBeta c k m n ∧ ∀ i : N, i ∈ X ↔ BetaMem k m n i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, m, n, hc, hmem⟩, hmin⟩
    refine ⟨k, m, n, ⟨hc, fun c' k' m' n' hlt hc' heq => ?_⟩, hmem⟩
    exact hmin c' hlt ⟨k', m', n', hc', fun i => (hmem i).trans (heq i).symm⟩
  · rintro ⟨k, m, n, ⟨hc, hmin⟩, hmem⟩
    refine ⟨⟨k, m, n, hc, hmem⟩, ?_⟩
    rintro c' hlt ⟨k', m', n', hc', hmem'⟩
    exact hmin c' k' m' n' hlt hc' fun i => (hmem' i).symm.trans (hmem i)

/-! ### Bounded `Σ⁰₀` formula for canonical `β`-codes -/

/-- Bounded `Σ⁰₀` formula expressing `L2.IsCanonBeta c k m nr`. -/
def isCanonBetaFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (c k m nr : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  (c =' pairTerm k (pairTerm m nr) : SecondOrder.BoundedFormula L2 α β n s) ⊓
    allLtN c
      (allLtN (&(Fin.last n) + 1)
        (allLtN (&(Fin.last n).castSucc + 1)
          (allLtN (&(Fin.last n).castSucc.castSucc + 1)
            ((&(Fin.last n).castSucc.castSucc.castSucc ='
                pairTerm (&(Fin.last (n + 1)).castSucc.castSucc)
                  (pairTerm (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3))))) ⟹
              ∼(allLtN (k.liftAt 4 n + &(Fin.last (n + 1)).castSucc.castSucc)
                (betaMemFormula (&(Fin.last (n + 1)).castSucc.castSucc.castSucc)
                    (&(Fin.last (n + 2)).castSucc.castSucc) (&(Fin.last (n + 3)).castSucc)
                    (&(Fin.last (n + 4))) ⇔
                  betaMemFormula (k.liftAt 5 n) (m.liftAt 5 n) (nr.liftAt 5 n)
                    (&(Fin.last (n + 4)))))))))

theorem isCanonBetaFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (c k m nr : L2.Term (α ⊕ Fin n)) :
    (isCanonBetaFormula (β := β) (s := s) c k m nr) =
      (c =' pairTerm k (pairTerm m nr) : SecondOrder.BoundedFormula L2 α β n s) ⊓
        allLtN c
          (allLtN (&(Fin.last n) + 1)
            (allLtN (&(Fin.last n).castSucc + 1)
              (allLtN (&(Fin.last n).castSucc.castSucc + 1)
                ((&(Fin.last n).castSucc.castSucc.castSucc ='
                    pairTerm (&(Fin.last (n + 1)).castSucc.castSucc)
                      (pairTerm (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3))))) ⟹
                  ∼(allLtN (k.liftAt 4 n + &(Fin.last (n + 1)).castSucc.castSucc)
                    (betaMemFormula (&(Fin.last (n + 1)).castSucc.castSucc.castSucc)
                        (&(Fin.last (n + 2)).castSucc.castSucc) (&(Fin.last (n + 3)).castSucc)
                        (&(Fin.last (n + 4))) ⇔
                      betaMemFormula (k.liftAt 5 n) (m.liftAt 5 n) (nr.liftAt 5 n)
                        (&(Fin.last (n + 4))))))))) :=
  (rfl)

/-- Free number-variable substitution commutes with `isCanonBetaFormula`. -/
@[simp] theorem subst_isCanonBetaFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (c k m nr : L2.Term (α ⊕ Fin n)) :
    (isCanonBetaFormula c k m nr : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      isCanonBetaFormula (c.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (k.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (m.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (nr.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isCanonBetaFormula_def, term_one_def, term_add_def, Term.subst_liftAt]

/-- Bound number-variable substitution commutes with `isCanonBetaFormula`. -/
@[simp] theorem substBoundN_isCanonBetaFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (c k m nr : L2.Term (α ⊕ Fin m')) :
    (isCanonBetaFormula c k m nr : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      isCanonBetaFormula (c.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (k.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (m.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (nr.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isCanonBetaFormula_def, term_one_def, term_add_def, Term.liftAt_add_one 4,
    Term.liftAt_add_one 3, Term.liftAt_add_one 2, Term.liftAt_add_one 1,
    Term.subst_liftAt_one_self_liftSubst]

/-- Relabelling free variables commutes with `isCanonBetaFormula`. -/
@[simp] theorem relabel_isCanonBetaFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (c k m nr : L2.Term (α ⊕ Fin n)) :
    (isCanonBetaFormula c k m nr : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      isCanonBetaFormula (c.relabel (Sum.map f id)) (k.relabel (Sum.map f id))
        (m.relabel (Sum.map f id)) (nr.relabel (Sum.map f id)) := by
  simp only [isCanonBetaFormula_def, SecondOrder.BoundedFormula.relabel_inf,
    SecondOrder.BoundedFormula.relabel_equal, relabel_allLtN,
    SecondOrder.BoundedFormula.relabel_imp, SecondOrder.BoundedFormula.relabel_not,
    SecondOrder.BoundedFormula.relabel_iff, relabel_betaMemFormula,
    term_one_def, term_add_def, Term.relabel_eq_subst, Term.subst_functions_apply₂,
    Term.subst_constants, Term.subst, Function.comp_apply, Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst, relabel_pairTerm]
  rw [Term.relabel_liftAt 4 n f k, Term.relabel_liftAt 5 n f k, Term.relabel_liftAt 5 n f m,
    Term.relabel_liftAt 5 n f nr]
  simp only [Term.relabel, Sum.map_inr, id_eq]

/-- Renaming bound set variables leaves `isCanonBetaFormula` unchanged. -/
@[simp] theorem renameS_isCanonBetaFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (c k m nr : L2.Term (α ⊕ Fin n)) :
    (isCanonBetaFormula c k m nr : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      isCanonBetaFormula c k m nr := by
  simp [isCanonBetaFormula_def]

/-- `isCanonBetaFormula` is a `Σ⁰₀` formula. -/
@[simp] theorem isSigma00_isCanonBetaFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (c k m nr : L2.Term (α ⊕ Fin n)) :
    (isCanonBetaFormula (β := β) (s := s) c k m nr).IsSigma00 := by
  rw [isCanonBetaFormula_def]
  simp

/-- `isCanonBetaFormula` realizes `L2.IsCanonBeta` in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
@[simp] theorem realize_isCanonBetaFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (c k m nr : L2.Term (α ⊕ Fin n)) :
    (isCanonBetaFormula c k m nr).Realize M v xs V Xs ↔
      IsCanonBeta (c.realize (Sum.elim v xs)) (k.realize (Sum.elim v xs))
        (m.realize (Sum.elim v xs)) (nr.realize (Sum.elim v xs)) := by
  simp only [isCanonBetaFormula_def, isCanonBeta_def, SecondOrder.BoundedFormula.realize_inf,
    SecondOrder.BoundedFormula.realize_equal, realize_pairTerm, realize_allLtN,
    SecondOrder.BoundedFormula.realize_imp, SecondOrder.BoundedFormula.realize_not,
    SecondOrder.BoundedFormula.realize_iff, realize_betaMemFormula hB hI,
    realize_add, realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 4), Term.realize_liftAt_self (k := 5),
    Fin.snoc_comp_castAdd (m := 4), Fin.snoc_comp_castAdd (m := 3),
    Fin.snoc_comp_castAdd (m := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  refine and_congr_right fun _ => forall_congr' fun c' => ?_
  refine ⟨fun h k' m' n' hlt hc' hmem => ?_, fun h hlt k' _ m' _ n' _ hc' hmem => ?_⟩
  · obtain ⟨hkl, hml, hnl⟩ := lt_add_one_of_eq_pair_pair hB hI hc'
    exact h hlt k' hkl m' hml n' hnl hc' fun i _ => hmem i
  · exact h k' m' n' hlt hc' fun i =>
      (iff_of_lt_add hB hI (fun _ h => h.1) (fun _ h => h.1)
        (fun j hj => (hmem j hj).symm) i).symm

/-! ### Gödel's finite-set coding theorems -/

section Coding

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Inductive step extending a `β`-witness from the initial segment `{i < r | P i}` to
`{i < r + 1 | P i}` using pairwise relatively prime divisors `d i = m · (i + 1) + 1`. -/
private theorem beta_prefix_step (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {k m r : N} {P : N → Prop}
    (hrel : ∀ i j : N, lt i j → le j k →
      RelPrime (add (mul m (add i one)) one) (add (mul m (add j one)) one))
    (ih : ∃ n : N, le r k → ∀ i : N, lt i k →
      ((lt i r ∧ P i) ↔ dvd (add (mul m (add i one)) one) n)) :
    ∃ n : N, le (add r one) k → ∀ i : N, lt i k →
      ((lt i (add r one) ∧ P i) ↔ dvd (add (mul m (add i one)) one) n) := by
  by_cases hrk : le (add r one) k
  · have hrlk : lt r k := (add_one_le_iff hB hI0).mp hrk
    obtain ⟨n, hn⟩ := ih
    have hprev := hn (le_of_lt hrlk)
    by_cases hrP : P r
    · refine ⟨mul n (add (mul m (add r one)) one), fun _ i hik => ?_⟩
      have hdvd_iff (h : RelPrime (add (mul m (add r one)) one) (add (mul m (add i one)) one)) :
          dvd (add (mul m (add i one)) one) n ↔
            dvd (add (mul m (add i one)) one) (mul n (add (mul m (add r one)) one)) :=
        ⟨fun h' => dvd_trans hB hI0 h' ((dvd_def _ _).mpr ⟨_, rfl⟩), fun h' =>
          ((relPrime_def _ _).mp h).2.2 n (by rwa [mul_comm hB hI0 n] at h')⟩
      rcases lt_trichotomy hB hI0 i r with hir | rfl | hri
      · have hdi := hdvd_iff ((relPrime_comm hB hI0).mp (hrel i r hir (le_of_lt hrlk)))
        simpa [lt_trans hB hI0 hir (lt_add_one hB r), hir] using (hprev i hik).trans hdi
      · exact ⟨fun _ => (dvd_def _ _).mpr ⟨n, mul_comm hB hI0 _ n⟩,
          fun _ => ⟨lt_add_one hB i, hrP⟩⟩
      · have hdi := hdvd_iff (hrel r i hri (le_of_lt hik))
        have hnot : ¬ lt i (add r one) := fun hlt =>
          lt_irrefl hB hI0 r (lt_of_lt_of_le hB hI0 hri ((lt_add_one_iff hB).mp hlt))
        have hnr : ¬ lt i r := lt_asymm hB hI0 hri
        simpa [hnot, hnr] using (hprev i hik).trans hdi
    · refine ⟨n, fun _ i hik => ?_⟩
      rw [← hprev i hik, lt_add_one_iff hB, le_def]
      constructor
      · rintro ⟨hir | rfl, hiP⟩
        · exact ⟨hir, hiP⟩
        · exact absurd hiP hrP
      · rintro ⟨hir, hiP⟩
        exact ⟨.inl hir, hiP⟩
  · exact ⟨zero, fun h => absurd h hrk⟩

/-- Base case for building a `β`-witness on the empty initial segment `{i < 0 | P i}`. -/
private theorem beta_prefix_base (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {k m : N} (hm0 : lt zero m) (P : N → Prop) :
    ∃ p : N, le zero k → ∀ i : N, lt i k →
      ((lt i zero ∧ P i) ↔ dvd (add (mul m (add i one)) one) p) := by
  refine ⟨one, fun _ i _ => ⟨fun h => absurd h.1 (not_lt_zero hB i), fun hdvd => ?_⟩⟩
  have heq : add (mul m (add i one)) one = add zero one := by
    rw [zero_add hB hI0]; exact (dvd_one_iff hB hI0).mp hdvd
  exact absurd (add_one_injective hB heq)
    (mul_ne_zero hB hI0 (ne_of_lt hB hI0 hm0).symm (add_one_ne_zero hB i))

/-- In any model of `basicAxioms` and `Σ⁰₁` induction, every bounded `Σ⁰₀`-definable subset
(with number and set parameters) has a Gödel `β`-representative [S, II.2.5; DM, 5.5.8]. -/
theorem exists_representsFiniteSet_of_isSigma00 (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma00)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (k : N) :
    ∃ c : N, RepresentsFiniteSet c {i : N | lt i k ∧ φ.Realize M (Fin.snoc xs i) Xs} := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨m, hm0, -, hrel⟩ := exists_pairwise_relPrime_mul_add_one hB hI k
  let φ' : BareFormula L2 (n + 5) s :=
    φ.substBoundN (Fin.snoc (fun j : Fin n => &(Fin.castAdd 5 j)) (&(Fin.last (n + 4))))
  let ψ : BareFormula L2 (n + 3) s :=
    ∃ⁿ (leFormula (&(Fin.last (n + 2)).castSucc) (&(Fin.last n).castSucc.castSucc.castSucc) ⟹
      allLtN (&(Fin.last n).castSucc.castSucc.castSucc)
        ((ltFormula (&(Fin.last (n + 4))) (&(Fin.last (n + 2)).castSucc.castSucc) ⊓ φ') ⇔
          dvdFormula
            (&(Fin.last (n + 1)).castSucc.castSucc.castSucc * (&(Fin.last (n + 4)) + 1) + 1)
            (&(Fin.last (n + 3)).castSucc)))
  have hψ : ψ.IsSigma0 1 := .exN (.of_isSigma00 (by simp [φ', hφ.substBoundN]))
  have hreal : ∀ r : N, ψ.Realize M (Fin.snoc (Fin.snoc (Fin.snoc xs k) m) r) Xs ↔
      ∃ p : N, le r k → ∀ i : N, lt i k →
        ((lt i r ∧ φ.Realize M (Fin.snoc xs i) Xs) ↔ dvd (add (mul m (add i one)) one) p) := by
    intro r
    simp only [ψ, φ', BareFormula.Realize, SecondOrder.BoundedFormula.realize_exN,
      SecondOrder.BoundedFormula.realize_imp, realize_leFormula, realize_allLtN,
      SecondOrder.BoundedFormula.realize_iff, SecondOrder.BoundedFormula.realize_inf,
      realize_ltFormula, realize_dvdFormula hB hI0, realize_add, realize_mul, realize_one,
      SecondOrder.BoundedFormula.realize_substBoundN_snoc, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    refine exists_congr fun p => imp_congr_right fun _ => forall₂_congr fun i _ =>
      iff_congr (and_congr_right fun _ => ?_) Iff.rfl
    have hxs : (fun j : Fin n =>
        Fin.snoc (α := fun _ => N)
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs k) m) r) p) i (Fin.castAdd 5 j)) =
        xs := by
      funext j
      simp only [Fin.snoc_castAdd (m := 4), Fin.snoc_castAdd (m := 3), Fin.snoc_castAdd (m := 2),
        Fin.snoc_castAdd (m := 1), Fin.snoc_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl,
        id_eq]
    rw [hxs]
  obtain ⟨p, hp⟩ := induction_of_models_sigma0kInd hI ψ hψ (Fin.snoc (Fin.snoc xs k) m) Xs
    hreal (beta_prefix_base hB hI0 hm0 _) (fun r ih => beta_prefix_step hB hI0 hrel ih) k
  refine ⟨pair k (pair m p), k, m, p, rfl, fun i => ?_⟩
  by_cases hi : lt i k
  · simpa [betaMem_def, hi] using hp (le_refl k) i hi
  · exact ⟨fun h => absurd h.1 hi, fun h => absurd h.1 hi⟩

/-- In any model of `basicAxioms` and `Σ⁰₁` induction, every bounded coded set has a Gödel
`β`-representative [S, II.2.5; DM, 5.5.8]. -/
theorem exists_representsFiniteSet (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (X : CodedSet M) (hX : Set.Bounded lt (X : Set N)) :
    ∃ c : N, RepresentsFiniteSet c (X : Set N) := by
  obtain ⟨k, hk⟩ := hX
  let φ : BareFormula L2 1 1 := .bdMem (&0) 0
  obtain ⟨c, hc⟩ := exists_representsFiniteSet_of_isSigma00 hB hI φ (by simp [φ]) Fin.elim0 ![X] k
  have heq : {i : N | lt i k ∧ φ.Realize M (Fin.snoc Fin.elim0 i) ![X]} = (X : Set N) := by
    ext i
    simp only [φ, Set.mem_ofPred_eq, BareFormula.Realize, SecondOrder.BoundedFormula.realize_bdMem,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc_zero, Matrix.cons_val_zero]
    exact ⟨fun h => h.2, fun h => ⟨hk i h, h⟩⟩
  exact ⟨c, heq ▸ hc⟩

/-- In any model of `basicAxioms` and `Σ⁰₀` induction, any set admitting a Gödel
`β`-representative has a unique `<`-least `β`-code [S, II.2.5; DM, 5.5.9]. -/
theorem existsUnique_codesFiniteSet_of_representsFiniteSet (hB : M ⊨ basicAxioms)
    (hI0 : M ⊨ sigma0kInd 0) {c₀ : N} {X : Set N} (hc₀ : RepresentsFiniteSet c₀ X) :
    ∃! c : N, CodesFiniteSet c X := by
  rcases hc₀ with ⟨k₀, m₀, n₀, hce, hX⟩
  have hc₀' : RepresentsFiniteSet c₀ X := ⟨k₀, m₀, n₀, hce, hX⟩
  let ψ : BareFormula L2 4 0 :=
    exLtN (&3 + 1)
      (exLtN (&3 + 1)
        (exLtN (&3 + 1)
          ((&3 =' pairTerm (&4) (pairTerm (&5) (&6))) ⊓
            allLtN (&0 + &4)
              (betaMemFormula (&0) (&1) (&2) (&7) ⇔ betaMemFormula (&4) (&5) (&6) (&7)))))
  have hψ : ∀ c : N, ψ.Realize M (Fin.snoc ![k₀, m₀, n₀] c) Fin.elim0 ↔
      RepresentsFiniteSet c X := by
    intro c
    simp only [ψ, BareFormula.Realize, realize_exLtN, SecondOrder.BoundedFormula.realize_inf,
      SecondOrder.BoundedFormula.realize_equal, realize_pairTerm, realize_allLtN,
      SecondOrder.BoundedFormula.realize_iff, realize_betaMemFormula hB hI0, realize_add,
      realize_one, FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, Matrix.cons_val, representsFiniteSet_def]
    constructor
    · rintro ⟨k, -, m, -, n, -, hc, hmem⟩
      refine ⟨k, m, n, hc, fun i => (hX i).trans ?_⟩
      exact iff_of_lt_add hB hI0 (fun _ h => h.1) (fun _ h => h.1) hmem i
    · rintro ⟨k, m, n, hc, hmem⟩
      obtain ⟨hkl, hml, hnl⟩ := lt_add_one_of_eq_pair_pair hB hI0 hc
      exact ⟨k, hkl, m, hml, n, hnl, hc, fun i _ => (hX i).symm.trans (hmem i)⟩
  obtain ⟨c, hc, hmin⟩ :=
    exists_least_of_models_sigma0kInd hB hI0 ψ (.of_isSigma00 (by simp [ψ]))
      ![k₀, m₀, n₀] Fin.elim0 hψ ⟨c₀, hc₀'⟩
  exact ⟨c, ⟨hc, hmin⟩, fun c' hc' => CodesFiniteSet.unique hB hI0 hc' ⟨hc, hmin⟩⟩

/-- Every bounded coded set in a model of `basicAxioms` and `Σ⁰₁` induction has a unique
`<`-least Gödel `β`-code [S, II.2.5; DM, 5.5.9]. -/
theorem existsUnique_codesFiniteSet (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (X : CodedSet M) (hX : Set.Bounded lt (X : Set N)) :
    ∃! c : N, CodesFiniteSet c (X : Set N) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨c₀, hc₀⟩ := exists_representsFiniteSet hB hI X hX
  exact existsUnique_codesFiniteSet_of_representsFiniteSet hB hI0 hc₀

/-- In any model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension, every triple
`(k, m, n)` determines a coded set `{i < k | m · (i + 1) + 1 ∣ n}` [S, II.2.5; DM, 5.5.5]. -/
theorem exists_codedSet_betaMem (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (k m n : N) :
    ∃ X : CodedSet M, ∀ i : N, i ∈ X ↔ BetaMem k m n i := by
  let φ : BareFormula L2 4 0 := betaMemFormula (&0) (&1) (&2) (&3)
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨X, hX⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 3 0 φ hφ) ![k, m, n] Fin.elim0
  exact ⟨X, fun i => by simpa [φ] using hX i⟩

/-- In any model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension, every triple
`(k, m, n)` represents a unique coded set [S, II.2.5]. -/
theorem existsUnique_codedSet_representsFiniteSet (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (k m n : N) :
    ∃! X : CodedSet M, RepresentsFiniteSet (pair k (pair m n)) (X : Set N) := by
  obtain ⟨X, hX⟩ := exists_codedSet_betaMem hB hI hCA k m n
  refine ⟨X, ⟨k, m, n, rfl, hX⟩, fun Y hY => CodedSet.ext fun i => ?_⟩
  have heq : (Y : Set N) = (X : Set N) :=
    RepresentsFiniteSet.eq_of_representsFiniteSet hB hI hY ⟨k, m, n, rfl, hX⟩
  exact Set.ext_iff.mp heq i

/-- In any model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension, every set
admitting a Gödel `β`-representative is a coded set [S, II.2.5]. -/
theorem exists_codedSet_of_representsFiniteSet (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {c : N} {X : Set N} (hc : RepresentsFiniteSet c X) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ i ∈ X := by
  obtain ⟨k, m, n, -, hmem⟩ := hc
  obtain ⟨Y, hY⟩ := exists_codedSet_betaMem hB hI hCA k m n
  exact ⟨Y, fun i => (hY i).trans (hmem i).symm⟩

/-- Given a `β`-triple `(k, m, n)`, a bound `r`, and an element `p₀`, there is a
`β`-representative for the set obtained by keeping all pairs `(i, y)` with `i < r` from
`BetaMem k m n` and inserting `p₀`. -/
theorem exists_representsFiniteSet_insert_pairRestrict (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 1) (hCA : M ⊨ sigma0kCA 0) (k m n r p₀ : N) :
    ∃ c : N, RepresentsFiniteSet c
      {p : N | (BetaMem k m n p ∧ ∃ i y : N, lt i r ∧ p = pair i y) ∨ p = p₀} := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 6 0 :=
    (betaMemFormula (&0) (&1) (&2) (&5) ⊓
      exLtN (&3) (exLtN (&0) (&5 =' pairTerm (&6) (&7)))) ⊔ (&5 =' &4)
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨S, hS⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 5 0 φ hφ)
    ![k, m, n, r, p₀] Fin.elim0
  have hmem : ∀ p : N, p ∈ S ↔
      (BetaMem k m n p ∧ ∃ i y : N, lt i r ∧ p = pair i y) ∨ p = p₀ := fun p => by
    have hp := hS p
    simp only [φ, BareFormula.Realize, SecondOrder.BoundedFormula.realize_sup,
      SecondOrder.BoundedFormula.realize_inf, realize_betaMemFormula hB hI0, realize_exLtN,
      SecondOrder.BoundedFormula.realize_equal, realize_pairTerm,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr] at hp
    rw [hp]
    refine or_congr_left (and_congr_right fun hb => ?_)
    constructor
    · rintro ⟨i, hi, y, -, heq⟩
      exact ⟨i, y, hi, heq⟩
    · rintro ⟨i, y, hi, heq⟩
      exact ⟨i, hi, y, right_lt_of_betaMem_pair hB hI0 (heq ▸ hb), heq⟩
  have hSbd : Set.Bounded lt (S : Set N) := ⟨add k (add p₀ one), fun p hp => by
    rcases (hmem p).mp hp with ⟨hb, _⟩ | rfl
    · exact lt_of_lt_of_le hB hI0 ((betaMem_def _ _ _ _).mp hb).1 (le_add_right hB hI0 _ _)
    · exact lt_of_lt_of_le hB hI0 (lt_add_one hB _) (le_add_left hB hI0 _ _)⟩
  obtain ⟨c, hc⟩ := exists_representsFiniteSet hB hI S hSbd
  have hSeq : (S : Set N) =
      {p : N | (BetaMem k m n p ∧ ∃ i y : N, lt i r ∧ p = pair i y) ∨ p = p₀} := Set.ext hmem
  exact ⟨c, hSeq ▸ hc⟩

end Coding

end TauCeti.SecondOrderArithmetic.L2
