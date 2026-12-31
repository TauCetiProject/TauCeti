/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Pairing
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.Semantics

/-!
# Coded Cartesian products and finite tuples in models of `RCA₀`

This file develops iterated quadratic pairing tuples (`L2.tuple`), coded Cartesian products
(`Set.codedProd`), and coded `k`-th powers (`Set.codedPow`) built on `L2.pair`, together with the
bounded `Σ⁰₀` formula `L2.codedProdFormula` expressing membership in a coded Cartesian product and
closure of `M.sets` under Cartesian products and finite powers [S, §II.3.1].

## Main definitions

* `TauCeti.SecondOrderArithmetic.L2.tuple`: iterated quadratic pairing coding `Fin k → N` as an
  element of `N`.
* `Set.codedProd` and `Set.codedPow`: coded Cartesian products `{(x, y) | x ∈ X ∧ y ∈ Y}` and
  finite coded powers `{L2.tuple xs | ∀ i, xs i ∈ X}`.
* `TauCeti.SecondOrderArithmetic.L2.codedProdFormula`: bounded `Σ⁰₀` formula expressing
  membership in a coded Cartesian product.

## Main results

* `TauCeti.SecondOrderArithmetic.L2.le_tuple` and `L2.tuple_inj`: coordinate bound and injectivity
  of iterated quadratic pairing.
* `Set.pair_mem_codedProd_iff` and `Set.tuple_mem_codedPow_iff`: factor-membership recovery for
  pairs and tuples.
* `TauCeti.SecondOrderArithmetic.L2.isSigma00_codedProdFormula` and `L2.realize_codedProdFormula`:
  `Σ⁰₀`-definability of coded Cartesian products.
* `TauCeti.SecondOrderArithmetic.L2.codedProd_mem_sets` and `L2.codedPow_mem_sets`: closure of
  `M.sets` under coded Cartesian products and finite powers.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.3.1.
-/

public section

universe u' u'' v' v'' w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

section Tuples

variable {N : Type w} [L2.Structure N] {M : TauCeti.SecondOrder.Model N}

/-- Iterated quadratic pairing coding a `k`-tuple `xs : Fin k → N` as a single element of `N`. -/
def tuple : {k : ℕ} → (Fin k → N) → N
  | 0, _ => zero
  | 1, xs => xs 0
  | _ + 2, xs => pair (tuple (Fin.init xs)) (xs (Fin.last _))

@[simp] theorem tuple_zero (xs : Fin 0 → N) : tuple xs = zero :=
  (rfl)

@[simp] theorem tuple_one (xs : Fin 1 → N) : tuple xs = xs 0 :=
  (rfl)

@[simp] theorem tuple_add_two {k : ℕ} (xs : Fin (k + 2) → N) :
    tuple xs = pair (tuple (Fin.init xs)) (xs (Fin.last (k + 1))) :=
  (rfl)

/-- Every coordinate of a coded `k`-tuple is bounded by `tuple xs`. -/
theorem le_tuple (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    ∀ {k : ℕ} (xs : Fin k → N) (i : Fin k), le (xs i) (tuple xs)
  | 0, _, i => i.elim0
  | 1, xs, i => by
    fin_cases i
    simp [le_refl]
  | k + 2, xs, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [tuple_add_two]
      exact right_le_pair hB hI _ _
    · rw [tuple_add_two]
      exact le_trans hB hI (le_tuple hB hI (Fin.init xs) j) (left_le_pair hB hI _ _)

/-- Coded `k`-tupling is injective on `Fin k → N`. -/
theorem tuple_inj (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    ∀ {k : ℕ} {xs ys : Fin k → N}, tuple xs = tuple ys ↔ xs = ys
  | 0, xs, ys => ⟨fun _ => Subsingleton.elim xs ys, fun _ => rfl⟩
  | 1, xs, ys => by
    refine ⟨fun h => funext fun i => ?_, fun h => congrArg tuple h⟩
    fin_cases i
    exact h
  | k + 2, xs, ys => by
    refine ⟨fun h => ?_, fun h => congrArg tuple h⟩
    rw [tuple_add_two, tuple_add_two] at h
    obtain ⟨hinit, hlast⟩ := (pair_inj hB hI).mp h
    have hinit' : Fin.init xs = Fin.init ys := (tuple_inj hB hI).mp hinit
    exact funext <| Fin.lastCases hlast fun j => congrFun hinit' j

end Tuples

end TauCeti.SecondOrderArithmetic.L2

namespace Set

open TauCeti.SecondOrderArithmetic TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section CodedProductsAndPowers

variable {N : Type w} [L2.Structure N] {M : TauCeti.SecondOrder.Model N}

/-- Coded Cartesian product `{(x, y) | x ∈ X ∧ y ∈ Y}` using quadratic pairing `L2.pair`. -/
def codedProd (X Y : Set N) : Set N :=
  Set.image2 L2.pair X Y

theorem codedProd_def (X Y : Set N) :
    X.codedProd Y = Set.image2 L2.pair X Y :=
  (rfl)

@[simp] theorem mem_codedProd {X Y : Set N} {p : N} :
    p ∈ X.codedProd Y ↔ ∃ x ∈ X, ∃ y ∈ Y, p = L2.pair x y := by
  rw [codedProd_def, Set.mem_image2]
  exact exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- Membership of a pair in `X.codedProd Y` recovers membership in both factors. -/
theorem pair_mem_codedProd_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {X Y : Set N} {x y : N} :
    L2.pair x y ∈ X.codedProd Y ↔ x ∈ X ∧ y ∈ Y :=
  Set.mem_image2_iff fun _ _ _ _ h => (L2.pair_inj hB hI).mp h

/-- The coded `k`-th Cartesian power `{L2.tuple xs | ∀ i, xs i ∈ X}`. -/
def codedPow (X : Set N) (k : ℕ) : Set N :=
  L2.tuple '' {xs : Fin k → N | ∀ i, xs i ∈ X}

theorem codedPow_def (X : Set N) (k : ℕ) :
    X.codedPow k = L2.tuple '' {xs : Fin k → N | ∀ i, xs i ∈ X} :=
  (rfl)

@[simp] theorem mem_codedPow {X : Set N} {k : ℕ} {p : N} :
    p ∈ X.codedPow k ↔ ∃ xs : Fin k → N, (∀ i, xs i ∈ X) ∧ p = L2.tuple xs := by
  rw [codedPow_def, Set.mem_image]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- Membership of `L2.tuple xs` in `X.codedPow k` recovers membership of every coordinate in `X`. -/
theorem tuple_mem_codedPow_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {X : Set N} {k : ℕ} {xs : Fin k → N} :
    L2.tuple xs ∈ X.codedPow k ↔ ∀ i, xs i ∈ X :=
  Function.Injective.mem_set_image fun _ _ h => (L2.tuple_inj hB hI).mp h

@[simp] theorem codedPow_zero (X : Set N) : X.codedPow 0 = {L2.zero} :=
  Set.ext fun p => by
    simp only [mem_codedPow, L2.tuple_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hp⟩ => hp, fun hp => ⟨Fin.elim0, fun i => i.elim0, hp⟩⟩

@[simp] theorem codedPow_one (X : Set N) : X.codedPow 1 = X :=
  Set.ext fun p => by
    simp only [mem_codedPow, L2.tuple_one]
    exact ⟨fun ⟨_, hxs, hp⟩ => hp ▸ hxs 0,
      fun hp => ⟨![p], fun i => by fin_cases i; exact hp, rfl⟩⟩

theorem codedPow_add_two (X : Set N) (k : ℕ) :
    X.codedPow (k + 2) = (X.codedPow (k + 1)).codedProd X :=
  Set.ext fun p => by
    simp only [mem_codedPow, mem_codedProd, L2.tuple_add_two]
    constructor
    · rintro ⟨xs, hxs, hp⟩
      exact ⟨L2.tuple (Fin.init xs), ⟨Fin.init xs, fun j => hxs j.castSucc, rfl⟩,
        xs (Fin.last (k + 1)), hxs (Fin.last (k + 1)), hp⟩
    · rintro ⟨_, ⟨ys, hys, rfl⟩, z, hz, hp⟩
      refine ⟨Fin.snoc ys z, Fin.lastCases (by simpa using hz) (fun j => by simpa using hys j), ?_⟩
      rw [Fin.init_snoc, Fin.snoc_last, hp]

end CodedProductsAndPowers

end Set

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

section ProductDefinability

/-- Bounded `Σ⁰₀` formula expressing `p ∈ X.codedProd Y` [S, II.3.1]. -/
def codedProdFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (p : L2.Term (α ⊕ Fin n)) (X Y : β ⊕ Fin s) :
    SecondOrder.BoundedFormula L2 α β n s :=
  exLtN (p + 1)
    (exLtN (p.liftAt 1 n + 1)
      ((.mem (&(Fin.last n).castSucc) X ⊓ .mem (&(Fin.last (n + 1))) Y) ⊓
        (p.liftAt 2 n =' pairTerm (&(Fin.last n).castSucc) (&(Fin.last (n + 1))))))

theorem codedProdFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (p : L2.Term (α ⊕ Fin n)) (X Y : β ⊕ Fin s) :
    codedProdFormula p X Y =
      exLtN (p + 1)
        (exLtN (p.liftAt 1 n + 1)
          ((.mem (&(Fin.last n).castSucc) X ⊓ .mem (&(Fin.last (n + 1))) Y) ⊓
            (p.liftAt 2 n =' pairTerm (&(Fin.last n).castSucc) (&(Fin.last (n + 1)))))) :=
  (rfl)

/-- Free number-variable substitution commutes with `codedProdFormula`. -/
@[simp] theorem subst_codedProdFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (p : L2.Term (α ⊕ Fin n)) (X Y : β ⊕ Fin s) :
    (codedProdFormula p X Y).subst σ =
      codedProdFormula
        (p.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) X Y := by
  simp [codedProdFormula_def, term_one_def, term_add_def, Term.subst_liftAt]

/-- Bound number-variable substitution commutes with `codedProdFormula`. -/
@[simp] theorem substBoundN_codedProdFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (p : L2.Term (α ⊕ Fin m)) (X Y : β ⊕ Fin s) :
    (codedProdFormula p X Y).substBoundN σ =
      codedProdFormula (p.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) X Y := by
  simp [codedProdFormula_def, term_one_def, term_add_def, Term.liftAt_add_one 1,
    Term.subst_liftAt_one_self_liftSubst]

/-- Relabelling free variables commutes with `codedProdFormula`. -/
@[simp] theorem relabel_codedProdFormula {α : Type u'} {α' : Type u''}
    {β : Type v'} {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β')
    (p : L2.Term (α ⊕ Fin n)) (X Y : β ⊕ Fin s) :
    (codedProdFormula p X Y).relabel f g =
      codedProdFormula (p.relabel (Sum.map f id)) (Sum.map g id X) (Sum.map g id Y) := by
  simp only [codedProdFormula_def, relabel_exLtN, SecondOrder.BoundedFormula.relabel_inf,
    SecondOrder.BoundedFormula.relabel_mem, SecondOrder.BoundedFormula.relabel_equal,
    term_one_def, term_add_def, Term.relabel_eq_subst, Term.subst_functions_apply₂,
    Term.subst_constants, Term.subst, Function.comp_apply, Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst, relabel_pairTerm]
  rw [Term.relabel_liftAt 1 n f p, Term.relabel_liftAt 2 n f p]
  simp only [Term.relabel, Sum.map_inr, id_eq]

/-- Renaming bound set variables commutes with `codedProdFormula`. -/
@[simp] theorem renameS_codedProdFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (p : L2.Term (α ⊕ Fin n)) (X Y : β ⊕ Fin s) :
    (codedProdFormula p X Y).renameS τ =
      codedProdFormula p (Sum.map id τ X) (Sum.map id τ Y) := by
  cases X <;> cases Y <;> simp [codedProdFormula_def]

/-- `codedProdFormula` is a `Σ⁰₀` formula. -/
@[simp] theorem isSigma00_codedProdFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (p : L2.Term (α ⊕ Fin n)) (X Y : β ⊕ Fin s) :
    (codedProdFormula p X Y).IsSigma00 := by
  rw [codedProdFormula_def]
  simp

variable {N : Type w} [L2.Structure N] {M : TauCeti.SecondOrder.Model N}

/-- `codedProdFormula` realizes membership in `Set.codedProd` in any model of `basicAxioms` and
`Σ⁰₀` induction. -/
@[simp] theorem realize_codedProdFormula {α : Type u'} {β : Type v'}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (p : L2.Term (α ⊕ Fin n)) (X Y : β ⊕ Fin s) :
    (codedProdFormula p X Y).Realize M v xs V Xs ↔
      p.realize (Sum.elim v xs) ∈
        ((Sum.elim V Xs X : CodedSet M) : Set N).codedProd
          ((Sum.elim V Xs Y : CodedSet M) : Set N) := by
  simp only [codedProdFormula_def, realize_exLtN, SecondOrder.BoundedFormula.realize_inf,
    SecondOrder.BoundedFormula.realize_mem, SecondOrder.BoundedFormula.realize_equal,
    realize_pairTerm, realize_add, realize_one, Term.realize_var, Function.comp_apply,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, Set.mem_codedProd, SetLike.mem_coe]
  constructor
  · rintro ⟨x, -, y, -, ⟨hx, hy⟩, hp⟩
    exact ⟨x, hx, y, hy, hp⟩
  · rintro ⟨x, hx, y, hy, hp⟩
    exact ⟨x, (lt_add_one_iff hB).mpr (hp ▸ left_le_pair hB hI x y),
      y, (lt_add_one_iff hB).mpr (hp ▸ right_le_pair hB hI x y), ⟨hx, hy⟩, hp⟩

/-- `M.sets` is closed under coded Cartesian products in any model of `basicAxioms`, `Σ⁰₀`
induction, and `Σ⁰₀` comprehension [S, II.3.1]. -/
theorem codedProd_mem_sets (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (X Y : CodedSet M) :
    (X : Set N).codedProd (Y : Set N) ∈ M.sets := by
  let φ : BareFormula L2 1 2 := codedProdFormula (&(Fin.last 0)) (Sum.inr 0) (Sum.inr 1)
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (isSigma00_codedProdFormula _ _ _)
  obtain ⟨Z, hZ⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 2 φ hφ) Fin.elim0 ![X, Y]
  have heq : (Z : Set N) = (X : Set N).codedProd (Y : Set N) := Set.ext fun p => by
    rw [SetLike.mem_coe, hZ p, BareFormula.Realize, realize_codedProdFormula hB hI]
    simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  exact heq ▸ Z.coe_mem_sets

/-- `M.sets` is closed under finite coded Cartesian powers `Set.codedPow X k`. -/
theorem codedPow_mem_sets (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (X : CodedSet M) :
    ∀ k : ℕ, (X : Set N).codedPow k ∈ M.sets
  | 0 => by
    let φ : BareFormula L2 1 0 := (&(Fin.last 0) =' 0 : BareFormula L2 1 0)
    have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
    obtain ⟨Z, hZ⟩ :=
      (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
    have heq : (Z : Set N) = (X : Set N).codedPow 0 := Set.ext fun p => by
      rw [Set.codedPow_zero, Set.mem_singleton_iff, SetLike.mem_coe, hZ p]
      simp only [φ, BareFormula.Realize, SecondOrder.BoundedFormula.realize_equal, realize_zero,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
    exact heq ▸ Z.coe_mem_sets
  | 1 => by
    rw [Set.codedPow_one]
    exact X.coe_mem_sets
  | k + 2 => by
    rw [Set.codedPow_add_two]
    exact codedProd_mem_sets hB hI hCA
      ⟨(X : Set N).codedPow (k + 1), codedPow_mem_sets hB hI hCA X (k + 1)⟩ X

end ProductDefinability

end TauCeti.SecondOrderArithmetic.L2
