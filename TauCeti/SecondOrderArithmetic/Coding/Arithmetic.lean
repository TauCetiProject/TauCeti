/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs

/-!
# Elementary arithmetic in models of `RCA₀`

This file proves the commutative ordered semiring, cancellation, bounded subtraction, predecessor,
and Euclidean division laws for the first-order part `N` of any extensional `L₂`-model satisfying
`basicAxioms` and `Σ⁰₀` induction (`sigma0kInd 0`), and in particular any model of `RCA₀`
[S, II.2.1].

All proofs work strictly with syntactic `Σ⁰₀` formulas and `Σ⁰₀` induction, requiring neither
`Δ⁰₁` comprehension nor `Σ⁰₁` induction beyond `Σ⁰₀`. The bundled Mathlib structures
`commSemiring`, `linearOrder`, and `compatibleArith` are exposed as `@[instance_reducible]`
definitions (and the `Prop`-valued `isStrictOrderedRing` and `canonicallyOrderedAdd` as theorems)
rather than global instances, so that models on `ℕ` (or types carrying existing algebraic
instances) remain free of diamonds.

## Main results

* `TauCeti.SecondOrderArithmetic.L2.add_assoc`, `add_comm`, `mul_assoc`, `mul_comm`, `mul_add`,
  `add_mul`, `add_left_cancel`, `add_right_cancel`, `mul_left_cancel`, `mul_right_cancel`:
  commutative semiring and cancellation laws in `(N, +, ·, 0, 1)`.
* `TauCeti.SecondOrderArithmetic.L2.lt_trans`, `lt_irrefl`, `lt_trichotomy`, `add_lt_add_left`,
  `add_lt_add_right`, `mul_lt_mul_left`, `mul_lt_mul_right`: strict total order and
  compatibility with `+` and `·`.
* `TauCeti.SecondOrderArithmetic.L2.exists_add_add_one_eq_of_lt` and `exists_pred`: bounded
  subtraction and predecessor.
* `TauCeti.SecondOrderArithmetic.L2.commSemiring`, `linearOrder`, `isStrictOrderedRing`,
  `canonicallyOrderedAdd`, and `compatibleArith`: local Mathlib ordered-semiring instances matching
  the `L₂`-structure on `N`.
* `TauCeti.SecondOrderArithmetic.L2.div_mod_unique` and `existsUnique_div_mod`: Euclidean division
  with unique quotient and remainder.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.2.1.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder
open FirstOrder.Language (Term)
open scoped FirstOrder TauCeti.SecondOrder

section Basic

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- `x + 1 ≠ 0` in any model of `basicAxioms`. -/
theorem add_one_ne_zero (hBasic : M ⊨ basicAxioms) (x : N) :
    L2.add x L2.one ≠ L2.zero :=
  M.satisfies_succNeZero.mp (models_basicAxioms_iff.mp hBasic .succNeZero) x

/-- Successor is injective in any model of `basicAxioms`. -/
theorem eq_of_add_one_eq_add_one (hBasic : M ⊨ basicAxioms) {x y : N}
    (h : L2.add x L2.one = L2.add y L2.one) : x = y :=
  M.satisfies_succInj.mp (models_basicAxioms_iff.mp hBasic .succInj) x y h

/-- `x + 0 = x` in any model of `basicAxioms`. -/
theorem add_zero (hBasic : M ⊨ basicAxioms) (x : N) :
    L2.add x L2.zero = x :=
  M.satisfies_addZero.mp (models_basicAxioms_iff.mp hBasic .addZero) x

/-- `x + (y + 1) = (x + y) + 1` in any model of `basicAxioms`. -/
theorem add_add_one (hBasic : M ⊨ basicAxioms) (x y : N) :
    L2.add x (L2.add y L2.one) = L2.add (L2.add x y) L2.one :=
  M.satisfies_addSucc.mp (models_basicAxioms_iff.mp hBasic .addSucc) x y

/-- `x · 0 = 0` in any model of `basicAxioms`. -/
theorem mul_zero (hBasic : M ⊨ basicAxioms) (x : N) :
    L2.mul x L2.zero = L2.zero :=
  M.satisfies_mulZero.mp (models_basicAxioms_iff.mp hBasic .mulZero) x

/-- `x · (y + 1) = x · y + x` in any model of `basicAxioms`. -/
theorem mul_add_one (hBasic : M ⊨ basicAxioms) (x y : N) :
    L2.mul x (L2.add y L2.one) = L2.add (L2.mul x y) x :=
  M.satisfies_mulSucc.mp (models_basicAxioms_iff.mp hBasic .mulSucc) x y

/-- `¬ x < 0` in any model of `basicAxioms`. -/
theorem not_lt_zero (hBasic : M ⊨ basicAxioms) (x : N) :
    ¬ L2.lt x L2.zero :=
  M.satisfies_notLtZero.mp (models_basicAxioms_iff.mp hBasic .notLtZero) x

/-- `x < y + 1 ↔ x < y ∨ x = y` in any model of `basicAxioms`. -/
theorem lt_add_one_iff (hBasic : M ⊨ basicAxioms) (x y : N) :
    L2.lt x (L2.add y L2.one) ↔ L2.lt x y ∨ x = y :=
  M.satisfies_ltSucc.mp (models_basicAxioms_iff.mp hBasic .ltSucc) x y

/-- `x < y + 1 ↔ x ≤ y` in any model of `basicAxioms`. -/
theorem lt_add_one_iff_le (hBasic : M ⊨ basicAxioms) (x y : N) :
    L2.lt x (L2.add y L2.one) ↔ L2.le x y :=
  (lt_add_one_iff hBasic x y).trans (L2.le_def x y).symm

/-- `x < x + 1` in any model of `basicAxioms`. -/
theorem lt_add_one (hBasic : M ⊨ basicAxioms) (x : N) :
    L2.lt x (L2.add x L2.one) :=
  (lt_add_one_iff hBasic x x).mpr (Or.inr rfl)

/-- `1 ≠ 0` in any model of `basicAxioms`. -/
theorem one_ne_zero (hBasic : M ⊨ basicAxioms) :
    (L2.one : N) ≠ L2.zero := by
  intro h
  have := add_one_ne_zero hBasic (L2.zero : N)
  rw [h, add_zero hBasic] at this
  exact this rfl

end Basic

private theorem sigma00_ind {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hInd : M ⊨ sigma0kInd 0) {n : ℕ} (φ : BareFormula L2 (n + 1) 0) (hφ : φ.IsSigma00)
    (ρ : Fin n → N)
    (h0 : φ.Realize M (Fin.snoc ρ L2.zero) Fin.elim0)
    (hs : ∀ x : N, φ.Realize M (Fin.snoc ρ x) Fin.elim0 →
      φ.Realize M (Fin.snoc ρ (L2.add x L2.one)) Fin.elim0)
    (x : N) : φ.Realize M (Fin.snoc ρ x) Fin.elim0 :=
  ((M.satisfies_indInstance φ).mp
    (models_sigma0kInd_iff.mp hInd n 0 φ (.sigma00 hφ))) ρ Fin.elim0 h0 hs x

section Semiring

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Associativity of addition in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem add_assoc (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y z : N) :
    L2.add (L2.add x y) z = L2.add x (L2.add y z) := by
  let x' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 0).castSucc.castSucc)
  let y' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 1).castSucc)
  let z' : L2.Term (Empty ⊕ Fin 3) := &(Fin.last 2)
  let φ : BareFormula L2 3 0 := ((x' + y') + z') =' (x' + (y' + z'))
  have h := sigma00_ind hInd φ (by simp [φ]) ![x, y]
    (by simp [φ, x', y', z', add_zero hBasic])
    (fun w ih => by
      simp only [φ, x', y', z', BoundedFormula.realize_equal, L2.realize_add, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
      rw [add_add_one hBasic, add_add_one hBasic, add_add_one hBasic, ih])
    z
  simpa [φ, x', y', z'] using h

/-- Left additive identity `0 + x = x` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem zero_add (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.add L2.zero x = x := by
  let φ : BareFormula L2 1 0 := (0 + &(Fin.last 0)) =' &(Fin.last 0)
  have h := sigma00_ind hInd φ (by simp [φ]) Fin.elim0
    (by
      simp only [φ, BoundedFormula.realize_equal, L2.realize_add, L2.realize_zero,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
      exact add_zero hBasic L2.zero)
    (fun w ih => by
      simp only [φ, BoundedFormula.realize_equal, L2.realize_add, L2.realize_zero,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last] at ih ⊢
      rw [add_add_one hBasic, ih])
    x
  simpa only [φ, BoundedFormula.realize_equal, L2.realize_add, L2.realize_zero,
    Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last] using h

private theorem one_add (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.add L2.one x = L2.add x L2.one := by
  let φ : BareFormula L2 1 0 := (1 + &(Fin.last 0)) =' (&(Fin.last 0) + 1)
  have h := sigma00_ind hInd φ (by simp [φ]) Fin.elim0
    (by
      simp only [φ, BoundedFormula.realize_equal, L2.realize_add, L2.realize_one,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
      rw [add_zero hBasic, zero_add hBasic hInd])
    (fun w ih => by
      simp only [φ, BoundedFormula.realize_equal, L2.realize_add, L2.realize_one,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last] at ih ⊢
      rw [add_add_one hBasic, ih])
    x
  simpa only [φ, BoundedFormula.realize_equal, L2.realize_add, L2.realize_one,
    Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last] using h

/-- Commutativity of addition in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem add_comm (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y : N) :
    L2.add x y = L2.add y x := by
  let φ : BareFormula L2 2 0 := (&((Fin.last 0).castSucc) + &(Fin.last 1)) ='
    (&(Fin.last 1) + &((Fin.last 0).castSucc))
  have h := sigma00_ind hInd φ (by simp [φ]) ![x]
    (by simp [φ, add_zero hBasic, zero_add hBasic hInd])
    (fun w ih => by
      simp only [φ, BoundedFormula.realize_equal, L2.realize_add, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
      rw [add_add_one hBasic, ih, add_assoc hBasic hInd, ← one_add hBasic hInd (![x] (Fin.last 0)),
        ← add_assoc hBasic hInd])
    y
  simpa [φ] using h

/-- Right additive cancellation in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem add_right_cancel (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x y z : N}
    (h : L2.add x z = L2.add y z) : x = y := by
  let x' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 0).castSucc.castSucc)
  let y' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 1).castSucc)
  let z' : L2.Term (Empty ⊕ Fin 3) := &(Fin.last 2)
  let φ : BareFormula L2 3 0 := ((x' + z') =' (y' + z')) ⟹ (x' =' y')
  have hres := sigma00_ind hInd φ (by simp [φ]) ![x, y]
    (by simp [φ, x', y', z', add_zero hBasic])
    (fun w ih => by
      simp only [φ, x', y', z', BoundedFormula.realize_imp, BoundedFormula.realize_equal,
        L2.realize_add, Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc,
        Fin.snoc_last] at ih ⊢
      intro hw
      rw [add_add_one hBasic, add_add_one hBasic] at hw
      exact ih (eq_of_add_one_eq_add_one hBasic hw))
    z
  have hres' : L2.add x z = L2.add y z → x = y := by
    simpa [φ, x', y', z'] using hres
  exact hres' h

/-- Left additive cancellation in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem add_left_cancel (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x y z : N}
    (h : L2.add x y = L2.add x z) : y = z := by
  rw [add_comm hBasic hInd x y, add_comm hBasic hInd x z] at h
  exact add_right_cancel hBasic hInd h

/-- Left multiplicative absorbing element `0 · x = 0` in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
theorem zero_mul (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.mul L2.zero x = L2.zero := by
  let φ : BareFormula L2 1 0 := (0 * &(Fin.last 0)) =' 0
  have h := sigma00_ind hInd φ (by simp [φ]) Fin.elim0
    (by
      simp only [φ, BoundedFormula.realize_equal, L2.realize_mul, L2.realize_zero,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
      exact mul_zero hBasic L2.zero)
    (fun w ih => by
      simp only [φ, BoundedFormula.realize_equal, L2.realize_mul, L2.realize_zero,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last] at ih ⊢
      rw [mul_add_one hBasic, ih, add_zero hBasic])
    x
  simpa only [φ, BoundedFormula.realize_equal, L2.realize_mul, L2.realize_zero,
    Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last] using h

/-- Right multiplicative identity `x · 1 = x` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem mul_one (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.mul x L2.one = x := by
  conv_lhs => rw [← zero_add hBasic hInd L2.one]
  rw [mul_add_one hBasic, mul_zero hBasic, zero_add hBasic hInd]

private theorem add_one_mul (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y : N) :
    L2.mul (L2.add x L2.one) y = L2.add (L2.mul x y) y := by
  let x' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let y' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 := ((x' + 1) * y') =' ((x' * y') + y')
  have h := sigma00_ind hInd φ (by simp [φ]) ![x]
    (by simp [φ, x', y', mul_zero hBasic, add_zero hBasic])
    (fun w ih => by
      simp only [φ, x', y', BoundedFormula.realize_equal, L2.realize_mul, L2.realize_add,
        L2.realize_one, Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc,
        Fin.snoc_last] at ih ⊢
      rw [mul_add_one hBasic, ih, mul_add_one hBasic, add_assoc hBasic hInd, add_assoc hBasic hInd,
        add_add_one hBasic, add_comm hBasic hInd w (![x] (Fin.last 0)), add_add_one hBasic,
        add_assoc hBasic hInd, ← add_add_one hBasic])
    y
  simpa [φ, x', y'] using h

/-- Commutativity of multiplication in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem mul_comm (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y : N) :
    L2.mul x y = L2.mul y x := by
  let x' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let y' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 := (x' * y') =' (y' * x')
  have h := sigma00_ind hInd φ (by simp [φ]) ![x]
    (by simp [φ, x', y', mul_zero hBasic, zero_mul hBasic hInd])
    (fun w ih => by
      simp only [φ, x', y', BoundedFormula.realize_equal, L2.realize_mul, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
      rw [mul_add_one hBasic, ih, add_one_mul hBasic hInd])
    y
  simpa [φ, x', y'] using h

/-- Left multiplicative identity `1 · x = x` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem one_mul (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.mul L2.one x = x := by
  rw [mul_comm hBasic hInd, mul_one hBasic hInd]

/-- Left distributivity `x · (y + z) = x · y + x · z` in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
theorem mul_add (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y z : N) :
    L2.mul x (L2.add y z) = L2.add (L2.mul x y) (L2.mul x z) := by
  let x' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 0).castSucc.castSucc)
  let y' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 1).castSucc)
  let z' : L2.Term (Empty ⊕ Fin 3) := &(Fin.last 2)
  let φ : BareFormula L2 3 0 := (x' * (y' + z')) =' ((x' * y') + (x' * z'))
  have h := sigma00_ind hInd φ (by simp [φ]) ![x, y]
    (by simp [φ, x', y', z', add_zero hBasic, mul_zero hBasic])
    (fun w ih => by
      simp only [φ, x', y', z', BoundedFormula.realize_equal, L2.realize_mul, L2.realize_add,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc,
        Fin.snoc_last] at ih ⊢
      rw [add_add_one hBasic, mul_add_one hBasic, ih, mul_add_one hBasic, add_assoc hBasic hInd])
    z
  simpa [φ, x', y', z'] using h

/-- Right distributivity `(x + y) · z = x · z + y · z` in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
theorem add_mul (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y z : N) :
    L2.mul (L2.add x y) z = L2.add (L2.mul x z) (L2.mul y z) := by
  rw [mul_comm hBasic hInd (L2.add x y) z, mul_add hBasic hInd, mul_comm hBasic hInd z x,
    mul_comm hBasic hInd z y]

/-- Associativity of multiplication in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem mul_assoc (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y z : N) :
    L2.mul (L2.mul x y) z = L2.mul x (L2.mul y z) := by
  let x' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 0).castSucc.castSucc)
  let y' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 1).castSucc)
  let z' : L2.Term (Empty ⊕ Fin 3) := &(Fin.last 2)
  let φ : BareFormula L2 3 0 := ((x' * y') * z') =' (x' * (y' * z'))
  have h := sigma00_ind hInd φ (by simp [φ]) ![x, y]
    (by simp [φ, x', y', z', mul_zero hBasic])
    (fun w ih => by
      simp only [φ, x', y', z', BoundedFormula.realize_equal, L2.realize_mul, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
      rw [mul_add_one hBasic, ih, mul_add_one hBasic, mul_add hBasic hInd])
    z
  simpa [φ, x', y', z'] using h

end Semiring

section Order

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- `0 ≤ x` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem zero_le (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.le L2.zero x := by
  let φ : BareFormula L2 1 0 := L2.leFormula 0 (&(Fin.last 0))
  have h := sigma00_ind hInd φ (by simp [φ]) Fin.elim0
    (by
      simp only [φ, L2.realize_leFormula, L2.realize_zero, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
      exact (L2.le_def _ _).mpr (Or.inr rfl))
    (fun w ih => by
      simp only [φ, L2.realize_leFormula, L2.realize_zero, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last] at ih ⊢
      exact (L2.le_def _ _).mpr (Or.inl ((lt_add_one_iff_le hBasic L2.zero w).mpr ih)))
    x
  simpa only [φ, L2.realize_leFormula, L2.realize_zero, Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last] using h

/-- Every nonzero element is strictly positive in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
theorem zero_lt_of_ne_zero (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x : N}
    (hx : x ≠ L2.zero) : L2.lt L2.zero x :=
  ((L2.le_def _ _).mp (zero_le hBasic hInd x)).resolve_right hx.symm

/-- Transitivity of `<` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem lt_trans (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x y z : N}
    (hxy : L2.lt x y) (hyz : L2.lt y z) : L2.lt x z := by
  let φ : BareFormula L2 1 0 :=
    L2.allLtN (&(Fin.last 0))
      (L2.allLtN (&(Fin.last 1)) (L2.ltFormula (&(Fin.last 2)) (&((Fin.last 0).castSucc.castSucc))))
  have h := sigma00_ind hInd φ (by simp [φ]) Fin.elim0
    (by
      simp only [φ, L2.realize_allLtN, L2.realize_ltFormula, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
      intro a ha
      exact absurd ha (not_lt_zero hBasic a))
    (fun w ih => by
      simp only [φ, L2.realize_allLtN, L2.realize_ltFormula, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
      intro a ha b hb
      rcases (lt_add_one_iff hBasic a w).mp ha with haw | rfl
      · exact (lt_add_one_iff hBasic b w).mpr (Or.inl (ih a haw b hb))
      · exact (lt_add_one_iff hBasic b a).mpr (Or.inl hb))
    z
  simp only [φ, L2.realize_allLtN, L2.realize_ltFormula, Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at h
  exact h y hyz x hxy

/-- Irreflexivity of `<` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem lt_irrefl (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    ¬ L2.lt x x := by
  let φ : BareFormula L2 1 0 := ∼(L2.ltFormula (&(Fin.last 0)) (&(Fin.last 0)))
  have h := sigma00_ind hInd φ (by simp [φ]) Fin.elim0
    (by
      simp only [φ, BoundedFormula.realize_not, L2.realize_ltFormula, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
      exact not_lt_zero hBasic L2.zero)
    (fun w ih => by
      simp only [φ, BoundedFormula.realize_not, L2.realize_ltFormula, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last] at ih ⊢
      intro hww
      rcases (lt_add_one_iff hBasic (L2.add w L2.one) w).mp hww with hlt | heq
      · exact ih (lt_trans hBasic hInd (lt_add_one hBasic w) hlt)
      · have h10 : (L2.one : N) = L2.zero :=
          add_left_cancel hBasic hInd (by rw [add_zero hBasic]; exact heq)
        exact one_ne_zero hBasic h10)
    x
  simpa only [φ, BoundedFormula.realize_not, L2.realize_ltFormula, Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last] using h

/-- Asymmetry of `<` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem lt_asymm (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x y : N}
    (hxy : L2.lt x y) : ¬ L2.lt y x :=
  fun hyx => lt_irrefl hBasic hInd x (lt_trans hBasic hInd hxy hyx)

/-- Discreteness of `<`: `x < y` implies `x + 1 ≤ y`. -/
theorem add_one_le_of_lt (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x y : N}
    (h : L2.lt x y) : L2.le (L2.add x L2.one) y := by
  let φ : BareFormula L2 1 0 :=
    L2.allLtN (&(Fin.last 0)) (L2.leFormula (&(Fin.last 1) + 1) (&((Fin.last 0).castSucc)))
  have hres := sigma00_ind hInd φ (by simp [φ]) Fin.elim0
    (by
      simp only [φ, L2.realize_allLtN, L2.realize_leFormula, L2.realize_add, L2.realize_one,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
      intro a ha
      exact absurd ha (not_lt_zero hBasic a))
    (fun w ih => by
      simp only [φ, L2.realize_allLtN, L2.realize_leFormula, L2.realize_add, L2.realize_one,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc,
        Fin.snoc_last] at ih ⊢
      intro a ha
      rcases (lt_add_one_iff hBasic a w).mp ha with haw | rfl
      · exact (L2.le_def _ _).mpr
          (Or.inl ((lt_add_one_iff_le hBasic (L2.add a L2.one) w).mpr (ih a haw)))
      · exact (L2.le_def _ _).mpr (Or.inr rfl))
    y
  simp only [φ, L2.realize_allLtN, L2.realize_leFormula, L2.realize_add, L2.realize_one,
    Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at hres
  exact hres x h

/-- Trichotomy of `<` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem lt_trichotomy (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y : N) :
    L2.lt x y ∨ x = y ∨ L2.lt y x := by
  let x' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let y' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 := L2.ltFormula x' y' ⊔ (x' =' y') ⊔ L2.ltFormula y' x'
  have h := sigma00_ind hInd φ (by simp [φ]) ![x]
    (by
      simp only [φ, x', y', BoundedFormula.realize_sup, L2.realize_ltFormula,
        BoundedFormula.realize_equal, Term.realize_var, Function.comp_apply, Sum.elim_inr,
        Fin.snoc_castSucc, Fin.snoc_last]
      rcases (L2.le_def _ _).mp (zero_le hBasic hInd x) with h0x | h0x
      · exact Or.inr h0x
      · exact Or.inl (Or.inr h0x.symm))
    (fun w ih => by
      simp only [φ, x', y', BoundedFormula.realize_sup, L2.realize_ltFormula,
        BoundedFormula.realize_equal, Term.realize_var, Function.comp_apply, Sum.elim_inr,
        Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
      rcases ih with (hlt | heq) | hgt
      · exact Or.inl (Or.inl ((lt_add_one_iff hBasic _ w).mpr (Or.inl hlt)))
      · exact Or.inl (Or.inl (heq ▸ lt_add_one hBasic w))
      · rcases (L2.le_def _ _).mp (add_one_le_of_lt hBasic hInd hgt) with hlt' | heq'
        · exact Or.inr hlt'
        · exact Or.inl (Or.inr heq'.symm))
    y
  simpa [φ, x', y', or_assoc] using h

/-- Bounded subtraction: if `m < n`, there exists `k < n` with `(m + k) + 1 = n`. -/
theorem exists_add_add_one_eq_of_lt (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0)
    {m n : N} (h : L2.lt m n) :
    ∃ k : N, L2.lt k n ∧ L2.add (L2.add m k) L2.one = n := by
  let m' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let n' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 :=
    L2.ltFormula m' n' ⟹
      L2.exLtN n' (((&((Fin.last 0).castSucc.castSucc) + &(Fin.last 2)) + 1) ='
        &((Fin.last 1).castSucc))
  have hres := sigma00_ind hInd φ (by simp [φ]) ![m]
    (by simp [φ, m', n', not_lt_zero hBasic])
    (fun w ih => by
      simp only [φ, m', n', BoundedFormula.realize_imp, L2.realize_ltFormula, L2.realize_exLtN,
        BoundedFormula.realize_equal, L2.realize_add, L2.realize_one, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
      intro hw
      rcases (lt_add_one_iff hBasic _ w).mp hw with hmw | heq
      · obtain ⟨k, hk, hmk⟩ := ih hmw
        refine ⟨L2.add k L2.one, ?_, by rw [add_add_one hBasic, hmk]⟩
        exact (lt_add_one_iff_le hBasic _ w).mpr (add_one_le_of_lt hBasic hInd hk)
      · exact ⟨L2.zero,
          (lt_add_one_iff_le hBasic L2.zero w).mpr (zero_le hBasic hInd w),
          by rw [add_zero hBasic, heq]⟩)
    n
  have hres' : L2.lt m n → ∃ k : N, L2.lt k n ∧ L2.add (L2.add m k) L2.one = n := by
    simpa [φ, m', n'] using hres
  exact hres' h

/-- Every nonzero element has a predecessor strictly below it. -/
theorem exists_pred (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {n : N}
    (hn : n ≠ L2.zero) : ∃ m : N, L2.lt m n ∧ L2.add m L2.one = n := by
  obtain ⟨m, hm, hsum⟩ := exists_add_add_one_eq_of_lt hBasic hInd
    (zero_lt_of_ne_zero hBasic hInd hn)
  rw [zero_add hBasic hInd] at hsum
  exact ⟨m, hm, hsum⟩

private theorem lt_add_add_one (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (m k : N) :
    L2.lt m (L2.add (L2.add m k) L2.one) := by
  let m' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let k' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 := L2.ltFormula m' ((m' + k') + 1)
  have h := sigma00_ind hInd φ (by simp [φ]) ![m]
    (by simp [φ, m', k', add_zero hBasic, lt_add_one hBasic])
    (fun w ih => by
      simp only [φ, m', k', L2.realize_ltFormula, L2.realize_add, L2.realize_one, Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
      rw [add_add_one hBasic]
      exact (lt_add_one_iff hBasic _ _).mpr (Or.inl ih))
    k
  simpa [φ, m', k'] using h

/-- Right strict monotonicity of addition. -/
theorem add_lt_add_right (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b : N}
    (hab : L2.lt a b) (c : N) : L2.lt (L2.add a c) (L2.add b c) := by
  obtain ⟨k, _, rfl⟩ := exists_add_add_one_eq_of_lt hBasic hInd hab
  have heq : L2.add (L2.add (L2.add a k) L2.one) c = L2.add (L2.add (L2.add a c) k) L2.one := by
    rw [add_assoc hBasic hInd, one_add hBasic hInd, ← add_assoc hBasic hInd,
      add_assoc hBasic hInd a k c, add_comm hBasic hInd k c, ← add_assoc hBasic hInd a c k]
  rw [heq]
  exact lt_add_add_one hBasic hInd (L2.add a c) k

/-- Left strict monotonicity of addition. -/
theorem add_lt_add_left (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b : N}
    (hab : L2.lt a b) (c : N) : L2.lt (L2.add c a) (L2.add c b) := by
  rw [add_comm hBasic hInd c a, add_comm hBasic hInd c b]
  exact add_lt_add_right hBasic hInd hab c

/-- Right strict monotonicity of multiplication by a positive element. -/
theorem mul_lt_mul_right (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b c : N}
    (hab : L2.lt a b) (hc : L2.lt L2.zero c) : L2.lt (L2.mul a c) (L2.mul b c) := by
  obtain ⟨k, _, rfl⟩ := exists_add_add_one_eq_of_lt hBasic hInd hab
  have hc0 : c ≠ L2.zero := fun h => lt_irrefl hBasic hInd L2.zero (by rwa [h] at hc)
  obtain ⟨d, _, rfl⟩ := exists_pred hBasic hInd hc0
  rw [add_mul hBasic hInd, one_mul hBasic hInd, add_mul hBasic hInd,
    add_assoc hBasic hInd, add_add_one hBasic, ← add_assoc hBasic hInd]
  exact lt_add_add_one hBasic hInd _ _

/-- Left strict monotonicity of multiplication by a positive element. -/
theorem mul_lt_mul_left (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b c : N}
    (ha : L2.lt L2.zero a) (hbc : L2.lt b c) : L2.lt (L2.mul a b) (L2.mul a c) := by
  rw [mul_comm hBasic hInd a b, mul_comm hBasic hInd a c]
  exact mul_lt_mul_right hBasic hInd hbc ha

/-- Right cancellation for multiplication by a nonzero element. -/
theorem mul_right_cancel (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b c : N}
    (hc : c ≠ L2.zero) (h : L2.mul a c = L2.mul b c) : a = b := by
  have hcpos := zero_lt_of_ne_zero hBasic hInd hc
  rcases lt_trichotomy hBasic hInd a b with hlt | heq | hgt
  · exact absurd (h ▸ mul_lt_mul_right hBasic hInd hlt hcpos) (lt_irrefl hBasic hInd _)
  · exact heq
  · exact absurd (h ▸ mul_lt_mul_right hBasic hInd hgt hcpos) (lt_irrefl hBasic hInd _)

/-- Left cancellation for multiplication by a nonzero element. -/
theorem mul_left_cancel (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b c : N}
    (ha : a ≠ L2.zero) (h : L2.mul a b = L2.mul a c) : b = c := by
  rw [mul_comm hBasic hInd a b, mul_comm hBasic hInd a c] at h
  exact mul_right_cancel hBasic hInd ha h

end Order

section Instances

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- The commutative semiring structure induced on the first-order part of a model of `basicAxioms`
and `Σ⁰₀` induction. Marked `@[instance_reducible]` rather than `instance` to avoid diamonds with
standard algebraic instances (e.g., on `ℕ`). -/
@[instance_reducible]
def commSemiring (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) : CommSemiring N where
  zero := L2.zero
  one := L2.one
  add := L2.add
  mul := L2.mul
  nsmul := @nsmulRec N ⟨L2.zero⟩ ⟨L2.add⟩
  npow := @npowRec N ⟨L2.one⟩ ⟨L2.mul⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc := add_assoc hBasic hInd
  zero_add := zero_add hBasic hInd
  add_zero := add_zero hBasic
  add_comm := add_comm hBasic hInd
  left_distrib := mul_add hBasic hInd
  right_distrib := add_mul hBasic hInd
  zero_mul := zero_mul hBasic hInd
  mul_zero := mul_zero hBasic
  mul_assoc := mul_assoc hBasic hInd
  one_mul := one_mul hBasic hInd
  mul_one := mul_one hBasic hInd
  mul_comm := mul_comm hBasic hInd

/-- The linear order induced on the first-order part of a model of `basicAxioms` and `Σ⁰₀`
induction. Marked `@[instance_reducible]` rather than `instance` to avoid diamonds with standard
order instances (e.g., on `ℕ`). -/
@[instance_reducible]
noncomputable def linearOrder (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) :
    LinearOrder N where
  le := L2.le
  lt := L2.lt
  le_refl _ := (L2.le_def _ _).mpr (Or.inr rfl)
  le_trans a b c hab hbc := by
    rcases (L2.le_def _ _).mp hab with hab | rfl
    · rcases (L2.le_def _ _).mp hbc with hbc | rfl
      · exact (L2.le_def _ _).mpr (Or.inl (lt_trans hBasic hInd hab hbc))
      · exact (L2.le_def _ _).mpr (Or.inl hab)
    · exact hbc
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨(L2.le_def _ _).mpr (Or.inl hab), fun hba => ?_⟩
      rcases (L2.le_def _ _).mp hba with hba | rfl
      · exact lt_asymm hBasic hInd hab hba
      · exact lt_irrefl hBasic hInd b hab
    · rintro ⟨hab, hnot⟩
      rcases (L2.le_def _ _).mp hab with hab | rfl
      · exact hab
      · exact absurd ((L2.le_def _ _).mpr (Or.inr rfl)) hnot
  le_antisymm a b hab hba := by
    rcases (L2.le_def _ _).mp hab with hab | rfl
    · rcases (L2.le_def _ _).mp hba with hba | rfl
      · exact absurd hba (lt_asymm hBasic hInd hab)
      · rfl
    · rfl
  le_total a b := by
    rcases lt_trichotomy hBasic hInd a b with hlt | rfl | hgt
    · exact Or.inl ((L2.le_def _ _).mpr (Or.inl hlt))
    · exact Or.inl ((L2.le_def _ _).mpr (Or.inr rfl))
    · exact Or.inr ((L2.le_def _ _).mpr (Or.inl hgt))
  toDecidableLE := Classical.decRel L2.le
  toDecidableEq := Classical.decEq N
  toDecidableLT := Classical.decRel L2.lt

/-- The strict ordered semiring structure induced on the first-order part of a model of
`basicAxioms` and `Σ⁰₀` induction. -/
theorem isStrictOrderedRing (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) :
    letI := commSemiring hBasic hInd
    letI := linearOrder hBasic hInd
    IsStrictOrderedRing N := by
  let := commSemiring hBasic hInd
  let := linearOrder hBasic hInd
  exact
    { add_le_add_left := fun a b hab c => by
        rcases (L2.le_def _ _).mp hab with hlt | rfl
        · exact (L2.le_def _ _).mpr (Or.inl (add_lt_add_right hBasic hInd hlt c))
        · exact (L2.le_def _ _).mpr (Or.inr rfl)
      le_of_add_le_add_left := fun a b c h => by
        rcases lt_trichotomy hBasic hInd b c with hlt | rfl | hgt
        · exact (L2.le_def _ _).mpr (Or.inl hlt)
        · exact (L2.le_def _ _).mpr (Or.inr rfl)
        · exfalso
          have hcontra : L2.lt (L2.add a c) (L2.add a b) :=
            add_lt_add_left hBasic hInd hgt a
          rcases (L2.le_def _ _).mp h with hlt' | heq'
          · exact lt_asymm hBasic hInd hcontra hlt'
          · have heq'' : L2.add a b = L2.add a c := heq'
            exact lt_irrefl hBasic hInd _ (heq'' ▸ hcontra)
      zero_le_one :=
        (L2.le_def _ _).mpr (Or.inl (zero_lt_of_ne_zero hBasic hInd (one_ne_zero hBasic)))
      exists_pair_ne := ⟨L2.one, L2.zero, one_ne_zero hBasic⟩
      mul_lt_mul_of_pos_left := fun a ha b c hbc => mul_lt_mul_left hBasic hInd ha hbc
      mul_lt_mul_of_pos_right := fun a ha b c hbc => mul_lt_mul_right hBasic hInd hbc ha }

/-- The canonically ordered addition structure induced on the first-order part of a model of
`basicAxioms` and `Σ⁰₀` induction. -/
theorem canonicallyOrderedAdd (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) :
    letI := commSemiring hBasic hInd
    letI := linearOrder hBasic hInd
    CanonicallyOrderedAdd N := by
  let := commSemiring hBasic hInd
  let := linearOrder hBasic hInd
  have hself : ∀ a b : N, L2.le a (L2.add a b) := fun a b => by
    rcases (L2.le_def _ _).mp (zero_le hBasic hInd b) with hb | rfl
    · exact (L2.le_def _ _).mpr (Or.inl (by
        simpa only [add_zero hBasic] using add_lt_add_left hBasic hInd hb a))
    · exact (L2.le_def _ _).mpr (Or.inr (add_zero hBasic a).symm)
  exact
    { exists_add_of_le := fun {a b} hab => by
        rcases (L2.le_def _ _).mp hab with hlt | rfl
        · obtain ⟨k, _, rfl⟩ := exists_add_add_one_eq_of_lt hBasic hInd hlt
          exact ⟨L2.add k L2.one, add_assoc hBasic hInd a k L2.one⟩
        · exact ⟨L2.zero, (add_zero hBasic a).symm⟩
      le_add_self := fun a b => by
        have h : L2.le a (L2.add b a) := (add_comm hBasic hInd a b).symm ▸ hself a b
        exact h
      le_self_add := hself }

/-- Compatibility of the local `commSemiring` and `linearOrder` instances with the existing
`L2.Structure N`. -/
@[instance_reducible]
def compatibleArith (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) :
    letI := commSemiring hBasic hInd
    letI := linearOrder hBasic hInd
    CompatibleArith N := by
  letI := commSemiring hBasic hInd
  letI := linearOrder hBasic hInd
  exact
    { toStructure := inferInstance
      funMap_zero := fun x => by
        rw [Subsingleton.elim x Fin.elim0]
        exact L2.zero_def.symm
      funMap_one := fun x => by
        rw [Subsingleton.elim x Fin.elim0]
        exact L2.one_def.symm
      funMap_add := fun x => by
        have hx : x = ![x 0, x 1] := funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
        rw [hx]
        exact (L2.add_def (x 0) (x 1)).symm
      funMap_mul := fun x => by
        have hx : x = ![x 0, x 1] := funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
        rw [hx]
        exact (L2.mul_def (x 0) (x 1)).symm
      relMap_lt := fun x => by
        have hx : x = ![x 0, x 1] := funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩
        rw [hx]
        exact (L2.lt_def (x 0) (x 1)).symm }

end Instances

section EuclideanDivision

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Uniqueness of Euclidean quotient and remainder in any model of `basicAxioms` and `Σ⁰₀`
induction. The hypothesis `r₁ < b` implies `b ≠ 0`, so no separate nonzero assumption is needed. -/
theorem div_mod_unique (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0)
    {b q₁ r₁ q₂ r₂ : N}
    (h : L2.add (L2.mul b q₁) r₁ = L2.add (L2.mul b q₂) r₂)
    (hr₁ : L2.lt r₁ b) (hr₂ : L2.lt r₂ b) : q₁ = q₂ ∧ r₁ = r₂ := by
  let := commSemiring hBasic hInd
  let := linearOrder hBasic hInd
  let := isStrictOrderedRing hBasic hInd
  let := canonicallyOrderedAdd hBasic hInd
  let := compatibleArith hBasic hInd
  have hq_not_lt : ∀ {q q' r r' : N}, b * q + r = b * q' + r' → r < b → ¬ q < q' := by
    intro q q' r r' heq hr hlt
    have hq1 : q + 1 ≤ q' := by
      simpa only [L2.le_iff, L2.add_eq, L2.one_eq, L2.lt_iff] using
        add_one_le_of_lt hBasic hInd ((L2.lt_iff q q').mpr hlt)
    have hstep : b * q + r < b * q' + r' := by
      calc b * q + r < b * q + b := _root_.add_lt_add_right hr (b * q)
        _ = b * (q + 1) := by rw [_root_.mul_add, _root_.mul_one]
        _ ≤ b * q' := mul_le_mul_of_nonneg_left hq1 _root_.zero_le
        _ ≤ b * q' + r' := le_self_add
    exact _root_.lt_irrefl _ (heq ▸ hstep)
  simp only [L2.add_eq, L2.mul_eq, L2.lt_iff] at h hr₁ hr₂
  have hq : q₁ = q₂ := by
    rcases _root_.lt_trichotomy q₁ q₂ with hlt | heq | hgt
    · exact absurd hlt (hq_not_lt h hr₁)
    · exact heq
    · exact absurd hgt (hq_not_lt h.symm hr₂)
  subst hq
  exact ⟨rfl, _root_.add_left_cancel h⟩

private theorem exists_div_mod_aux (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0)
    (a b : N) (hb : b ≠ L2.zero) :
    ∃ q r : N, L2.lt q (L2.add a L2.one) ∧ L2.lt r b ∧ a = L2.add (L2.mul b q) r := by
  let b' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let a' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 :=
    ∼(b' =' 0) ⟹
      L2.exLtN (a' + 1)
        (L2.exLtN (&((Fin.last 0).castSucc.castSucc))
          (&((Fin.last 1).castSucc.castSucc) ='
            ((&((Fin.last 0).castSucc.castSucc.castSucc) * &((Fin.last 2).castSucc)) +
              &(Fin.last 3))))
  have hres := sigma00_ind hInd φ (by simp [φ]) ![b]
    (by
      simp only [φ, b', a', BoundedFormula.realize_imp, BoundedFormula.realize_not,
        BoundedFormula.realize_equal, L2.realize_zero, L2.realize_exLtN, L2.realize_add,
        L2.realize_mul, L2.realize_one, Term.realize_var, Function.comp_apply, Sum.elim_inr,
        Fin.snoc_castSucc, Fin.snoc_last]
      intro hb0
      exact ⟨L2.zero, lt_add_one hBasic L2.zero, L2.zero, zero_lt_of_ne_zero hBasic hInd hb0,
        by rw [mul_zero hBasic, add_zero hBasic]⟩)
    (fun w ih => by
      simp only [φ, b', a', BoundedFormula.realize_imp, BoundedFormula.realize_not,
        BoundedFormula.realize_equal, L2.realize_zero, L2.realize_exLtN, L2.realize_add,
        L2.realize_mul, L2.realize_one, Term.realize_var, Function.comp_apply, Sum.elim_inr,
        Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
      intro hb0
      obtain ⟨q, hq, r, hr, hw⟩ := ih hb0
      rcases (L2.le_def _ _).mp (add_one_le_of_lt hBasic hInd hr) with hr' | hr'
      · refine ⟨q, (lt_add_one_iff hBasic q _).mpr (Or.inl hq), L2.add r L2.one, hr', ?_⟩
        rw [hw, add_assoc hBasic hInd]
      · refine ⟨L2.add q L2.one,
          (lt_add_one_iff_le hBasic _ _).mpr (add_one_le_of_lt hBasic hInd hq),
          L2.zero, zero_lt_of_ne_zero hBasic hInd hb0, ?_⟩
        rw [hw, add_assoc hBasic hInd, hr', ← mul_add_one hBasic, add_zero hBasic])
    a
  have hres' : b ≠ L2.zero →
      ∃ q r : N, L2.lt q (L2.add a L2.one) ∧ L2.lt r b ∧ a = L2.add (L2.mul b q) r := by
    simpa [φ, b', a'] using hres
  exact hres' hb

/-- Euclidean division with unique quotient and remainder in any model of `basicAxioms` and `Σ⁰₀`
induction [S, II.2.1]. -/
theorem existsUnique_div_mod (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0)
    (a b : N) (hb : b ≠ L2.zero) :
    ∃! p : N × N, a = L2.add (L2.mul b p.1) p.2 ∧ L2.lt p.2 b := by
  obtain ⟨q, r, _, hr, heq⟩ := exists_div_mod_aux hBasic hInd a b hb
  refine ⟨(q, r), ⟨heq, hr⟩, fun ⟨q', r'⟩ ⟨heq', hr'⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := div_mod_unique hBasic hInd (heq'.symm.trans heq) hr' hr
  rfl

end EuclideanDivision

end TauCeti.SecondOrderArithmetic.L2
