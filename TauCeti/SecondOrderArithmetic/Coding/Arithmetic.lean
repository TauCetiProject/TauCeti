/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Basic

/-!
# Elementary arithmetic in models of `RCA₀`

This file proves the commutative ordered semiring, cancellation, bounded subtraction, and
predecessor laws for the first-order part `N` of any extensional `L₂`-model satisfying
`basicAxioms` and `Σ⁰₀` induction (`sigma0kInd 0`), and in particular any model of `RCA₀`
[S, II.2.1]. As a further result deduced from these laws, it establishes Euclidean division with
unique quotient and remainder for any nonzero divisor.

All model-internal inductions use strictly syntactic `Σ⁰₀` formulas and `sigma0kInd 0`, requiring
neither `Δ⁰₁` comprehension nor `Σ⁰₁` induction beyond `Σ⁰₀`. The resulting arithmetic provides the
foundation for internal coding inside models of `RCA₀`. The bundled Mathlib structures
`commSemiring`, `linearOrder`, and `compatibleArith` are exposed (`@[expose, instance_reducible]`)
rather than registered as global instances so downstream modules can unify them with the ambient
`L2.Structure N` without creating diamonds on `ℕ` (or other types carrying existing algebraic
instances).

## Main results

* `TauCeti.SecondOrderArithmetic.L2.add_assoc`, `zero_add`, `add_comm`, `zero_mul`, `mul_one`,
  `one_mul`, `mul_comm`, `mul_add`, `add_mul`, `mul_assoc`, `add_left_cancel`, `add_right_cancel`,
  `mul_left_cancel₀`, `mul_right_cancel₀`: commutative semiring and cancellation laws in
  `(N, +, ·, 0, 1)`.
* `TauCeti.SecondOrderArithmetic.L2.le_self_add`, `zero_le`, `pos_of_ne_zero`, `lt_trans`,
  `lt_irrefl`, `add_one_le_of_lt`, `lt_trichotomy`, `add_lt_add_left`, `add_lt_add_right`,
  `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right`: strict total order and compatibility with
  `+` and `·`.
* `TauCeti.SecondOrderArithmetic.L2.exists_add_add_one_eq_of_lt` and `exists_pred`: bounded
  subtraction and predecessor.
* `TauCeti.SecondOrderArithmetic.L2.commSemiring`, `linearOrder`, `compatibleArith`,
  `compatibleArith_toStructure`, `isStrictOrderedRing`, and `canonicallyOrderedAdd`: local Mathlib
  ordered-semiring instances matching the `L₂`-structure on `N`.
* `TauCeti.div_mod_unique_of_add_one_le`, `TauCeti.SecondOrderArithmetic.L2.div_mod_unique`,
  `exists_div_mod`, and `existsUnique_div_mod`: Euclidean division with bounded witnesses and
  unique quotient and remainder.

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

section BasicHelpers

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

private theorem add_zero (hBasic : M ⊨ basicAxioms) (x : N) :
    L2.add x L2.zero = x :=
  M.satisfies_addZero.mp (models_basicAxioms_iff.mp hBasic .addZero) x

private theorem add_add_one (hBasic : M ⊨ basicAxioms) (x y : N) :
    L2.add x (L2.add y L2.one) = L2.add (L2.add x y) L2.one :=
  M.satisfies_addSucc.mp (models_basicAxioms_iff.mp hBasic .addSucc) x y

private theorem mul_zero (hBasic : M ⊨ basicAxioms) (x : N) :
    L2.mul x L2.zero = L2.zero :=
  M.satisfies_mulZero.mp (models_basicAxioms_iff.mp hBasic .mulZero) x

private theorem mul_add_one (hBasic : M ⊨ basicAxioms) (x y : N) :
    L2.mul x (L2.add y L2.one) = L2.add (L2.mul x y) x :=
  M.satisfies_mulSucc.mp (models_basicAxioms_iff.mp hBasic .mulSucc) x y

private theorem not_lt_zero (hBasic : M ⊨ basicAxioms) (x : N) :
    ¬ L2.lt x L2.zero :=
  M.satisfies_notLtZero.mp (models_basicAxioms_iff.mp hBasic .notLtZero) x

private theorem lt_add_one_iff_lt_or_eq (hBasic : M ⊨ basicAxioms) (x y : N) :
    L2.lt x (L2.add y L2.one) ↔ L2.lt x y ∨ x = y :=
  M.satisfies_ltSucc.mp (models_basicAxioms_iff.mp hBasic .ltSucc) x y

end BasicHelpers

section Semiring

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Associativity of addition in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem add_assoc (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y z : N) :
    L2.add (L2.add x y) z = L2.add x (L2.add y z) := by
  let x' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 0).castSucc.castSucc)
  let y' : L2.Term (Empty ⊕ Fin 3) := &((Fin.last 1).castSucc)
  let z' : L2.Term (Empty ⊕ Fin 3) := &(Fin.last 2)
  let φ : BareFormula L2 3 0 := ((x' + y') + z') =' (x' + (y' + z'))
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![x, y] Fin.elim0
    (P := fun w => L2.add (L2.add x y) w = L2.add x (L2.add y w))
    (fun w => by simp [φ, x', y', z'])
    (by simp [add_zero hBasic])
    (fun w ih => by rw [add_add_one hBasic, add_add_one hBasic, add_add_one hBasic, ih])
    z

/-- Left additive identity `0 + x = x` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem zero_add (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.add L2.zero x = x := by
  let φ : BareFormula L2 1 0 := (0 + &(Fin.last 0)) =' &(Fin.last 0)
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) Fin.elim0 Fin.elim0
    (P := fun w => L2.add L2.zero w = w)
    (fun w => by simp [φ, Fin.snoc_zero])
    (add_zero hBasic L2.zero)
    (fun w ih => by rw [add_add_one hBasic, ih])
    x

private theorem one_add (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.add L2.one x = L2.add x L2.one := by
  let φ : BareFormula L2 1 0 := (1 + &(Fin.last 0)) =' (&(Fin.last 0) + 1)
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) Fin.elim0 Fin.elim0
    (P := fun w => L2.add L2.one w = L2.add w L2.one)
    (fun w => by simp [φ, Fin.snoc_zero])
    (by rw [add_zero hBasic, zero_add hBasic hInd])
    (fun w ih => by rw [add_add_one hBasic, ih])
    x

/-- Commutativity of addition in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem add_comm (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y : N) :
    L2.add x y = L2.add y x := by
  let φ : BareFormula L2 2 0 := (&((Fin.last 0).castSucc) + &(Fin.last 1)) ='
    (&(Fin.last 1) + &((Fin.last 0).castSucc))
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![x] Fin.elim0
    (P := fun w => L2.add x w = L2.add w x)
    (fun w => by simp [φ, Fin.snoc_zero])
    (by rw [add_zero hBasic, zero_add hBasic hInd])
    (fun w ih => by
      rw [add_add_one hBasic, ih, add_assoc hBasic hInd, ← one_add hBasic hInd x,
        ← add_assoc hBasic hInd])
    y

private theorem add_right_comm (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0)
    (a b c : N) : L2.add (L2.add a b) c = L2.add (L2.add a c) b := by
  rw [add_assoc hBasic hInd, add_comm hBasic hInd b c, ← add_assoc hBasic hInd]

/-- Left multiplicative absorbing element `0 · x = 0` in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
theorem zero_mul (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.mul L2.zero x = L2.zero := by
  let φ : BareFormula L2 1 0 := (0 * &(Fin.last 0)) =' 0
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) Fin.elim0 Fin.elim0
    (P := fun w => L2.mul L2.zero w = L2.zero)
    (fun w => by simp [φ, Fin.snoc_zero])
    (mul_zero hBasic L2.zero)
    (fun w ih => by rw [mul_add_one hBasic, ih, add_zero hBasic])
    x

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
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![x] Fin.elim0
    (P := fun w => L2.mul (L2.add x L2.one) w = L2.add (L2.mul x w) w)
    (fun w => by simp [φ, x', y'])
    (by rw [mul_zero hBasic, mul_zero hBasic, add_zero hBasic])
    (fun w ih =>
      calc L2.mul (L2.add x L2.one) (L2.add w L2.one)
          = L2.add (L2.mul (L2.add x L2.one) w) (L2.add x L2.one) := mul_add_one hBasic _ _
        _ = L2.add (L2.add (L2.mul x w) w) (L2.add x L2.one) := by rw [ih]
        _ = L2.add (L2.add (L2.add (L2.mul x w) w) x) L2.one := add_add_one hBasic _ _
        _ = L2.add (L2.add (L2.add (L2.mul x w) x) w) L2.one := by
              rw [add_right_comm hBasic hInd (L2.mul x w) w x]
        _ = L2.add (L2.mul x (L2.add w L2.one)) (L2.add w L2.one) := by
              rw [← mul_add_one hBasic, ← add_add_one hBasic])
    y

/-- Commutativity of multiplication in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem mul_comm (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y : N) :
    L2.mul x y = L2.mul y x := by
  let x' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let y' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 := (x' * y') =' (y' * x')
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![x] Fin.elim0
    (P := fun w => L2.mul x w = L2.mul w x)
    (fun w => by simp [φ, x', y'])
    (by rw [mul_zero hBasic, zero_mul hBasic hInd])
    (fun w ih => by rw [mul_add_one hBasic, ih, add_one_mul hBasic hInd])
    y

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
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![x, y] Fin.elim0
    (P := fun w => L2.mul x (L2.add y w) = L2.add (L2.mul x y) (L2.mul x w))
    (fun w => by simp [φ, x', y', z'])
    (by rw [add_zero hBasic, mul_zero hBasic, add_zero hBasic])
    (fun w ih => by
      rw [add_add_one hBasic, mul_add_one hBasic, ih, mul_add_one hBasic, add_assoc hBasic hInd])
    z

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
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![x, y] Fin.elim0
    (P := fun w => L2.mul (L2.mul x y) w = L2.mul x (L2.mul y w))
    (fun w => by simp [φ, x', y', z'])
    (by simp [mul_zero hBasic])
    (fun w ih => by
      rw [mul_add_one hBasic, ih, mul_add_one hBasic, mul_add hBasic hInd])
    z

end Semiring

section Order

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- `m ≤ m + k` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem le_self_add (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (m k : N) :
    L2.le m (L2.add m k) := by
  let m' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let k' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 := L2.leFormula m' (m' + k')
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![m] Fin.elim0
    (P := fun w => L2.le m (L2.add m w))
    (fun w => by simp [φ, m', k'])
    (by rw [add_zero hBasic]; exact (L2.le_def _ _).mpr (Or.inr rfl))
    (fun w ih => by
      rw [add_add_one hBasic]
      exact (L2.le_def _ _).mpr (Or.inl
        ((lt_add_one_iff (models_basicAxioms_iff.mp hBasic .ltSucc) m _).mpr ih)))
    k

/-- `0 ≤ x` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem zero_le (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    L2.le L2.zero x :=
  zero_add hBasic hInd x ▸ le_self_add hBasic hInd L2.zero x

/-- Every nonzero element is strictly positive in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
theorem pos_of_ne_zero (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x : N}
    (hx : x ≠ L2.zero) : L2.lt L2.zero x :=
  ((L2.le_def _ _).mp (zero_le hBasic hInd x)).resolve_right hx.symm

/-- Transitivity of `<` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem lt_trans (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x y z : N}
    (hxy : L2.lt x y) (hyz : L2.lt y z) : L2.lt x z := by
  let φ : BareFormula L2 1 0 :=
    L2.allLtN (&(Fin.last 0))
      (L2.allLtN (&(Fin.last 1)) (L2.ltFormula (&(Fin.last 2)) (&((Fin.last 0).castSucc.castSucc))))
  have h := sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) Fin.elim0 Fin.elim0
    (P := fun w => ∀ a : N, L2.lt a w → ∀ b : N, L2.lt b a → L2.lt b w)
    (fun w => by simp only [φ, L2.realize_allLtN, L2.realize_ltFormula, Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last])
    (fun a ha => absurd ha (not_lt_zero hBasic a))
    (fun w ih a ha b hb => by
      rcases (lt_add_one_iff_lt_or_eq hBasic a w).mp ha with haw | rfl
      · exact (lt_add_one_iff_lt_or_eq hBasic b w).mpr (Or.inl (ih a haw b hb))
      · exact (lt_add_one_iff_lt_or_eq hBasic b a).mpr (Or.inl hb))
    z
  exact h y hyz x hxy

/-- Irreflexivity of `<` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem lt_irrefl (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x : N) :
    ¬ L2.lt x x := by
  let φ : BareFormula L2 1 0 := ∼(L2.ltFormula (&(Fin.last 0)) (&(Fin.last 0)))
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) Fin.elim0 Fin.elim0
    (P := fun w => ¬ L2.lt w w)
    (fun w => by simp [φ, Fin.snoc_zero])
    (not_lt_zero hBasic L2.zero)
    (fun w ih hww => by
      have hltSucc := models_basicAxioms_iff.mp hBasic .ltSucc
      rcases (lt_add_one_iff_lt_or_eq hBasic _ w).mp hww with hlt | heq
      · exact ih (lt_trans hBasic hInd (lt_add_one hltSucc w) hlt)
      · exact ih (heq ▸ hww))
    x

/-- Discreteness of `<`: `x < y` implies `x + 1 ≤ y`. -/
theorem add_one_le_of_lt (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x y : N}
    (h : L2.lt x y) : L2.le (L2.add x L2.one) y := by
  let φ : BareFormula L2 1 0 :=
    L2.allLtN (&(Fin.last 0)) (L2.leFormula (&(Fin.last 1) + 1) (&((Fin.last 0).castSucc)))
  have hres := sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) Fin.elim0 Fin.elim0
    (P := fun w => ∀ a : N, L2.lt a w → L2.le (L2.add a L2.one) w)
    (fun w => by simp only [φ, L2.realize_allLtN, L2.realize_leFormula, L2.realize_add,
      L2.realize_one, Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_castSucc,
      Fin.snoc_last])
    (fun a ha => absurd ha (not_lt_zero hBasic a))
    (fun w ih a ha => by
      rcases (lt_add_one_iff_lt_or_eq hBasic a w).mp ha with haw | rfl
      · exact (L2.le_def _ _).mpr
          (Or.inl ((lt_add_one_iff (models_basicAxioms_iff.mp hBasic .ltSucc) _ w).mpr (ih a haw)))
      · exact (L2.le_def _ _).mpr (Or.inr rfl))
    y
  exact hres x h

/-- Trichotomy of `<` in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem lt_trichotomy (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) (x y : N) :
    L2.lt x y ∨ x = y ∨ L2.lt y x := by
  let x' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let y' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 := L2.ltFormula x' y' ⊔ (x' =' y') ⊔ L2.ltFormula y' x'
  exact sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![x] Fin.elim0
    (P := fun w => L2.lt x w ∨ x = w ∨ L2.lt w x)
    (fun w => by simp [φ, x', y', or_assoc])
    (by
      rcases (L2.le_def _ _).mp (zero_le hBasic hInd x) with h0x | h0x
      · exact Or.inr (Or.inr h0x)
      · exact Or.inr (Or.inl h0x.symm))
    (fun w ih => by
      have hltSucc := models_basicAxioms_iff.mp hBasic .ltSucc
      rcases ih with hlt | heq | hgt
      · exact Or.inl ((lt_add_one_iff_lt_or_eq hBasic _ w).mpr (Or.inl hlt))
      · exact Or.inl (heq ▸ lt_add_one hltSucc w)
      · rcases (L2.le_def _ _).mp (add_one_le_of_lt hBasic hInd hgt) with hlt' | heq'
        · exact Or.inr (Or.inr hlt')
        · exact Or.inr (Or.inl heq'.symm))
    y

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
  have hres := sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![m] Fin.elim0
    (P := fun w => L2.lt m w → ∃ k : N, L2.lt k w ∧ L2.add (L2.add m k) L2.one = w)
    (fun w => by simp [φ, m', n'])
    (fun hm0 => absurd hm0 (not_lt_zero hBasic m))
    (fun w ih hw => by
      have hltSucc := models_basicAxioms_iff.mp hBasic .ltSucc
      rcases (lt_add_one_iff_lt_or_eq hBasic _ w).mp hw with hmw | heq
      · obtain ⟨k, hk, hmk⟩ := ih hmw
        refine ⟨L2.add k L2.one, ?_, by rw [add_add_one hBasic, hmk]⟩
        exact (lt_add_one_iff hltSucc _ w).mpr (add_one_le_of_lt hBasic hInd hk)
      · exact ⟨L2.zero,
          (lt_add_one_iff hltSucc L2.zero w).mpr (zero_le hBasic hInd w),
          by rw [add_zero hBasic, heq]⟩)
    n
  exact hres h

/-- Every nonzero element has a predecessor strictly below it. -/
theorem exists_pred (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {n : N}
    (hn : n ≠ L2.zero) : ∃ m : N, L2.lt m n ∧ L2.add m L2.one = n := by
  obtain ⟨m, hm, hsum⟩ := exists_add_add_one_eq_of_lt hBasic hInd
    (pos_of_ne_zero hBasic hInd hn)
  rw [zero_add hBasic hInd] at hsum
  exact ⟨m, hm, hsum⟩

/-- Left strict monotonicity of addition (`a < b → a + c < b + c`). -/
theorem add_lt_add_left (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b : N}
    (hab : L2.lt a b) (c : N) : L2.lt (L2.add a c) (L2.add b c) := by
  obtain ⟨k, _, rfl⟩ := exists_add_add_one_eq_of_lt hBasic hInd hab
  have heq : L2.add (L2.add (L2.add a k) L2.one) c = L2.add (L2.add (L2.add a c) k) L2.one := by
    rw [add_right_comm hBasic hInd (L2.add a k) L2.one c, add_right_comm hBasic hInd a k c]
  rw [heq]
  exact (lt_add_one_iff (models_basicAxioms_iff.mp hBasic .ltSucc) _ _).mpr
    (le_self_add hBasic hInd (L2.add a c) k)

/-- Right strict monotonicity of addition (`a < b → c + a < c + b`). -/
theorem add_lt_add_right (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b : N}
    (hab : L2.lt a b) (c : N) : L2.lt (L2.add c a) (L2.add c b) := by
  rw [add_comm hBasic hInd c a, add_comm hBasic hInd c b]
  exact add_lt_add_left hBasic hInd hab c

/-- Right strict monotonicity of multiplication by a positive element
(`a < b → 0 < c → a · c < b · c`). -/
theorem mul_lt_mul_of_pos_right (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b c : N}
    (hab : L2.lt a b) (hc : L2.lt L2.zero c) : L2.lt (L2.mul a c) (L2.mul b c) := by
  obtain ⟨k, _, rfl⟩ := exists_add_add_one_eq_of_lt hBasic hInd hab
  have hc0 : c ≠ L2.zero := fun h => lt_irrefl hBasic hInd L2.zero (by rwa [h] at hc)
  obtain ⟨d, _, rfl⟩ := exists_pred hBasic hInd hc0
  have heq : L2.mul (L2.add (L2.add a k) L2.one) (L2.add d L2.one) =
      L2.add (L2.add (L2.mul a (L2.add d L2.one))
        (L2.add (L2.mul k (L2.add d L2.one)) d)) L2.one :=
    calc L2.mul (L2.add (L2.add a k) L2.one) (L2.add d L2.one)
        = L2.add (L2.add (L2.mul a (L2.add d L2.one))
            (L2.mul k (L2.add d L2.one))) (L2.add d L2.one) := by
              rw [add_mul hBasic hInd, one_mul hBasic hInd, add_mul hBasic hInd]
      _ = L2.add (L2.mul a (L2.add d L2.one))
            (L2.add (L2.mul k (L2.add d L2.one)) (L2.add d L2.one)) :=
              add_assoc hBasic hInd _ _ _
      _ = L2.add (L2.mul a (L2.add d L2.one))
            (L2.add (L2.add (L2.mul k (L2.add d L2.one)) d) L2.one) := by
              rw [add_add_one hBasic]
      _ = L2.add (L2.add (L2.mul a (L2.add d L2.one))
            (L2.add (L2.mul k (L2.add d L2.one)) d)) L2.one :=
              add_add_one hBasic _ _
  rw [heq]
  exact (lt_add_one_iff (models_basicAxioms_iff.mp hBasic .ltSucc) _ _).mpr
    (le_self_add hBasic hInd _ _)

/-- Left strict monotonicity of multiplication by a positive element
(`b < c → 0 < a → a · b < a · c`). -/
theorem mul_lt_mul_of_pos_left (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b c : N}
    (hbc : L2.lt b c) (ha : L2.lt L2.zero a) : L2.lt (L2.mul a b) (L2.mul a c) := by
  rw [mul_comm hBasic hInd a b, mul_comm hBasic hInd a c]
  exact mul_lt_mul_of_pos_right hBasic hInd hbc ha

end Order

section Instances

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- The commutative semiring structure induced on the first-order part of a model of `basicAxioms`
and `Σ⁰₀` induction. Marked `@[expose, instance_reducible]` rather than `instance` so downstream
modules can unify it with the ambient `L2.Structure N` without creating diamonds on `ℕ`. -/
@[expose, instance_reducible]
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
  add_zero := M.satisfies_addZero.mp (models_basicAxioms_iff.mp hBasic .addZero)
  add_comm := add_comm hBasic hInd
  left_distrib := mul_add hBasic hInd
  right_distrib := add_mul hBasic hInd
  zero_mul := zero_mul hBasic hInd
  mul_zero := M.satisfies_mulZero.mp (models_basicAxioms_iff.mp hBasic .mulZero)
  mul_assoc := mul_assoc hBasic hInd
  one_mul := one_mul hBasic hInd
  mul_one := mul_one hBasic hInd
  mul_comm := mul_comm hBasic hInd

/-- The linear order induced on the first-order part of a model of `basicAxioms` and `Σ⁰₀`
induction. Marked `@[expose, instance_reducible]` rather than `instance` so downstream modules can
unify it with the ambient `L2.Structure N` without creating diamonds on `ℕ`. -/
@[expose, instance_reducible]
noncomputable def linearOrder (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) :
    LinearOrder N :=
  letI : IsStrictTotalOrder N L2.lt :=
    { irrefl := lt_irrefl hBasic hInd
      trans := fun _ _ _ => lt_trans hBasic hInd
      trichotomous := fun a b h1 h2 =>
        ((lt_trichotomy hBasic hInd a b).resolve_left h1).resolve_right h2 }
  letI : DecidableRel (L2.lt (N := N)) := Classical.decRel L2.lt
  linearOrderOfSTO L2.lt

/-- Compatibility between an `L2.Structure N` and its induced `Zero`, `One`, `Add`, `Mul`, and `LT`
operations (`L2.zero`, `L2.one`, `L2.add`, `L2.mul`, `L2.lt`). Marked
`@[expose, instance_reducible]` so downstream modules can unify it with `commSemiring`,
`linearOrder`, and the ambient `L2.Structure N`. -/
@[expose, instance_reducible]
def compatibleArith {N : Type w} [L2.Structure N] :
    letI : Zero N := ⟨L2.zero⟩
    letI : One N := ⟨L2.one⟩
    letI : Add N := ⟨L2.add⟩
    letI : Mul N := ⟨L2.mul⟩
    letI : LT N := ⟨L2.lt⟩
    CompatibleArith N :=
  letI : Zero N := ⟨L2.zero⟩
  letI : One N := ⟨L2.one⟩
  letI : Add N := ⟨L2.add⟩
  letI : Mul N := ⟨L2.mul⟩
  letI : LT N := ⟨L2.lt⟩
  -- The fields hold by definition of the five local `L2` operation instances above.
  { toStructure := inferInstance
    funMap_zero := fun x => by rw [Subsingleton.elim x Fin.elim0]; exact L2.zero_def.symm
    funMap_one := fun x => by rw [Subsingleton.elim x Fin.elim0]; exact L2.one_def.symm
    funMap_add := fun x => by
      rw [((finTwoArrowEquiv N).left_inv x).symm]
      exact (L2.add_def (x 0) (x 1)).symm
    funMap_mul := fun x => by
      rw [((finTwoArrowEquiv N).left_inv x).symm]
      exact (L2.mul_def (x 0) (x 1)).symm
    relMap_lt := fun x => by
      rw [((finTwoArrowEquiv N).left_inv x).symm]
      exact (L2.lt_def (x 0) (x 1)).symm }

/-- The underlying `L2.Structure` of `compatibleArith` is the ambient `L2.Structure N`. -/
@[simp] theorem compatibleArith_toStructure {N : Type w} [inst : L2.Structure N] :
    (compatibleArith (N := N)).toStructure = inst :=
  rfl

/-- The strict ordered semiring structure induced on the first-order part of a model of
`basicAxioms` and `Σ⁰₀` induction. -/
theorem isStrictOrderedRing (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) :
    letI := commSemiring hBasic hInd
    letI := linearOrder hBasic hInd
    IsStrictOrderedRing N := by
  let := commSemiring hBasic hInd
  let := linearOrder hBasic hInd
  let : CompatibleArith N := compatibleArith (N := N)
  have hOneNeZero : (L2.one : N) ≠ L2.zero :=
    one_ne_zero (models_basicAxioms_iff.mp hBasic .succNeZero)
      (models_basicAxioms_iff.mp hBasic .addZero)
  exact
    { IsOrderedCancelAddMonoid.of_add_lt_add_left (fun a _ _ h => by
        rw [← L2.lt_iff, ← L2.add_eq, ← L2.add_eq]
        exact add_lt_add_right hBasic hInd ((L2.lt_iff _ _).mpr h) a) with
      zero_le_one := by
        rw [← L2.zero_eq, ← L2.one_eq, ← L2.le_iff]
        exact (L2.le_def _ _).mpr (Or.inl (pos_of_ne_zero hBasic hInd hOneNeZero))
      exists_pair_ne := ⟨L2.one, L2.zero, hOneNeZero⟩
      mul_lt_mul_of_pos_left := fun _ ha _ _ hbc => by
        rw [← L2.lt_iff, ← L2.mul_eq, ← L2.mul_eq]
        rw [← L2.zero_eq, ← L2.lt_iff] at ha
        exact mul_lt_mul_of_pos_left hBasic hInd ((L2.lt_iff _ _).mpr hbc) ha
      mul_lt_mul_of_pos_right := fun _ ha _ _ hbc => by
        rw [← L2.lt_iff, ← L2.mul_eq, ← L2.mul_eq]
        rw [← L2.zero_eq, ← L2.lt_iff] at ha
        exact mul_lt_mul_of_pos_right hBasic hInd ((L2.lt_iff _ _).mpr hbc) ha }

/-- The canonically ordered addition structure induced on the first-order part of a model of
`basicAxioms` and `Σ⁰₀` induction. -/
theorem canonicallyOrderedAdd (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) :
    letI := commSemiring hBasic hInd
    letI := linearOrder hBasic hInd
    CanonicallyOrderedAdd N := by
  let := commSemiring hBasic hInd
  let := linearOrder hBasic hInd
  let : CompatibleArith N := compatibleArith (N := N)
  let := isStrictOrderedRing hBasic hInd
  have hnonneg : ∀ b : N, (0 : N) ≤ b := fun b => by
    rw [← L2.zero_eq, ← L2.le_iff]
    exact zero_le hBasic hInd b
  exact
    { exists_add_of_le := fun {a b} hab => by
        rw [← L2.le_iff] at hab
        rcases (L2.le_def _ _).mp hab with hlt | rfl
        · obtain ⟨k, _, rfl⟩ := exists_add_add_one_eq_of_lt hBasic hInd hlt
          exact ⟨L2.add k L2.one, by
            rw [← L2.add_eq]
            exact add_assoc hBasic hInd a k L2.one⟩
        · exact ⟨L2.zero, by
            rw [← L2.add_eq]
            exact (add_zero hBasic a).symm⟩
      le_add_self := fun _ b => le_add_of_nonneg_left (hnonneg b)
      le_self_add := fun _ b => le_add_of_nonneg_right (hnonneg b) }

/-- Left additive cancellation in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem add_left_cancel (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x y z : N}
    (h : L2.add x y = L2.add x z) : y = z := by
  let := commSemiring hBasic hInd
  let := linearOrder hBasic hInd
  let : CompatibleArith N := compatibleArith (N := N)
  let := isStrictOrderedRing hBasic hInd
  rw [L2.add_eq, L2.add_eq] at h
  exact _root_.add_left_cancel h

/-- Right additive cancellation in any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem add_right_cancel (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {x y z : N}
    (h : L2.add x z = L2.add y z) : x = y := by
  let := commSemiring hBasic hInd
  let := linearOrder hBasic hInd
  let : CompatibleArith N := compatibleArith (N := N)
  let := isStrictOrderedRing hBasic hInd
  rw [L2.add_eq, L2.add_eq] at h
  exact _root_.add_right_cancel h

/-- Left cancellation for multiplication by a nonzero element in any model of `basicAxioms` and
`Σ⁰₀` induction. -/
theorem mul_left_cancel₀ (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b c : N}
    (ha : a ≠ L2.zero) (h : L2.mul a b = L2.mul a c) : b = c := by
  let := commSemiring hBasic hInd
  let := linearOrder hBasic hInd
  let : CompatibleArith N := compatibleArith (N := N)
  let := isStrictOrderedRing hBasic hInd
  let := canonicallyOrderedAdd hBasic hInd
  rw [L2.zero_eq] at ha
  rw [L2.mul_eq, L2.mul_eq] at h
  exact _root_.mul_left_cancel₀ ha h

/-- Right cancellation for multiplication by a nonzero element in any model of `basicAxioms` and
`Σ⁰₀` induction. -/
theorem mul_right_cancel₀ (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0) {a b c : N}
    (hc : c ≠ L2.zero) (h : L2.mul a c = L2.mul b c) : a = b := by
  let := commSemiring hBasic hInd
  let := linearOrder hBasic hInd
  let : CompatibleArith N := compatibleArith (N := N)
  let := isStrictOrderedRing hBasic hInd
  let := canonicallyOrderedAdd hBasic hInd
  rw [L2.zero_eq] at hc
  rw [L2.mul_eq, L2.mul_eq] at h
  exact _root_.mul_right_cancel₀ hc h

end Instances

end TauCeti.SecondOrderArithmetic.L2

namespace TauCeti

/-- Uniqueness of Euclidean quotient and remainder in any linearly ordered cancellative semiring
with canonically ordered addition where `x < y` implies `x + 1 ≤ y`. -/
theorem div_mod_unique_of_add_one_le {R : Type*} [Semiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] [PosMulMono R] [CanonicallyOrderedAdd R]
    (hstep : ∀ {x y : R}, x < y → x + 1 ≤ y) {b q₁ r₁ q₂ r₂ : R}
    (h : b * q₁ + r₁ = b * q₂ + r₂) (hr₁ : r₁ < b) (hr₂ : r₂ < b) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hq_not_lt : ∀ {q q' r r' : R}, b * q + r = b * q' + r' → r < b → ¬ q < q' := by
    intro q q' r r' heq hr hlt
    have hstep' : b * q + r < b * q' + r' := by
      calc b * q + r < b * q + b := add_lt_add_right hr (b * q)
        _ = b * (q + 1) := by rw [mul_add, mul_one]
        _ ≤ b * q' := mul_le_mul_of_nonneg_left (hstep hlt) zero_le
        _ ≤ b * q' + r' := le_self_add
    exact lt_irrefl _ (heq ▸ hstep')
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
    · exact absurd hlt (hq_not_lt h hr₁)
    · exact heq
    · exact absurd hgt (hq_not_lt h.symm hr₂)
  subst hq
  exact ⟨rfl, add_left_cancel h⟩

end TauCeti

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder
open FirstOrder.Language (Term)
open scoped FirstOrder TauCeti.SecondOrder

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
  let : CompatibleArith N := compatibleArith (N := N)
  let := isStrictOrderedRing hBasic hInd
  let := canonicallyOrderedAdd hBasic hInd
  simp only [L2.add_eq, L2.mul_eq, L2.lt_iff] at h hr₁ hr₂
  refine TauCeti.div_mod_unique_of_add_one_le (fun {x y} hxy => ?_) h hr₁ hr₂
  rw [← L2.one_eq, ← L2.add_eq, ← L2.le_iff]
  exact add_one_le_of_lt hBasic hInd ((L2.lt_iff x y).mpr hxy)

/-- Bounded Euclidean division: for any `a` and `b ≠ 0` in a model of `basicAxioms` and `Σ⁰₀`
induction, there exist `q ≤ a` and `r < b` with `a = b · q + r`. -/
theorem exists_div_mod (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0)
    (a b : N) (hb : b ≠ L2.zero) :
    ∃ q r : N, L2.le q a ∧ L2.lt r b ∧ a = L2.add (L2.mul b q) r := by
  let b' : L2.Term (Empty ⊕ Fin 2) := &((Fin.last 0).castSucc)
  let a' : L2.Term (Empty ⊕ Fin 2) := &(Fin.last 1)
  let φ : BareFormula L2 2 0 :=
    ∼(b' =' 0) ⟹
      L2.exLtN (a' + 1)
        (L2.exLtN (&((Fin.last 0).castSucc.castSucc))
          (&((Fin.last 1).castSucc.castSucc) ='
            ((&((Fin.last 0).castSucc.castSucc.castSucc) * &((Fin.last 2).castSucc)) +
              &(Fin.last 3))))
  have hltSucc := models_basicAxioms_iff.mp hBasic .ltSucc
  have hres := sigma0kInd_induction hInd φ (.sigma00 (by simp [φ])) ![b] Fin.elim0
    (P := fun w => b ≠ L2.zero → ∃ q r : N, L2.le q w ∧ L2.lt r b ∧ w = L2.add (L2.mul b q) r)
    (fun w => by simp [φ, b', a', lt_add_one_iff hltSucc])
    (fun hb0 => ⟨L2.zero, L2.zero, (L2.le_def _ _).mpr (Or.inr rfl),
      pos_of_ne_zero hBasic hInd hb0, by rw [mul_zero hBasic, add_zero hBasic]⟩)
    (fun w ih hb0 => by
      obtain ⟨q, r, hq, hr, hw⟩ := ih hb0
      rcases (L2.le_def _ _).mp (add_one_le_of_lt hBasic hInd hr) with hr' | hr'
      · refine ⟨q, L2.add r L2.one,
          (L2.le_def _ _).mpr (Or.inl ((lt_add_one_iff hltSucc q w).mpr hq)), hr', ?_⟩
        rw [hw, add_assoc hBasic hInd]
      · refine ⟨L2.add q L2.one, L2.zero,
          add_one_le_of_lt hBasic hInd ((lt_add_one_iff hltSucc q w).mpr hq),
          pos_of_ne_zero hBasic hInd hb0, ?_⟩
        rw [hw, add_assoc hBasic hInd, hr', ← mul_add_one hBasic, add_zero hBasic])
    a
  exact hres hb

/-- Euclidean division with unique quotient and remainder in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
theorem existsUnique_div_mod (hBasic : M ⊨ basicAxioms) (hInd : M ⊨ sigma0kInd 0)
    (a b : N) (hb : b ≠ L2.zero) :
    ∃! p : N × N, a = L2.add (L2.mul b p.1) p.2 ∧ L2.lt p.2 b := by
  obtain ⟨q, r, _, hr, heq⟩ := exists_div_mod hBasic hInd a b hb
  refine ⟨(q, r), ⟨heq, hr⟩, fun ⟨q', r'⟩ ⟨heq', hr'⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := div_mod_unique hBasic hInd (heq'.symm.trans heq) hr' hr
  rfl

end EuclideanDivision

end TauCeti.SecondOrderArithmetic.L2
