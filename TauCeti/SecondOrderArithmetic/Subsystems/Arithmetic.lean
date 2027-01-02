/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Ring.Canonical
import TauCeti.ModelTheory.Semantics

/-!
# Elementary arithmetic in models of `RCA₀`

Let `M` be a second-order model over an `L₂`-structure `N`. This file shows that if `M`
satisfies the eight basic axioms and `Σ⁰₀` induction (as every model of `RCA₀` does, by
`TauCeti.SecondOrderArithmetic.models_RCA0_iff` and
`TauCeti.SecondOrderArithmetic.models_sigma0kInd_zero_of_models_RCA0`), then
`(N, +, ·, 0, 1, <)` is a commutative ordered semiring with cancellation, discretely ordered,
with bounded subtraction and Euclidean division [S, II.2.1]. These are the arithmetic facts used
by every internal construction in models of `RCA₀`: pairing, finite-set and sequence coding,
primitive recursion, and the coded number systems.

Each lemma takes the hypotheses `hB : M ⊨ basicAxioms` and `hI : M ⊨ sigma0kInd 0` that it
uses; the operations are `L2.add`, `L2.mul`, `L2.lt` and `L2.le` interpreted in `N`. In the
elementary arithmetic lemmas, every induction is an instance of the `Σ⁰₀` induction scheme for an
explicit bounded formula, applied through
`TauCeti.SecondOrderArithmetic.induction_of_models_sigma0kInd`; no induction over arbitrary
predicates on `N` is used. The predicate-level minimization theorem
`TauCeti.SecondOrderArithmetic.exists_least_of_induction` instead takes induction for the
initial-segment property `fun b => ∀ y, L2.lt y b → ¬ P y` as a hypothesis.

The Mathlib structures `L2.commSemiring` and `L2.linearOrder` (which depend on `hB` and `hI` and
are installed locally via `letI := commSemiring hB hI` and `letI := linearOrder hB hI`) are
exposed (`@[expose, instance_reducible]`) so downstream modules can use Mathlib's
ordered-semiring and canonical-addition API (`L2.isStrictOrderedRing`,
`L2.canonicallyOrderedAdd`) on `N` together with `L2.compatibleArithOfStructure` and the ambient
`L2.Structure N`.

## Main results

* `L2.add_comm`, `L2.add_assoc`, `L2.mul_comm`, `L2.mul_assoc`, `L2.mul_add`, `L2.zero_add`,
  `L2.mul_one`: the commutative semiring laws.
* `L2.lt_irrefl`, `L2.lt_trans`, `L2.lt_trichotomy`: `<` is a strict total order, with least
  element `0` (`L2.zero_le`) and discrete (`L2.add_one_le_iff`).
* `L2.add_lt_add_iff_right`, `L2.mul_lt_mul_iff_right`, `L2.add_right_cancel`,
  `L2.mul_right_cancel₀`: compatibility of `+` and `·` with `<`, and cancellation.
* `L2.exists_eq_add_of_lt` and `L2.exists_eq_add_one_of_ne_zero`: bounded subtraction and
  predecessors.
* `L2.exists_eq_mul_add`, `L2.eq_and_eq_of_mul_add_eq_mul_add`, and
  `L2.existsUnique_eq_mul_add`: existence (with quotient bound `q ≤ a`) and uniqueness of
  quotient and remainder.
* `L2.add_self_eq_two_mul`, `L2.add_self_inj`, `L2.add_self_ne_add_self_add_one`, and
  `L2.add_self_add_one_inj`: doubling and parity injectivity/disjointness.
* `L2.commSemiring`, `L2.linearOrder`, `L2.isStrictOrderedRing`, and `L2.canonicallyOrderedAdd`:
  local Mathlib ordered-semiring and canonical-addition structures on `N`.
* `TauCeti.SecondOrderArithmetic.exists_least_of_induction`: predicate-level minimization
  (least-number principle) in any model of `basicAxioms`, given induction for the
  initial-segment property `fun b => ∀ y, L2.lt y b → ¬ P y`.
* `TauCeti.SecondOrder.BoundedFormula.realize_boundExN_mono` and `realize_iff_exists_boundExN`:
  monotonicity and semantic equivalence of single-witness bounded truncation (`boundExN`) for
  arbitrary formulas in models of `basicAxioms` and `Σ⁰₀` induction.
* `TauCeti.SecondOrderArithmetic.exists_antitone_isSigma00_of_isPi0_one`: in models of
  `basicAxioms` and `Σ⁰₀` induction, every `Π⁰₁` formula is equivalent to a universal
  quantification over an antitone `Σ⁰₀` matrix.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Lemma II.2.1 and §II.2.
-/

public section

universe u' v' w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

section BasicAxioms

variable (hB : M ⊨ basicAxioms)
include hB

/-- The basic axiom `x + 1 ≠ 0`. -/
theorem add_one_ne_zero (x : N) : add x one ≠ zero :=
  (M.satisfies_succNeZero).mp (models_basicAxioms_iff.mp hB .succNeZero) x

/-- The basic axiom `x + 1 = y + 1 → x = y`. -/
theorem add_one_injective : Function.Injective fun x : N => add x one :=
  fun x y => (M.satisfies_succInj).mp (models_basicAxioms_iff.mp hB .succInj) x y

/-- The basic axiom `x + 0 = x`. -/
theorem add_zero (x : N) : add x zero = x :=
  (M.satisfies_addZero).mp (models_basicAxioms_iff.mp hB .addZero) x

/-- The basic axiom `x + (y + 1) = (x + y) + 1`. -/
theorem add_add_one (x y : N) : add x (add y one) = add (add x y) one :=
  (M.satisfies_addSucc).mp (models_basicAxioms_iff.mp hB .addSucc) x y

/-- The basic axiom `x · 0 = 0`. -/
theorem mul_zero (x : N) : mul x zero = zero :=
  (M.satisfies_mulZero).mp (models_basicAxioms_iff.mp hB .mulZero) x

/-- The basic axiom `x · (y + 1) = x · y + x`. -/
theorem mul_add_one (x y : N) : mul x (add y one) = add (mul x y) x :=
  (M.satisfies_mulSucc).mp (models_basicAxioms_iff.mp hB .mulSucc) x y

/-- The basic axiom `¬ x < 0`. -/
theorem not_lt_zero (x : N) : ¬ lt x zero :=
  (M.satisfies_notLtZero).mp (models_basicAxioms_iff.mp hB .notLtZero) x

/-- The basic axiom `x < y + 1 ↔ x < y ∨ x = y`, that is, `x < y + 1 ↔ x ≤ y`. -/
theorem lt_add_one_iff {x y : N} : lt x (add y one) ↔ le x y :=
  ((M.satisfies_ltSucc).mp (models_basicAxioms_iff.mp hB .ltSucc) x y).trans (le_def x y).symm

/-- `x < x + 1`. -/
theorem lt_add_one (x : N) : lt x (add x one) :=
  (lt_add_one_iff hB).mpr (le_refl x)

/-- In a model of the basic axioms, `1 ≠ 0`. -/
theorem one_ne_zero : (one : N) ≠ zero := by
  intro h
  have h0 := add_one_ne_zero hB zero
  rw [h, add_zero hB] at h0
  exact h0 rfl

end BasicAxioms

section Semiring

variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- `0 + x = x`. -/
theorem zero_add (x : N) : add zero x = x := by
  revert x
  refine induction_of_models_sigma0kInd hI (n := 0) (s := 0)
    ((0 + &0 : L2.Term (Empty ⊕ Fin 1)) =' &0) (.of_isSigma00 (by simp)) ![] Fin.elim0
    (fun _ => by simp) (add_zero hB _) (fun x hx => ?_)
  rw [add_add_one hB, hx]

/-- `(x + 1) + y = (x + y) + 1`. -/
theorem add_one_add (x y : N) : add (add x one) y = add (add x y) one := by
  revert y
  refine induction_of_models_sigma0kInd hI (n := 1) (s := 0)
    (((&0 + 1) + &1 : L2.Term (Empty ⊕ Fin 2)) =' ((&0 + &1) + 1)) (.of_isSigma00 (by simp))
    ![x] Fin.elim0 (fun _ => by simp) ?_ (fun y hy => ?_)
  · rw [add_zero hB, add_zero hB]
  · rw [add_add_one hB, hy, add_add_one hB]

/-- Addition is commutative. -/
theorem add_comm (x y : N) : add x y = add y x := by
  revert y
  refine induction_of_models_sigma0kInd hI (n := 1) (s := 0)
    ((&0 + &1 : L2.Term (Empty ⊕ Fin 2)) =' (&1 + &0)) (.of_isSigma00 (by simp))
    ![x] Fin.elim0 (fun _ => by simp) ?_ (fun y hy => ?_)
  · rw [add_zero hB, zero_add hB hI]
  · rw [add_add_one hB, hy, add_one_add hB hI]

/-- Addition is associative. -/
theorem add_assoc (x y z : N) : add (add x y) z = add x (add y z) := by
  revert z
  refine induction_of_models_sigma0kInd hI (n := 2) (s := 0)
    (((&0 + &1) + &2 : L2.Term (Empty ⊕ Fin 3)) =' (&0 + (&1 + &2))) (.of_isSigma00 (by simp))
    ![x, y] Fin.elim0 (fun _ => by simp) ?_ (fun z hz => ?_)
  · rw [add_zero hB, add_zero hB]
  · rw [add_add_one hB, hz, add_add_one hB, add_add_one hB]

/-- `0 · x = 0`. -/
theorem zero_mul (x : N) : mul zero x = zero := by
  revert x
  refine induction_of_models_sigma0kInd hI (n := 0) (s := 0)
    ((0 * &0 : L2.Term (Empty ⊕ Fin 1)) =' 0) (.of_isSigma00 (by simp)) ![] Fin.elim0
    (fun _ => by simp) (mul_zero hB _) (fun x hx => ?_)
  rw [mul_add_one hB, hx, add_zero hB]

/-- `(x + 1) · y = x · y + y`. -/
theorem add_one_mul (x y : N) : mul (add x one) y = add (mul x y) y := by
  revert y
  refine induction_of_models_sigma0kInd hI (n := 1) (s := 0)
    (((&0 + 1) * &1 : L2.Term (Empty ⊕ Fin 2)) =' ((&0 * &1) + &1)) (.of_isSigma00 (by simp))
    ![x] Fin.elim0 (fun _ => by simp) ?_ (fun y hy => ?_)
  · rw [mul_zero hB, mul_zero hB, add_zero hB]
  · rw [mul_add_one hB, hy, mul_add_one hB, add_assoc hB hI, add_assoc hB hI, add_add_one hB y x,
      add_add_one hB x y, add_comm hB hI y x]

/-- Multiplication is commutative. -/
theorem mul_comm (x y : N) : mul x y = mul y x := by
  revert y
  refine induction_of_models_sigma0kInd hI (n := 1) (s := 0)
    ((&0 * &1 : L2.Term (Empty ⊕ Fin 2)) =' (&1 * &0)) (.of_isSigma00 (by simp))
    ![x] Fin.elim0 (fun _ => by simp) ?_ (fun y hy => ?_)
  · rw [mul_zero hB, zero_mul hB hI]
  · rw [mul_add_one hB, hy, add_one_mul hB hI]

/-- Multiplication distributes over addition: `x · (y + z) = x · y + x · z`. -/
theorem mul_add (x y z : N) : mul x (add y z) = add (mul x y) (mul x z) := by
  revert z
  refine induction_of_models_sigma0kInd hI (n := 2) (s := 0)
    ((&0 * (&1 + &2) : L2.Term (Empty ⊕ Fin 3)) =' ((&0 * &1) + (&0 * &2)))
    (.of_isSigma00 (by simp)) ![x, y] Fin.elim0 (fun _ => by simp) ?_ (fun z hz => ?_)
  · rw [add_zero hB, mul_zero hB, add_zero hB]
  · rw [add_add_one hB, mul_add_one hB, hz, mul_add_one hB, add_assoc hB hI]

/-- Multiplication distributes over addition: `(x + y) · z = x · z + y · z`. -/
theorem add_mul (x y z : N) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm hB hI, mul_add hB hI, mul_comm hB hI z, mul_comm hB hI z]

/-- Multiplication is associative. -/
theorem mul_assoc (x y z : N) : mul (mul x y) z = mul x (mul y z) := by
  revert z
  refine induction_of_models_sigma0kInd hI (n := 2) (s := 0)
    (((&0 * &1) * &2 : L2.Term (Empty ⊕ Fin 3)) =' (&0 * (&1 * &2)))
    (.of_isSigma00 (by simp)) ![x, y] Fin.elim0 (fun _ => by simp) ?_ (fun z hz => ?_)
  · rw [mul_zero hB, mul_zero hB, mul_zero hB]
  · rw [mul_add_one hB, hz, mul_add_one hB, mul_add hB hI]

/-- `x · 1 = x`. -/
theorem mul_one (x : N) : mul x one = x := by
  rw [← zero_add hB hI one, mul_add_one hB, mul_zero hB, zero_add hB hI]

/-- `1 · x = x`. -/
theorem one_mul (x : N) : mul one x = x := by
  rw [mul_comm hB hI, mul_one hB hI]

end Semiring

section Order

variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- `<` is transitive. -/
theorem lt_trans {x y z : N} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  suffices ∀ z, lt y z → lt x z from this z hyz
  refine induction_of_models_sigma0kInd hI (n := 2) (s := 0)
    (ltFormula (&1 : L2.Term (Empty ⊕ Fin 3)) (&2) ⟹ ltFormula (&0) (&2))
    (.of_isSigma00 (by simp)) ![x, y] Fin.elim0 (fun _ => by simp)
    (fun h => absurd h (not_lt_zero hB y)) (fun z hz hyz => ?_)
  rcases (le_def y z).mp ((lt_add_one_iff hB).mp hyz) with h | rfl
  · exact (lt_add_one_iff hB).mpr (le_of_lt (hz h))
  · exact (lt_add_one_iff hB).mpr (le_of_lt hxy)

/-- `0` is the least element: `0 ≤ x`. -/
theorem zero_le (x : N) : le zero x := by
  revert x
  refine induction_of_models_sigma0kInd hI (n := 0) (s := 0)
    (leFormula (0 : L2.Term (Empty ⊕ Fin 1)) (&0)) (.of_isSigma00 (by simp)) ![] Fin.elim0
    (fun _ => by simp) (le_refl zero) (fun x hx => le_of_lt ((lt_add_one_iff hB).mpr hx))

/-- `<` is irreflexive. -/
theorem lt_irrefl (x : N) : ¬ lt x x := by
  revert x
  refine induction_of_models_sigma0kInd hI (n := 0) (s := 0)
    (∼(ltFormula (&0 : L2.Term (Empty ⊕ Fin 1)) (&0))) (.of_isSigma00 (by simp)) ![] Fin.elim0
    (fun _ => by simp) (not_lt_zero hB zero) (fun x hx h => ?_)
  rcases (le_def _ _).mp ((lt_add_one_iff hB).mp h) with h | h
  · exact hx (lt_trans hB hI (lt_add_one hB x) h)
  · have hlt := lt_add_one hB x
    rw [h] at hlt
    exact hx hlt

/-- `<` is asymmetric. -/
theorem lt_asymm {x y : N} (h : lt x y) : ¬ lt y x :=
  fun h' => lt_irrefl hB hI x (lt_trans hB hI h h')

/-- A strict inequality is an inequation. -/
theorem ne_of_lt {x y : N} (h : lt x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl hB hI x h

/-- `x < y → y ≤ z → x < z`. -/
theorem lt_of_lt_of_le {x y z : N} (hxy : lt x y) (hyz : le y z) : lt x z := by
  rcases (le_def y z).mp hyz with h | rfl
  · exact lt_trans hB hI hxy h
  · exact hxy

/-- `x ≤ y → y < z → x < z`. -/
theorem lt_of_le_of_lt {x y z : N} (hxy : le x y) (hyz : lt y z) : lt x z := by
  rcases (le_def x y).mp hxy with h | rfl
  · exact lt_trans hB hI h hyz
  · exact hyz

/-- `≤` is transitive. -/
theorem le_trans {x y z : N} (hxy : le x y) (hyz : le y z) : le x z := by
  rcases (le_def x y).mp hxy with h | rfl
  · exact le_of_lt (lt_of_lt_of_le hB hI h hyz)
  · exact hyz

/-- `≤` is antisymmetric. -/
theorem le_antisymm {x y : N} (hxy : le x y) (hyx : le y x) : x = y := by
  rcases (le_def x y).mp hxy with h | h
  · exact absurd (lt_of_lt_of_le hB hI h hyx) (lt_irrefl hB hI x)
  · exact h

/-- Discreteness of the order: `x + 1 ≤ y ↔ x < y`. -/
theorem add_one_le_iff {x y : N} : le (add x one) y ↔ lt x y := by
  refine ⟨lt_of_lt_of_le hB hI (lt_add_one hB x), ?_⟩
  suffices ∀ y, lt x y → le (add x one) y from this y
  refine induction_of_models_sigma0kInd hI (n := 1) (s := 0)
    (ltFormula (&0 : L2.Term (Empty ⊕ Fin 2)) (&1) ⟹ leFormula (&0 + 1) (&1))
    (.of_isSigma00 (by simp)) ![x] Fin.elim0 (fun _ => by simp)
    (fun h => absurd h (not_lt_zero hB x)) (fun y hy hxy => ?_)
  rcases (le_def x y).mp ((lt_add_one_iff hB).mp hxy) with h | rfl
  · exact le_of_lt ((lt_add_one_iff hB).mpr (hy h))
  · exact le_refl _

/-- `<` is a total order: trichotomy. -/
theorem lt_trichotomy (x y : N) : lt x y ∨ x = y ∨ lt y x := by
  revert y
  refine induction_of_models_sigma0kInd hI (n := 1) (s := 0)
    (ltFormula (&0 : L2.Term (Empty ⊕ Fin 2)) (&1) ⊔ ((&0 =' &1) ⊔ ltFormula (&1) (&0)))
    (.of_isSigma00 (by simp)) ![x] Fin.elim0 (fun _ => by simp) ?_ (fun y hy => ?_)
  · rcases (le_def zero x).mp (zero_le hB hI x) with h | h
    · exact .inr (.inr h)
    · exact .inr (.inl h.symm)
  · rcases hy with h | rfl | h
    · exact .inl (lt_trans hB hI h (lt_add_one hB y))
    · exact .inl (lt_add_one hB x)
    · rcases (le_def _ _).mp ((add_one_le_iff hB hI).mpr h) with h' | h'
      · exact .inr (.inr h')
      · exact .inr (.inl h'.symm)

/-- `¬ x < y ↔ y ≤ x`. -/
theorem not_lt {x y : N} : ¬ lt x y ↔ le y x := by
  refine ⟨fun h => ?_, fun h h' => lt_irrefl hB hI y (lt_of_le_of_lt hB hI h h')⟩
  rcases lt_trichotomy hB hI x y with h' | rfl | h'
  · exact absurd h' h
  · exact le_refl x
  · exact le_of_lt h'

/-- `≤` is total. -/
theorem le_total (x y : N) : le x y ∨ le y x := by
  by_cases h : lt x y
  · exact .inl (le_of_lt h)
  · exact .inr ((not_lt hB hI).mp h)

/-- A nonzero element is positive. -/
theorem zero_lt_of_ne_zero {x : N} (h : x ≠ zero) : lt zero x := by
  rcases (le_def zero x).mp (zero_le hB hI x) with h' | h'
  · exact h'
  · exact absurd h'.symm h

/-- `0 < 1`. -/
theorem zero_lt_one : lt zero (one : N) := by
  have h := lt_add_one hB (zero : N)
  rwa [zero_add hB hI] at h

/-- `x < 1 ↔ x = 0`. -/
theorem lt_one_iff_eq_zero {x : N} : lt x one ↔ x = zero := by
  have h1 : lt x (add zero one) ↔ le x zero := lt_add_one_iff hB
  rw [zero_add hB hI] at h1
  rw [h1]
  exact ⟨fun h => le_antisymm hB hI h (zero_le hB hI x), fun h => h ▸ le_refl zero⟩

/-- The initial segment `{i | i < m}` below any standard numeral `numOfNat m` is finite. -/
theorem finite_setOf_lt_numOfNat (m : ℕ) : {i : N | lt i (numOfNat m)}.Finite := by
  induction m with
  | zero =>
    have : {i : N | lt i (numOfNat 0)} = ∅ := by
      ext i; simp [numOfNat_zero, not_lt_zero hB]
    rw [this]; exact Set.finite_empty
  | succ m ih =>
    cases m with
    | zero =>
      have : {i : N | lt i (numOfNat 1)} = {zero} := by
        ext i; simp [numOfNat_one, lt_one_iff_eq_zero hB hI]
      rw [this]; exact Set.finite_singleton _
    | succ m =>
      have hset : {i : N | lt i (numOfNat (m + 2))} =
          insert (numOfNat (m + 1)) {i : N | lt i (numOfNat (m + 1))} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, numOfNat_add_two,
          lt_add_one_iff hB, le_def]
        exact or_comm
      rw [hset]
      exact ih.insert _

/-- `1 ≤ x ↔ x ≠ 0`. -/
theorem one_le_iff_ne_zero {x : N} : le one x ↔ x ≠ zero :=
  ⟨fun h hx => not_lt_zero hB zero (lt_of_lt_of_le hB hI (zero_lt_one hB hI) (hx ▸ h)),
    fun h => by
      have := (add_one_le_iff hB hI).mpr (zero_lt_of_ne_zero hB hI h)
      rwa [zero_add hB hI] at this⟩

/-- The successor is strictly monotone and reflects `<`: `x + 1 < y + 1 ↔ x < y`. -/
theorem add_one_lt_add_one_iff {x y : N} : lt (add x one) (add y one) ↔ lt x y := by
  rw [lt_add_one_iff hB, add_one_le_iff hB hI]

/-- A function on `N` that preserves `<` also reflects it. -/
private theorem lt_iff_of_lt_imp_lt {f : N → N} (hf : ∀ {x y : N}, lt x y → lt (f x) (f y))
    {x y : N} : lt (f x) (f y) ↔ lt x y := by
  refine ⟨fun h => ?_, hf⟩
  rcases lt_trichotomy hB hI x y with h' | rfl | h'
  · exact h'
  · exact absurd h (lt_irrefl hB hI _)
  · exact absurd h (lt_asymm hB hI (hf h'))

/-- A function on `N` that preserves `<` is injective. -/
private theorem injective_of_lt_imp_lt {f : N → N} (hf : ∀ {x y : N}, lt x y → lt (f x) (f y)) :
    Function.Injective f := by
  intro x y h
  rcases lt_trichotomy hB hI x y with h' | h' | h'
  · exact absurd h (ne_of_lt hB hI (hf h'))
  · exact h'
  · exact absurd h.symm (ne_of_lt hB hI (hf h'))

/-- Addition on the right preserves `<`. -/
theorem add_lt_add_left {x y : N} (h : lt x y) (z : N) : lt (add x z) (add y z) := by
  revert z
  refine induction_of_models_sigma0kInd hI (n := 2) (s := 0)
    (ltFormula (&0 + &2 : L2.Term (Empty ⊕ Fin 3)) (&1 + &2)) (.of_isSigma00 (by simp))
    ![x, y] Fin.elim0 (fun _ => by simp) ?_ (fun z hz => ?_)
  · rwa [add_zero hB, add_zero hB]
  · rw [add_add_one hB, add_add_one hB]
    exact (add_one_lt_add_one_iff hB hI).mpr hz

/-- Addition on the left preserves `<`. -/
theorem add_lt_add_right {x y : N} (h : lt x y) (z : N) : lt (add z x) (add z y) := by
  rw [add_comm hB hI z x, add_comm hB hI z y]
  exact add_lt_add_left hB hI h z

/-- `x + z < y + z ↔ x < y`. -/
theorem add_lt_add_iff_right {x y z : N} : lt (add x z) (add y z) ↔ lt x y :=
  lt_iff_of_lt_imp_lt hB hI (fun h => add_lt_add_left hB hI h z)

/-- `z + x < z + y ↔ x < y`. -/
theorem add_lt_add_iff_left {x y z : N} : lt (add z x) (add z y) ↔ lt x y :=
  lt_iff_of_lt_imp_lt hB hI (fun h => add_lt_add_right hB hI h z)

/-- Addition is cancellative on the right. -/
theorem add_right_cancel {x y z : N} (h : add x z = add y z) : x = y :=
  injective_of_lt_imp_lt hB hI (fun h => add_lt_add_left hB hI h z) h

/-- Addition is cancellative on the left. -/
theorem add_left_cancel {x y z : N} (h : add z x = add z y) : x = y :=
  injective_of_lt_imp_lt hB hI (fun h => add_lt_add_right hB hI h z) h

/-- `x < y → z < w → x + z < y + w`. -/
theorem add_lt_add {x y z w : N} (hxy : lt x y) (hzw : lt z w) : lt (add x z) (add y w) :=
  lt_trans hB hI (add_lt_add_left hB hI hxy z) (add_lt_add_right hB hI hzw y)

/-- `x ≤ x + y`. -/
theorem le_add_right (x y : N) : le x (add x y) := by
  rcases (le_def zero y).mp (zero_le hB hI y) with h | rfl
  · have h' := add_lt_add_right hB hI h x
    rw [add_zero hB] at h'
    exact le_of_lt h'
  · rw [add_zero hB]
    exact le_refl x

/-- `y ≤ x + y`. -/
theorem le_add_left (x y : N) : le y (add x y) := by
  rw [add_comm hB hI]
  exact le_add_right hB hI y x

/-- Two predicates bounded by `a` and `b` agree everywhere if they agree strictly below
`a + b`. -/
theorem iff_of_lt_add {P Q : N → Prop} {a b : N}
    (hP : ∀ i, P i → lt i a) (hQ : ∀ i, Q i → lt i b)
    (h : ∀ i, lt i (add a b) → (P i ↔ Q i)) (i : N) : P i ↔ Q i := by
  by_cases hi : lt i (add a b)
  · exact h i hi
  · exact ⟨fun hp => absurd (lt_of_lt_of_le hB hI (hP i hp) (le_add_right hB hI a b)) hi,
      fun hq => absurd (lt_of_lt_of_le hB hI (hQ i hq) (le_add_left hB hI a b)) hi⟩

/-- Bounded subtraction: if `x < y` then `y = x + k + 1` for some `k < y`. -/
theorem exists_eq_add_of_lt {x y : N} (h : lt x y) : ∃ k, lt k y ∧ y = add (add x k) one := by
  suffices ∀ y, lt x y → ∃ k, lt k y ∧ y = add (add x k) one from this y h
  refine induction_of_models_sigma0kInd hI (n := 1) (s := 0)
    (ltFormula (&0 : L2.Term (Empty ⊕ Fin 2)) (&1) ⟹ exLtN (&1) (&1 =' ((&0 + &2) + 1)))
    (.of_isSigma00 (by simp)) ![x] Fin.elim0 (fun _ => by simp)
    (fun h => absurd h (not_lt_zero hB x)) (fun y hy hxy => ?_)
  rcases (le_def x y).mp ((lt_add_one_iff hB).mp hxy) with h | rfl
  · obtain ⟨k, hk, hyk⟩ := hy h
    refine ⟨add k one, (add_one_lt_add_one_iff hB hI).mpr hk, ?_⟩
    rw [hyk, add_add_one hB]
  · exact ⟨zero, (lt_add_one_iff hB).mpr (zero_le hB hI x), by rw [add_zero hB]⟩

/-- Every nonzero element is a successor: if `x ≠ 0` then `x = y + 1` for some `y < x`. -/
theorem exists_eq_add_one_of_ne_zero {x : N} (h : x ≠ zero) : ∃ y, lt y x ∧ x = add y one := by
  obtain ⟨k, hk, hx⟩ := exists_eq_add_of_lt hB hI (zero_lt_of_ne_zero hB hI h)
  exact ⟨k, hk, by rw [hx, zero_add hB hI]⟩

/-- `x ≤ y ↔ ∃ k, y = x + k`. -/
theorem le_iff_exists_add {x y : N} : le x y ↔ ∃ k, y = add x k := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ le_add_right hB hI x k⟩
  rcases (le_def x y).mp h with h | rfl
  · obtain ⟨k, -, hk⟩ := exists_eq_add_of_lt hB hI h
    exact ⟨add k one, by rw [hk, add_add_one hB]⟩
  · exact ⟨zero, (add_zero hB x).symm⟩

/-- Multiplication on the right by a positive element preserves `<`. -/
theorem mul_lt_mul_of_pos_right {x y z : N} (h : lt x y) (hz : lt zero z) :
    lt (mul x z) (mul y z) := by
  suffices key : ∀ k, lt (mul x (add k one)) (mul y (add k one)) by
    obtain ⟨k, -, hk⟩ := exists_eq_add_of_lt hB hI hz
    rw [hk, zero_add hB hI]
    exact key k
  refine induction_of_models_sigma0kInd hI (n := 2) (s := 0)
    (ltFormula (&0 * (&2 + 1) : L2.Term (Empty ⊕ Fin 3)) (&1 * (&2 + 1)))
    (.of_isSigma00 (by simp)) ![x, y] Fin.elim0 (fun _ => by simp) ?_ (fun k hk => ?_)
  · rwa [zero_add hB hI, mul_one hB hI, mul_one hB hI]
  · rw [mul_add_one hB x, mul_add_one hB y]
    exact add_lt_add hB hI hk h

/-- Multiplication on the left by a positive element preserves `<`. -/
theorem mul_lt_mul_of_pos_left {x y z : N} (h : lt x y) (hz : lt zero z) :
    lt (mul z x) (mul z y) := by
  rw [mul_comm hB hI z x, mul_comm hB hI z y]
  exact mul_lt_mul_of_pos_right hB hI h hz

/-- `x · z < y · z ↔ x < y` for `0 < z`. -/
theorem mul_lt_mul_iff_right {x y z : N} (hz : lt zero z) : lt (mul x z) (mul y z) ↔ lt x y :=
  lt_iff_of_lt_imp_lt hB hI (fun h => mul_lt_mul_of_pos_right hB hI h hz)

/-- `z · x < z · y ↔ x < y` for `0 < z`. -/
theorem mul_lt_mul_iff_left {x y z : N} (hz : lt zero z) : lt (mul z x) (mul z y) ↔ lt x y :=
  lt_iff_of_lt_imp_lt hB hI (fun h => mul_lt_mul_of_pos_left hB hI h hz)

/-- Cancellation of a positive left factor in `≤`: `z · x ≤ z · y → 0 < z → x ≤ y`. -/
theorem le_of_mul_le_mul_left {x y z : N} (h : le (mul z x) (mul z y)) (hz : lt zero z) :
    le x y :=
  (not_lt hB hI).mp fun hlt =>
    (not_lt hB hI).mpr h (mul_lt_mul_of_pos_left hB hI hlt hz)

/-- Multiplication by a nonzero element is cancellative on the right. -/
theorem mul_right_cancel₀ {x y z : N} (hz : z ≠ zero) (h : mul x z = mul y z) : x = y :=
  injective_of_lt_imp_lt hB hI
    (fun h => mul_lt_mul_of_pos_right hB hI h (zero_lt_of_ne_zero hB hI hz)) h

/-- Multiplication by a nonzero element is cancellative on the left. -/
theorem mul_left_cancel₀ {x y z : N} (hz : z ≠ zero) (h : mul z x = mul z y) : x = y :=
  injective_of_lt_imp_lt hB hI
    (fun h => mul_lt_mul_of_pos_left hB hI h (zero_lt_of_ne_zero hB hI hz)) h

/-- The product of two nonzero elements is nonzero. -/
theorem mul_ne_zero {x y : N} (hx : x ≠ zero) (hy : y ≠ zero) : mul x y ≠ zero :=
  fun h => hy (mul_left_cancel₀ hB hI hx (h.trans (mul_zero hB x).symm))

/-- Multiplying on the right by a nonzero element does not decrease: `b ≠ 0 → a ≤ a · b`. -/
theorem le_mul_of_ne_zero_right {a b : N} (hb : b ≠ zero) : le a (mul a b) := by
  obtain ⟨k, -, rfl⟩ := exists_eq_add_one_of_ne_zero hB hI hb
  rw [mul_add_one hB]
  exact le_add_left hB hI (mul a k) a

end Order

section Division

variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- Bounded Euclidean division: for `b ≠ 0`, every `a` is `b · q + r` for some `q ≤ a` and
some `r < b`. -/
theorem exists_eq_mul_add {b : N} (hb : b ≠ zero) (a : N) :
    ∃ q r, le q a ∧ lt r b ∧ a = add (mul b q) r := by
  -- Induction on `a` for the `Σ⁰₀` statement `∃ q < a + 1, ∃ r < b, a = b · q + r`.
  have key : ∀ a : N, ∃ q, lt q (add a one) ∧ ∃ r, lt r b ∧ a = add (mul b q) r := by
    refine induction_of_models_sigma0kInd hI (n := 1) (s := 0)
      (exLtN (&1 + 1 : L2.Term (Empty ⊕ Fin 2)) (exLtN (&0) (&1 =' ((&0 * &2) + &3))))
      (.of_isSigma00 (by simp)) ![b] Fin.elim0 (fun _ => by simp)
      ⟨zero, lt_add_one hB zero, zero, zero_lt_of_ne_zero hB hI hb,
        by rw [mul_zero hB, add_zero hB]⟩ (fun a ⟨q, hq, r, hr, ha⟩ => ?_)
    rcases (le_def _ _).mp ((add_one_le_iff hB hI).mpr hr) with h | h
    · refine ⟨q, lt_trans hB hI hq (lt_add_one hB _), add r one, h, ?_⟩
      rw [ha, add_add_one hB]
    · refine ⟨add q one, (add_one_lt_add_one_iff hB hI).mpr hq, zero,
        zero_lt_of_ne_zero hB hI hb, ?_⟩
      rw [ha, add_zero hB, mul_add_one hB, ← add_add_one hB, h]
  obtain ⟨q, hq, r, hr, ha⟩ := key a
  exact ⟨q, r, (lt_add_one_iff hB).mp hq, hr, ha⟩

/-- If `r < b` and `q < q'` then `b · q + r < b · q' + r'`. -/
theorem mul_add_lt_mul_add {b q q' r r' : N} (hr : lt r b) (hq : lt q q') :
    lt (add (mul b q) r) (add (mul b q') r') := by
  have hb : lt zero b := lt_of_le_of_lt hB hI (zero_le hB hI r) hr
  -- `b · q + r < b · q + b = b · (q + 1) ≤ b · q' ≤ b · q' + r'`.
  have h₁ : le (mul b (add q one)) (mul b q') := by
    rcases (le_def _ _).mp ((add_one_le_iff hB hI).mpr hq) with h | h
    · exact le_of_lt (mul_lt_mul_of_pos_left hB hI h hb)
    · rw [h]
      exact le_refl _
  refine lt_of_lt_of_le hB hI ?_ (le_trans hB hI h₁ (le_add_right hB hI _ r'))
  rw [mul_add_one hB]
  exact add_lt_add_right hB hI hr _

/-- Uniqueness of Euclidean division: if `b · q + r = b · q' + r'` with `r, r' < b`, then
`q = q'` and `r = r'`. -/
theorem eq_and_eq_of_mul_add_eq_mul_add {b q q' r r' : N} (hr : lt r b) (hr' : lt r' b)
    (h : add (mul b q) r = add (mul b q') r') : q = q' ∧ r = r' := by
  rcases lt_trichotomy hB hI q q' with hq | rfl | hq
  · exact absurd h (ne_of_lt hB hI (mul_add_lt_mul_add hB hI hr hq))
  · exact ⟨rfl, add_left_cancel hB hI h⟩
  · exact absurd h.symm (ne_of_lt hB hI (mul_add_lt_mul_add hB hI hr' hq))

/-- Euclidean division with unique quotient and remainder: for `b ≠ 0`, every `a` has a unique
pair `(q, r)` with `r < b` and `a = b · q + r`. -/
theorem existsUnique_eq_mul_add {b : N} (hb : b ≠ zero) (a : N) :
    ∃! p : N × N, lt p.2 b ∧ a = add (mul b p.1) p.2 := by
  obtain ⟨q, r, -, hr, ha⟩ := exists_eq_mul_add hB hI hb a
  refine ⟨(q, r), ⟨hr, ha⟩, fun ⟨q', r'⟩ ⟨hr', ha'⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_mul_add_eq_mul_add hB hI hr' hr (ha'.symm.trans ha)
  rfl

/-- `x + x = (1 + 1) · x`. -/
theorem add_self_eq_two_mul (x : N) :
    add x x = mul (add one one) x := by
  rw [add_mul hB hI, one_mul hB hI]

/-- Doubling is injective: `x + x = y + y ↔ x = y`. -/
theorem add_self_inj {x y : N} : add x x = add y y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [add_self_eq_two_mul hB hI x, add_self_eq_two_mul hB hI y] at h
  exact mul_left_cancel₀ hB hI (add_one_ne_zero hB one) h

/-- An even number cannot equal an odd number: `x + x ≠ (u + u) + 1`. -/
theorem add_self_ne_add_self_add_one (x u : N) :
    add x x ≠ add (add u u) one := by
  intro h
  have htwo : lt (one : N) (add one one) := lt_add_one hB one
  have hzero : lt zero (add one one) :=
    lt_trans hB hI (zero_lt_one hB hI) htwo
  have hdiv : add (mul (add one one) x) zero =
      add (mul (add one one) u) one := by
    rw [add_zero hB, ← add_self_eq_two_mul hB hI x, ← add_self_eq_two_mul hB hI u, h]
  have ⟨_, hrem⟩ := eq_and_eq_of_mul_add_eq_mul_add hB hI hzero htwo hdiv
  exact one_ne_zero hB hrem.symm

/-- `u ↦ (u + u) + 1` is injective: `(u + u) + 1 = (v + v) + 1 ↔ u = v`. -/
theorem add_self_add_one_inj {u v : N} :
    add (add u u) one = add (add v v) one ↔ u = v :=
  ⟨fun h => (add_self_inj hB hI).mp (add_one_injective hB h), fun h => h ▸ rfl⟩

end Division

section Instances

variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- The commutative semiring structure induced on the first-order part of a model of `basicAxioms`
and `Σ⁰₀` induction. Because it depends on `hB` and `hI`, install it locally with
`letI := commSemiring hB hI`; marked `@[expose, instance_reducible]` so downstream modules can
unify it with `compatibleArithOfStructure` and the ambient `L2.Structure N`. -/
@[expose, instance_reducible]
def commSemiring : CommSemiring N where
  zero := L2.zero
  one := L2.one
  add := L2.add
  mul := L2.mul
  nsmul := @nsmulRec N ⟨L2.zero⟩ ⟨L2.add⟩
  add_assoc := add_assoc hB hI
  zero_add := zero_add hB hI
  add_zero := add_zero hB
  add_comm := add_comm hB hI
  left_distrib := mul_add hB hI
  right_distrib := add_mul hB hI
  zero_mul := zero_mul hB hI
  mul_zero := mul_zero hB
  mul_assoc := mul_assoc hB hI
  one_mul := one_mul hB hI
  mul_one := mul_one hB hI
  mul_comm := mul_comm hB hI

/-- The linear order induced on the first-order part of a model of `basicAxioms` and `Σ⁰₀`
induction. Because it depends on `hB` and `hI`, install it locally with
`letI := linearOrder hB hI`; marked `@[expose, instance_reducible]` so downstream modules can
unify it with `compatibleArithOfStructure` and the ambient `L2.Structure N`. -/
@[expose, instance_reducible]
noncomputable def linearOrder : LinearOrder N :=
  letI : IsStrictTotalOrder N L2.lt :=
    { irrefl := lt_irrefl hB hI
      trans := fun _ _ _ => lt_trans hB hI
      toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {a b} =>
        lt_trichotomy hB hI a b }
  letI : DecidableRel (L2.lt (N := N)) := Classical.decRel L2.lt
  linearOrderOfSTO L2.lt

/-- The strict ordered semiring structure induced on the first-order part of a model of
`basicAxioms` and `Σ⁰₀` induction. -/
theorem isStrictOrderedRing :
    letI := commSemiring hB hI
    letI := linearOrder hB hI
    IsStrictOrderedRing N := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  have : PosMulStrictMono N :=
    ⟨fun _ ha _ _ hbc => by
      rw [← L2.lt_iff, ← L2.mul_eq, ← L2.mul_eq]
      rw [← L2.zero_eq, ← L2.lt_iff] at ha
      exact mul_lt_mul_of_pos_left hB hI ((L2.lt_iff _ _).mpr hbc) ha⟩
  exact
    { IsOrderedCancelAddMonoid.of_add_lt_add_left (fun a _ _ h => by
        rw [← L2.lt_iff, ← L2.add_eq, ← L2.add_eq]
        exact add_lt_add_right hB hI ((L2.lt_iff _ _).mpr h) a) with
      zero_le_one := by
        rw [← L2.zero_eq, ← L2.one_eq, ← L2.le_iff]
        exact le_of_lt (zero_lt_one hB hI)
      exists_pair_ne := ⟨L2.one, L2.zero, one_ne_zero hB⟩
      toPosMulStrictMono := inferInstance
      toMulPosStrictMono := PosMulStrictMono.toMulPosStrictMono }

/-- The canonically ordered addition structure induced on the first-order part of a model of
`basicAxioms` and `Σ⁰₀` induction. -/
theorem canonicallyOrderedAdd :
    letI := commSemiring hB hI
    letI := linearOrder hB hI
    CanonicallyOrderedAdd N := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  exact
    { exists_add_of_le := fun {a b} hab => by
        rw [← L2.le_iff] at hab
        obtain ⟨k, rfl⟩ := (le_iff_exists_add hB hI).mp hab
        exact ⟨k, (L2.add_eq a k).symm⟩
      le_add_self := fun a b => by
        rw [← L2.le_iff, ← L2.add_eq]
        exact le_add_left hB hI b a
      le_self_add := fun a b => by
        rw [← L2.le_iff, ← L2.add_eq]
        exact le_add_right hB hI a b }

/-- An element strictly below `a + b` either lies below `a` or has the form `a + k` with
`k < b`. -/
theorem lt_or_exists_add_of_lt_add {i a b : N} (h : lt i (add a b)) :
    lt i a ∨ ∃ k, lt k b ∧ i = add a k := by
  let := commSemiring hB hI
  let := linearOrder hB hI
  have := isStrictOrderedRing hB hI
  have := canonicallyOrderedAdd hB hI
  let : CompatibleArith N := compatibleArithOfStructure (N := N)
  have h' : i < a + b := by rwa [← L2.lt_iff, ← L2.add_eq]
  simpa only [L2.lt_iff, L2.add_eq] using lt_add_iff_lt_left_or_exists_lt.mp h'

end Instances

end TauCeti.SecondOrderArithmetic.L2

namespace FirstOrder.Language.Term

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

/-- An arithmetic term whose last variable ranges up to `t` admits a term bound independent
of that variable, uniform over all models of basic arithmetic and bounded induction. -/
theorem exists_uniform_bound_l2 {α : Type u'} {n : ℕ}
    (t : L2.Term (α ⊕ Fin n)) (u : L2.Term (α ⊕ Fin (n + 1))) :
    ∃ b : L2.Term (α ⊕ Fin n), ∀ {N : Type w} [L2.Structure N] {M : TauCeti.SecondOrder.Model N},
      M ⊨ basicAxioms → M ⊨ sigma0kInd 0 → ∀ (v : α → N) (xs : Fin n → N) (x : N),
      L2.le x (t.realize (Sum.elim v xs)) →
      L2.le (u.realize (Sum.elim v (Fin.snoc xs x))) (b.realize (Sum.elim v xs)) := by
  let σ : Fin (n + 1) → L2.Term (α ⊕ Fin n) := Fin.snoc (fun i => &i) t
  refine ⟨u.subst (Sum.elim (Term.var ∘ Sum.inl) σ), ?_⟩
  intro N _ M hB hI v xs x hx
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  have := L2.canonicallyOrderedAdd hB hI
  let : L2.CompatibleArith N := L2.compatibleArithOfStructure (N := N)
  rw [Term.realize_subst, Term.realize_sumElim_var_inl, L2.le_iff]
  refine u.monotone_realize_l2 ?_
  rintro (a | i)
  · exact le_rfl
  · induction i using Fin.lastCases with
    | last => simpa [σ] using (L2.le_iff _ _).mp hx
    | cast i => simp [σ]

end FirstOrder.Language.Term

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- Predicate-level minimization from induction for the initial-segment property
`fun b => ∀ y, L2.lt y b → ¬ P y` in any model of `basicAxioms`. -/
theorem exists_least_of_induction {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) {P : N → Prop}
    (hind : (∀ y, L2.lt y L2.zero → ¬ P y) →
      (∀ b, (∀ y, L2.lt y b → ¬ P y) → ∀ y, L2.lt y (L2.add b L2.one) → ¬ P y) →
      ∀ b y, L2.lt y b → ¬ P y)
    (hx : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, L2.lt y x → ¬ P y := by
  by_contra hno
  have hall : ∀ b y, L2.lt y b → ¬ P y :=
    hind (fun y hy => absurd hy (L2.not_lt_zero hB y)) fun b ih y hy => by
      rcases (L2.le_def y b).mp ((L2.lt_add_one_iff hB).mp hy) with hlt | rfl
      · exact ih y hlt
      · exact fun hb => hno ⟨y, hb, ih⟩
  obtain ⟨x, hx⟩ := hx
  exact hall (L2.add x L2.one) x (L2.lt_add_one hB x) hx

private theorem exists_antitone_isSigma00_of_isArithLevel {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {b : Bool} {k n s : ℕ} {φ : BareFormula L2 n s}
    (hφ : φ.IsArithLevel b k) (hb : b = false) (hk : k = 1) :
    ∃ θ : BareFormula L2 (n + 1) s, θ.IsSigma00 ∧
      (∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M) (w₁ w₂ : N),
        L2.le w₁ w₂ → θ.Realize M (Fin.snoc xs w₂) Xs → θ.Realize M (Fin.snoc xs w₁) Xs) ∧
      ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M),
        φ.Realize M xs Xs ↔ ∀ w : N, θ.Realize M (Fin.snoc xs w) Xs := by
  induction hφ with
  | sigma00 _ => cases hk
  | @lift _ _ n s φ' h' =>
    cases hk
    have h0 : φ'.IsSigma00 := BoundedFormula.isArithLevel_zero_iff.mp h'
    exact ⟨φ'.liftN, h0.liftN,
      fun xs Xs _ _ _ h => by
        simpa [BareFormula.Realize, Fin.snoc_castSucc] using h,
      fun xs Xs => by
        simp only [BareFormula.Realize, BoundedFormula.realize_liftN, Fin.snoc_castSucc]
        exact ⟨fun h _ => h, fun h => h L2.zero⟩⟩
  | exN _ _ => cases hb
  | @allN _ n s ψ _ ih =>
    cases hb; cases hk
    obtain ⟨θ', hθ', hanti, heq⟩ := ih rfl rfl
    let body : BareFormula L2 (n + 2) s :=
      θ'.substBoundN (Fin.snoc
        (FirstOrder.Language.Term.liftSubst
          (fun i : Fin n => (&(i.castSucc) : L2.Term (Empty ⊕ Fin (n + 1)))))
        (&((Fin.last n).castSucc)))
    let θ : BareFormula L2 (n + 1) s := L2.allLtN (&(Fin.last n)) body
    have hθ_real : ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M) (w : N),
        θ.Realize M (Fin.snoc xs w) Xs ↔
          ∀ x : N, L2.lt x w → θ'.Realize M (Fin.snoc (Fin.snoc xs x) w) Xs := by
      intro xs Xs w
      simp [θ, body, BareFormula.Realize, BoundedFormula.realize_substBoundN_snoc,
        -BoundedFormula.realize_substBoundN, FirstOrder.Language.Term.realize_liftSubst,
        Fin.snoc_castSucc]
    refine ⟨θ, by simp [θ, body, hθ'.substBoundN], ?_, ?_⟩
    · intro xs Xs w₁ w₂ hw h2
      rw [hθ_real] at h2 ⊢
      exact fun x hx => hanti (Fin.snoc xs x) Xs w₁ w₂ hw (h2 x (L2.lt_of_lt_of_le hB hI hx hw))
    · intro xs Xs
      simp only [BareFormula.Realize, BoundedFormula.realize_allN, hθ_real, heq]
      refine ⟨fun h w x _ => h x w, fun h x w' => ?_⟩
      let w := L2.add (L2.add x w') L2.one
      have hxw : L2.lt x w :=
        L2.lt_of_le_of_lt hB hI (L2.le_add_right hB hI x w') (L2.lt_add_one hB _)
      have hww' : L2.le w' w :=
        L2.le_trans hB hI (L2.le_add_left hB hI x w') (L2.le_add_right hB hI _ L2.one)
      exact hanti (Fin.snoc xs x) Xs w' w hww' (h w x hxw)

/-- In a model of `basicAxioms` and `Σ⁰₀` induction, every `Π⁰₁` formula is equivalent to a
universal quantification over an antitone `Σ⁰₀` matrix. -/
theorem exists_antitone_isSigma00_of_isPi0_one {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) {n s : ℕ}
    {φ : BareFormula L2 n s} (hφ : φ.IsPi0 1) :
    ∃ θ : BareFormula L2 (n + 1) s, θ.IsSigma00 ∧
      (∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M) (w₁ w₂ : N),
        L2.le w₁ w₂ → θ.Realize M (Fin.snoc xs w₂) Xs → θ.Realize M (Fin.snoc xs w₁) Xs) ∧
      ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M),
        φ.Realize M xs Xs ↔ ∀ w : N, θ.Realize M (Fin.snoc xs w) Xs :=
  exists_antitone_isSigma00_of_isArithLevel hB hI hφ rfl rfl

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.BoundedFormula

open TauCeti.SecondOrderArithmetic

variable {α : Type u'} {β : Type v'} {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Realization of `boundExN φ` is monotone in the witness bound `u` for every formula `φ` in
any model of `basicAxioms` and `Σ⁰₀` induction. -/
theorem realize_boundExN_mono (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {n s : ℕ}
    {φ : BoundedFormula L2 α β n s} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {u u' : N} (hu : L2.le u u') :
    (boundExN φ).Realize M v (Fin.snoc xs u) V Xs →
      (boundExN φ).Realize M v (Fin.snoc xs u') V Xs := by
  induction φ using wrapQInduction true with
  | sigma00 h0 => simp [h0]
  | wrap h0 ih =>
    rw [wrapQ_true] at h0 ⊢
    simp only [realize_boundExN_exN_of_not_isSigma00 h0]
    rintro ⟨y, hy, hsat⟩
    exact ⟨y, L2.lt_of_lt_of_le hB hI0 hy hu, ih hsat⟩
  | other _ hne =>
    rw [boundExN_of_ne_exN (by simpa using hne)]
    simp

/-- In any model of `basicAxioms` and `Σ⁰₀` induction, a formula `φ` holds iff its bounded
truncation `boundExN φ` holds for some witness bound `u`. -/
theorem realize_iff_exists_boundExN (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {n s : ℕ}
    {φ : BoundedFormula L2 α β n s} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    φ.Realize M v xs V Xs ↔ ∃ u : N, (boundExN φ).Realize M v (Fin.snoc xs u) V Xs := by
  have : Nonempty N := M.nonempty_carrier
  induction φ using wrapQInduction true with
  | sigma00 h0 => simp [h0]
  | wrap h0 ih =>
    rw [wrapQ_true] at h0 ⊢
    simp only [realize_exN, realize_boundExN_exN_of_not_isSigma00 h0]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨u₁, hu₁⟩ := ih.mp hy
      let u := L2.add (L2.add y u₁) L2.one
      have hyu : L2.lt y u := (L2.lt_add_one_iff hB).mpr (L2.le_add_right hB hI0 y u₁)
      have hu₁u : L2.le u₁ u :=
        L2.le_trans hB hI0 (L2.le_add_left hB hI0 y u₁) (L2.le_of_lt (L2.lt_add_one hB _))
      exact ⟨u, y, hyu, realize_boundExN_mono hB hI0 hu₁u hu₁⟩
    · rintro ⟨u, y, -, hsat⟩
      exact ⟨y, ih.mpr ⟨u, hsat⟩⟩
  | other _ hne =>
    rw [boundExN_of_ne_exN (by simpa using hne)]
    simp only [realize_liftN, Fin.snoc_castSucc]
    exact ⟨fun h => ⟨L2.zero, h⟩, fun ⟨_, h⟩ => h⟩

end TauCeti.SecondOrder.BoundedFormula
