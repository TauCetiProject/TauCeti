/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite-level triangular lifting

A bijection on the already constructed prefix, together with a bijection
on each new digit fibre, is an explicit bijection on the next level.
Iteration gives compatible bijections at every finite level and hence
preserves uniform finite counts.

An affine linear fibre is supplied explicitly from a linear equivalence
and a translation.
-/

@[expose] public section

namespace PowerSeries.ResidueTube

section FiniteInputs

variable (k : Type*) [CommSemiring k]

/-- A polynomial input modulo `t^n`, represented by its `n` coefficients. -/
abbrev TruncatedInput (d n : ℕ) := Fin d → Fin n → k

/-- The distinguished degree-`< n` polynomial representative of an input. -/
noncomputable def liftDigits {n : ℕ} (x : Fin n → k) : PowerSeries k :=
  ∑ i : Fin n, PowerSeries.monomial (R := k) i.val (x i)

@[simp] theorem coeff_liftDigits {n : ℕ} (x : Fin n → k) (i : Fin n) :
    PowerSeries.coeff (R := k) i.val (liftDigits k x) = x i := by
  classical
  rw [liftDigits, map_sum, Finset.sum_eq_single i]
  · exact PowerSeries.coeff_monomial_same i.val (x i)
  · intro j _ hji
    have hij : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
    simp [PowerSeries.coeff_monomial, hij]
  · simp

/-- Equality modulo `t^n`, specified without a quotient construction. -/
def EqualMod (n : ℕ) (f g : PowerSeries k) : Prop :=
  ∀ j < n, PowerSeries.coeff (R := k) j f = PowerSeries.coeff (R := k) j g

theorem EqualMod.refl (n : ℕ) (f : PowerSeries k) : EqualMod k n f f :=
  fun _ _ => rfl

theorem EqualMod.add {n : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries k}
    (hf : EqualMod k n f₁ f₂) (hg : EqualMod k n g₁ g₂) :
    EqualMod k n (f₁ + g₁) (f₂ + g₂) := by
  intro j hj
  simp only [map_add, hf j hj, hg j hj]

theorem EqualMod.mul {n : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries k}
    (hf : EqualMod k n f₁ f₂) (hg : EqualMod k n g₁ g₂) :
    EqualMod k n (f₁ * g₁) (f₂ * g₂) := by
  intro j hj
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have hab' : ab.1 + ab.2 = j := Finset.mem_antidiagonal.mp hab
  rw [hf ab.1 (lt_of_le_of_lt (by omega) hj),
      hg ab.2 (lt_of_le_of_lt (by omega) hj)]

/-- Every polynomial evaluation respects equality modulo `t^n`. -/
theorem eval₂_equalMod {σ : Type*} {n : ℕ} (Δ : MvPolynomial σ k)
    {x y : σ → PowerSeries k} (h : ∀ i, EqualMod k n (x i) (y i)) :
    EqualMod k n (MvPolynomial.eval₂ (PowerSeries.C (R := k)) x Δ)
      (MvPolynomial.eval₂ (PowerSeries.C (R := k)) y Δ) := by
  induction Δ using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval₂_C]
      exact EqualMod.refl k n _
  | add p q hp hq =>
      simpa only [MvPolynomial.eval₂_add] using EqualMod.add k hp hq
  | mul_X p i hp =>
      simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
        EqualMod.mul k hp (h i)

/-- Forget the digits at depths `n,...,m-1`. -/
def truncateInput {d m n : ℕ} (h : n ≤ m)
    (x : TruncatedInput k d m) : TruncatedInput k d n :=
  fun a i => x a (Fin.castLE h i)

end FiniteInputs

section Digits

variable (k : Type*) (d : ℕ)

/-- Split a finite input into its existing prefix and its new last digit. -/
def splitLastInput (n : ℕ) :
    TruncatedInput k d (n + 1) ≃ TruncatedInput k d n × (Fin d → k) where
  toFun x := (fun a => Fin.init (x a), fun a => x a (Fin.last n))
  invFun y := fun a => Fin.snoc (y.1 a) (y.2 a)
  left_inv x := by
    funext a
    exact Fin.snoc_init_self (x a)
  right_inv y := by
    rcases y with ⟨oldDigits, digit⟩
    apply Prod.ext
    · funext a
      exact Fin.init_snoc (α := fun _ : Fin (n + 1) => k) (digit a) (oldDigits a)
    · funext a
      exact Fin.snoc_last (α := fun _ : Fin (n + 1) => k) (digit a) (oldDigits a)

theorem splitLastInput_prefix (n : ℕ) (x : TruncatedInput k d (n + 1)) :
    (splitLastInput k d n x).1 = truncateInput k (Nat.le_succ n) x := by
  rfl

/-- An arbitrary sequence of specified new-digit fibre equivalences. -/
abbrev DigitFibres :=
  ∀ n : ℕ, TruncatedInput k d n → (Fin d → k) ≃ (Fin d → k)

/-- Iterate the explicit triangular lifting construction to every depth. -/
def digitChange (F : DigitFibres k d) : ∀ n, TruncatedInput k d n ≃ TruncatedInput k d n
  | 0 => Equiv.refl _
  | n + 1 =>
      (splitLastInput k d n).trans
        ((Equiv.prodShear (digitChange F n) (F n)).trans
          (splitLastInput k d n).symm)

/-- The finite-level bijections are compatible when the last digit is forgotten. -/
theorem digitChange_prefix (F : DigitFibres k d) (n : ℕ)
    (x : TruncatedInput k d (n + 1)) :
    truncateInput k (Nat.le_succ n) (digitChange k d F (n + 1) x) =
      digitChange k d F n (truncateInput k (Nat.le_succ n) x) := by
  rw [← splitLastInput_prefix, ← splitLastInput_prefix]
  simp only [digitChange, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

end Digits

end PowerSeries.ResidueTube
