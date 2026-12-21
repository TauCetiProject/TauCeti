/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Directed
public import Mathlib.Order.Interval.Finset.Defs
public import TauCeti.Data.Nat.Factorial.Basic

/-!
# Ramification indices

Ramified Laurent levels are indexed by positive natural numbers ordered by divisibility. This
file introduces that index type, shows it is a locally finite directed order with bottom
element `1`, and records the transition degree `m / n` attached to `n ∣ m`. The factorial
indices `(i + 1)!` are monotone and cofinal in this order.

## Main definitions

* `TauCeti.RamificationIndex`: positive natural numbers ordered by divisibility.
* `TauCeti.RamificationIndex.divisors`: the finite set of indices below a given index.
* `TauCeti.RamificationIndex.transitionDegree`: the quotient `m / n` attached to `n ≤ m`.
* `TauCeti.RamificationIndex.factorial`: the index `(i + 1)!`.
-/

public section

open scoped Nat

namespace TauCeti

/-- Positive ramification indices, ordered by divisibility rather than by their usual order. -/
@[ext]
structure RamificationIndex where
  /-- The positive natural number underlying a ramification index. -/
  toPNat : ℕ+

namespace RamificationIndex

instance : LE RamificationIndex := ⟨fun n m ↦ n.toPNat ∣ m.toPNat⟩

/-- Comparison of ramification indices is divisibility of the underlying positive integers. -/
@[simp]
theorem le_iff_dvd {n m : RamificationIndex} : n ≤ m ↔ n.toPNat ∣ m.toPNat := Iff.rfl

instance : PartialOrder RamificationIndex where
  le := (· ≤ ·)
  le_refl n := dvd_refl n.toPNat
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ hnm hmn := RamificationIndex.ext (PNat.dvd_antisymm hnm hmn)

instance : IsDirectedOrder RamificationIndex where
  directed n m := ⟨⟨n.toPNat * m.toPNat⟩, ⟨m.toPNat, rfl⟩,
    ⟨n.toPNat, mul_comm _ _⟩⟩

instance : OrderBot RamificationIndex where
  bot := ⟨1⟩
  bot_le n := one_dvd n.toPNat

/-- The least ramification index is `1`. -/
@[simp]
theorem toPNat_bot : (⊥ : RamificationIndex).toPNat = 1 := rfl

/-- The quotient `m / n` attached to a divisibility relation `n ≤ m`. -/
def transitionDegree {n m : RamificationIndex} (_h : n ≤ m) : ℕ+ :=
  PNat.divExact m.toPNat n.toPNat

/-- The transition degree along `n ≤ m` is the exact quotient `m / n` of positive naturals. -/
theorem transitionDegree_def {n m : RamificationIndex} (h : n ≤ m) :
    transitionDegree h = PNat.divExact m.toPNat n.toPNat := (rfl)

/-- Multiplying an index by its transition degree recovers the target index. -/
theorem mul_transitionDegree {n m : RamificationIndex} (h : n ≤ m) :
    n.toPNat * transitionDegree h = m.toPNat :=
  PNat.mul_div_exact h

@[simp]
theorem transitionDegree_refl (n : RamificationIndex) :
    transitionDegree (le_refl n) = 1 := by
  apply mul_left_cancel (a := n.toPNat)
  rw [mul_transitionDegree, mul_one]

/-- Transition degrees multiply along a chain of ramification indices. -/
theorem transitionDegree_trans {n m l : RamificationIndex} (hnm : n ≤ m) (hml : m ≤ l) :
    transitionDegree hnm * transitionDegree hml = transitionDegree (hnm.trans hml) := by
  apply mul_left_cancel (a := n.toPNat)
  calc
    n.toPNat * (transitionDegree hnm * transitionDegree hml) =
        (n.toPNat * transitionDegree hnm) * transitionDegree hml := (mul_assoc _ _ _).symm
    _ = m.toPNat * transitionDegree hml := by rw [mul_transitionDegree hnm]
    _ = l.toPNat := mul_transitionDegree hml
    _ = n.toPNat * transitionDegree (hnm.trans hml) :=
      (mul_transitionDegree (hnm.trans hml)).symm

/-! ### Factorial ramification indices -/

/-- The factorial index of exponent `(i + 1)!`. -/
def factorial (i : ℕ) : RamificationIndex :=
  ⟨⟨(i + 1)!, Nat.factorial_pos _⟩⟩

/-- The factorial index `factorial i` has exponent `(i + 1)!`. -/
@[simp]
theorem coe_toPNat_factorial (i : ℕ) : ((factorial i).toPNat : ℕ) = (i + 1)! :=
  (rfl)

/-- The factorial indices are monotone: `(i + 1)! ∣ (j + 1)!` for `i ≤ j`. -/
theorem monotone_factorial : Monotone factorial := fun _ _ h =>
  le_iff_dvd.2 (PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (Nat.succ_le_succ h)))

/-- The factorial indices are cofinal: every index `n` divides the factorial index
`n! = (n - 1 + 1)!`. -/
theorem le_factorial_coe_toPNat_sub_one (n : RamificationIndex) :
    n ≤ factorial ((n.toPNat : ℕ) - 1) :=
  le_iff_dvd.2 (PNat.dvd_iff.2 (Nat.dvd_factorial_sub_one_add_one (n.toPNat : ℕ)))

/-! ### Divisor intervals

Adapted from B. Braams, `lean-COMB`, `COMB/GeneratingFunctions/Mobius.lean`,
<https://github.com/bjbraams/lean-COMB>. -/

open Finset

instance : DecidableEq RamificationIndex := fun a b ↦
  decidable_of_iff (a.toPNat = b.toPNat) RamificationIndex.ext_iff.symm

instance : DecidableLE RamificationIndex := fun a b ↦
  decidable_of_iff ((a.toPNat : ℕ) ∣ b.toPNat) (by rw [le_iff_dvd, PNat.dvd_iff])

/-- The divisors of `n`, as a finite set of elements of the divisor poset. -/
def divisors (n : RamificationIndex) : Finset RamificationIndex :=
  (n.toPNat : ℕ).divisors.attach.map
    ⟨fun d ↦ ⟨⟨d.val, Nat.pos_of_mem_divisors d.property⟩⟩, fun d d' h ↦
      Subtype.ext (by injection h with h; exact congrArg PNat.val h)⟩

/-- The divisors of `n` are the elements below `n`. -/
@[simp]
theorem mem_divisors {a n : RamificationIndex} : a ∈ divisors n ↔ a ≤ n := by
  rw [le_iff_dvd, PNat.dvd_iff, divisors, mem_map]
  constructor
  · rintro ⟨d, -, rfl⟩
    exact Nat.dvd_of_mem_divisors d.property
  · intro h
    exact ⟨⟨a.toPNat, Nat.mem_divisors.2 ⟨h, n.toPNat.ne_zero⟩⟩, mem_attach _ _, rfl⟩

/-- A sum over `divisors n` is a sum over the natural number divisors of `n`. -/
theorem sum_divisors {M : Type*} [AddCommMonoid M] (n : RamificationIndex) (f : ℕ → M) :
    ∑ a ∈ divisors n, f a.toPNat = ∑ d ∈ (n.toPNat : ℕ).divisors, f d := by
  rw [divisors, sum_map]
  exact sum_attach _ f

/-- The intervals of the divisor poset: `[a, b]` is the set of the divisors of `b` that are
multiples of `a`. -/
instance : LocallyFiniteOrder RamificationIndex :=
  LocallyFiniteOrder.ofIcc RamificationIndex (fun a b ↦ (divisors b).filter (a ≤ ·)) fun a b x ↦ by
    rw [mem_filter, mem_divisors, and_comm]

/-- The principal order ideal of `n` in the divisor poset is the set of the divisors of `n`. -/
theorem Iic_eq_divisors (n : RamificationIndex) : Iic n = divisors n := by
  ext
  rw [mem_Iic, mem_divisors]

end RamificationIndex

end TauCeti
