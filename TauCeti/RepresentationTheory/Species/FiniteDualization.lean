/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.Iterate
public import TauCeti.RepresentationTheory.Species.BimoduleDual

/-!
# Finite dualization of a periodic species arrow

For an arrow with a positive semilinear left-dual period, finite right dimension
throughout one period implies finite dimension on both sides of all iterated
duals. The right dual iterate at index `k` is semilinearly isomorphic to the
left dual iterate at any index congruent to `-k` modulo the period.

## References

The finite dualization condition is from P. Dowbor, C. M. Ringel and
D. Simson, *Hereditary artinian rings of finite representation type*,
LNM 832 (1980), §1, pp. 232–233.
-/

@[expose] public section

namespace TauCeti.Species.Arrow

universe u

/-- An arrow has finite dualization if every left and every right dual iterate
is finite-dimensional on both sides, including the arrow itself. -/
def HasFiniteDualization (X : Arrow.{u}) : Prop :=
  (∀ k : ℕ, (leftDual^[k] X).FiniteLeft ∧ (leftDual^[k] X).FiniteRight) ∧
    (∀ k : ℕ, (rightDual^[k] X).FiniteLeft ∧ (rightDual^[k] X).FiniteRight)

variable {X : Arrow.{u}} {m : ℕ}

/-- A left-dual period isomorphism induces a period isomorphism at every
position in the left-dual orbit. -/
def leftDualIteratePeriodIso (e : (leftDual^[m] X).Iso X) (k : ℕ) :
    (leftDual^[k + m] X).Iso (leftDual^[k] X) := by
  induction k with
  | zero => simpa only [Nat.zero_add, Function.iterate_zero_apply] using e
  | succ k ih => simpa only [Nat.succ_add, Function.iterate_succ_apply'] using ih.leftDual

/-- A left-dual iterate is semilinearly isomorphic to the iterate at its
index reduced modulo the period. -/
def leftDualIterateModIso (e : (leftDual^[m] X).Iso X) (k : ℕ) :
    (leftDual^[k] X).Iso (leftDual^[k % m] X) := by
  have reduce (i q : ℕ) : (leftDual^[i + m * q] X).Iso (leftDual^[i] X) := by
    induction q with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using Iso.refl (leftDual^[i] X)
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (leftDualIteratePeriodIso e (i + m * q)).trans ih
  simpa only [Nat.mod_add_div] using reduce (k % m) (k / m)

/-- The left dimension at one position is finite exactly when the right
dimension at the next position, reduced modulo the period, is finite. -/
theorem finiteLeft_leftDualIterate_iff (e : (leftDual^[m] X).Iso X) (i : ℕ) :
    (leftDual^[i] X).FiniteLeft ↔ (leftDual^[(i + 1) % m] X).FiniteRight := by
  rw [← finiteRight_leftDual_iff, ← Function.iterate_succ_apply' leftDual i X]
  exact (leftDualIterateModIso e (i + 1)).finiteRight_iff

/-- The endpoint rings of an arrow with an odd left-dual period are isomorphic. -/
def rightEquivLeftOfOddPeriod (n : ℕ) (e : (leftDual^[2 * n + 1] X).Iso X) :
    X.right ≃+* X.left := by
  have swap (k : ℕ) : X.right ≃+* (leftDual^[2 * k + 1] X).left := by
    induction k with
    | zero => exact RingEquiv.refl _
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_right_comm, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact ih
  exact (swap n).trans e.left

/-- Cancel a string of left duals by right dualization. It suffices that
each bimodule to which a left dual was applied is finite on the left. -/
noncomputable def rightDualIterateIso {Y : Arrow.{u}} (k : ℕ) (e : (leftDual^[k] X).Iso Y)
    (h : ∀ i < k, (leftDual^[i] X).FiniteLeft) : (rightDual^[k] Y).Iso X := by
  induction k generalizing Y with
  | zero => exact e.symm
  | succ k ih =>
    rw [Function.iterate_succ_apply' leftDual] at e
    rw [Function.iterate_succ_apply rightDual]
    let ev := (leftDual^[k] X).leftRightIso (h k (Nat.lt_succ_self k))
    exact ih (ev.trans e.rightDual) fun i hi ↦ h i (Nat.lt_succ_of_lt hi)

/-- For a positive semilinear left-dual period, finite dualization is
equivalent to finite right dimension throughout one period. -/
theorem hasFiniteDualization_iff_of_leftDualPeriod (hm : 0 < m)
    (e : (leftDual^[m] X).Iso X) :
    X.HasFiniteDualization ↔ ∀ i < m, (leftDual^[i] X).FiniteRight := by
  constructor
  · intro h i _
    exact (h.1 i).2
  · intro h
    have both (i : ℕ) : (leftDual^[i] X).FiniteLeft ∧ (leftDual^[i] X).FiniteRight :=
      ⟨(finiteLeft_leftDualIterate_iff e i).mpr (h _ (Nat.mod_lt _ hm)),
        (leftDualIterateModIso e i).finiteRight_iff.mpr (h _ (Nat.mod_lt i hm))⟩
    refine ⟨both, fun k ↦ ?_⟩
    -- Take a left-dual index congruent to -k modulo m.
    have hd : m ∣ k + m.pred * k := by
      rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_pred_eq_of_pos hm]
      exact dvd_mul_right m k
    have g := leftDualIterateModIso e (k + m.pred * k)
    rw [Nat.mod_eq_zero_of_dvd hd, Function.iterate_zero_apply, Function.iterate_add_apply] at g
    let f := rightDualIterateIso k g fun j _ ↦ by
      rw [← Function.iterate_add_apply]
      exact (both _).1
    exact ⟨f.finiteLeft_iff.mpr (both _).1, f.finiteRight_iff.mpr (both _).2⟩

open MulOpposite

variable (D : Type u) [DivisionRing D]

/-- The regular bimodule as an arrow between two copies of the same division ring. -/
def regular : Arrow.{u} where
  left := D
  right := D
  carrier := D

/-- Evaluation at one identifies the left dual of the regular bimodule with itself. -/
def regularLeftDualIso : (regular D).leftDual.Iso (regular D) where
  left := .refl D
  right := .refl D
  map := (LinearMap.ringLmapEquivSelf D Dᵐᵒᵖ D).toAddEquiv
  map_left b φ := by
    change D at b
    change D →ₗ[D] D at φ
    change φ (1 * b) = b * φ 1
    simpa using φ.map_smul b 1
  map_right b := (LinearMap.ringLmapEquivSelf D Dᵐᵒᵖ D).map_smul (op b)

/-- The regular arrow has finite dualization, witnessed by its period one. -/
theorem hasFiniteDualization_regular : (regular D).HasFiniteDualization := by
  apply (hasFiniteDualization_iff_of_leftDualPeriod (X := regular D) (m := 1)
    Nat.one_pos (regularLeftDualIso D)).mpr
  intro i hi
  obtain rfl := Nat.lt_one_iff.mp hi
  apply (regularLeftDualIso D).finiteRight_iff.mp
  apply ((regular D).finiteRight_leftDual_iff).mpr
  exact inferInstanceAs (Module.Finite D D)

end TauCeti.Species.Arrow
