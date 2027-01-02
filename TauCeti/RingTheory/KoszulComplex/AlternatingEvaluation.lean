/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Commuting
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Alternating evaluation of functions on tuples

A family of points in a type gives an alternating evaluation on functions
of n arguments. The recursion uses the sign for deleting an index from
an ordered finite set. It works over arbitrary coefficient rings and
does not divide by a factorial.
-/

public noncomputable section

namespace TauCeti

open Finset TauCeti.ExteriorAlgebra

variable {ι G M N : Type*} [LinearOrder ι] [AddCommGroup M] [AddCommGroup N]
  (g : ι → G) {n : ℕ}

/-- Sum over all orderings with their signs, by expanding in the first argument. -/
def alternatingEval : (n : ℕ) → ((Fin n → G) → M) → Finset ι → M
  | 0, f, J => if J = ∅ then f Fin.elim0 else 0
  | n + 1, f, J => ∑ i ∈ J, basisEraseSign i J •
      alternatingEval n (fun t ↦ f (Fin.cons (g i) t)) (J.erase i)

@[simp]
theorem alternatingEval_zero (f : (Fin 0 → G) → M) (J : Finset ι) :
    alternatingEval g 0 f J = if J = ∅ then f Fin.elim0 else 0 := by
  rw [alternatingEval]

theorem alternatingEval_succ (f : (Fin (n + 1) → G) → M) (J : Finset ι) :
    alternatingEval g (n + 1) f J = ∑ i ∈ J, basisEraseSign i J •
      alternatingEval g n (fun t ↦ f (Fin.cons (g i) t)) (J.erase i) := by
  rw [alternatingEval]

theorem alternatingEval_add (f h : (Fin n → G) → M) (J : Finset ι) :
    alternatingEval g n (fun t ↦ f t + h t) J =
      alternatingEval g n f J + alternatingEval g n h J := by
  induction n generalizing J with
  | zero => by_cases e : J = ∅ <;> simp [e]
  | succ n ih =>
    simp only [alternatingEval_succ, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [ih, smul_add]

@[simp]
theorem alternatingEval_of_zero (n : ℕ) (J : Finset ι) :
    alternatingEval g n (fun _ ↦ (0 : M)) J = 0 := by
  induction n generalizing J with
  | zero => simp
  | succ n ih => simp [alternatingEval_succ, ih]

theorem alternatingEval_map {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (u : F) (f : (Fin n → G) → M) (J : Finset ι) :
    alternatingEval g n (fun t ↦ u (f t)) J = u (alternatingEval g n f J) := by
  induction n generalizing J with
  | zero => by_cases e : J = ∅ <;> simp [e]
  | succ n ih =>
    rw [alternatingEval_succ, alternatingEval_succ, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [ih, map_zsmul_unit]

variable (R : Type*) [CommRing R] [Module R M]

theorem alternatingEval_mem (f : (Fin n → G) → M) :
    alternatingEval g n f ∈ koszulCochains R ι M n := by
  rw [mem_koszulCochains]
  induction n with
  | zero =>
    intro J h
    simp [show J ≠ ∅ by simpa using h]
  | succ n ih =>
    intro J h
    rw [alternatingEval_succ]
    apply sum_eq_zero
    intro i hi
    have hj : (J.erase i).card ≠ n := by
      rw [card_erase_of_mem hi]
      have := card_pos.mpr ⟨i, hi⟩
      omega
    rw [ih _ _ hj, smul_zero]

/-- Alternating evaluation as a linear map to the Koszul cochains. -/
def alternatingEvalLinear (n : ℕ) :
    ((Fin n → G) → M) →ₗ[R] koszulCochains R ι M n where
  toFun f := ⟨alternatingEval g n f, alternatingEval_mem g R f⟩
  map_add' f h := Subtype.ext (funext (alternatingEval_add g f h))
  map_smul' r f := Subtype.ext (funext (alternatingEval_map g (LinearMap.lsmul R M r) f))

theorem alternatingEvalLinear_apply (f : (Fin n → G) → M) :
    (alternatingEvalLinear g R n f).val = alternatingEval g n f := by
  rfl

end TauCeti
