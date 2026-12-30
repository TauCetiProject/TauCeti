/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.DirectedInverseSystem
import TauCeti.Data.Nat.Recursion

/-!
# Composites of a sequence of continuous linear maps

A sequence of continuous linear maps `f n : F n →L[R] F (n + 1)` generates, for `i ≤ j`, the
composite `ContinuousLinearMap.natLERec f i j h : F i →L[R] F j` of the maps `f k` for
`i ≤ k < j`. These composites form a directed system
(`ContinuousLinearMap.natLERec.directedSystem`). A family of maps out of the `F n` compatible with
the adjacent maps is compatible with all the composites (`ContinuousLinearMap.apply_natLERec_eq`),
the composites of injective maps are injective, and the composites of maps that do not increase
norms do not increase norms.

This is the continuous linear version of Mathlib's `FirstOrder.Language.DirectedSystem.natLERec`
and of `StarAlgHom.natLERec`, whose construction through `Nat.leRecOn` it follows.
-/

public section

namespace ContinuousLinearMap

section NatLERec

variable {R : Type*} [Semiring R] {F : ℕ → Type*} [∀ n, TopologicalSpace (F n)]
  [∀ n, AddCommMonoid (F n)] [∀ n, Module R (F n)] (f : ∀ n, F n →L[R] F (n + 1))

/-- For a sequence of continuous linear maps `f n : F n →L[R] F (n + 1)` and `i ≤ j`, the
composite `F i →L[R] F j` of the maps `f k` for `i ≤ k < j`. -/
noncomputable def natLERec (i j : ℕ) (h : i ≤ j) : F i →L[R] F j :=
  Nat.leRecOn h (fun {k} g ↦ (f k).comp g) (ContinuousLinearMap.id R _)

/-- The composite from a stage to itself is the identity. -/
@[simp]
theorem natLERec_self (i : ℕ) (h : i ≤ i) : natLERec f i i h = ContinuousLinearMap.id R _ :=
  Nat.leRecOn_self _

/-- The composite to the stage after `k` is `f k` after the composite to `k`. -/
theorem natLERec_succ {i k : ℕ} (h : i ≤ k) (h' : i ≤ k + 1) :
    natLERec f i (k + 1) h' = (f k).comp (natLERec f i k h) :=
  Nat.leRecOn_succ h _

/-- The composite from a stage to the next one is the map `f` at that stage. -/
@[simp]
theorem natLERec_self_succ (n : ℕ) (h : n ≤ n + 1) : natLERec f n (n + 1) h = f n := by
  rw [natLERec_succ f le_rfl, natLERec_self, ContinuousLinearMap.comp_id]

/-- As a function, the composite is the recursion `Nat.leRecOn` along the maps `f k`. -/
theorem coe_natLERec {i j : ℕ} (h : i ≤ j) :
    ⇑(natLERec f i j h) = Nat.leRecOn h (fun {k} ↦ f k) := by
  induction j, h using Nat.le_induction with
  | base => funext x; rw [natLERec_self, Nat.leRecOn_self, ContinuousLinearMap.id_apply]
  | succ j hij ih =>
    funext x
    rw [natLERec_succ f hij, Nat.leRecOn_succ hij, ContinuousLinearMap.comp_apply, ih]

/-- Applying two successive composites is applying the composite across the combined stages. -/
@[simp↓]
theorem natLERec_natLERec {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : F i) :
    natLERec f j k hjk (natLERec f i j hij x) = natLERec f i k (hij.trans hjk) x := by
  simp only [coe_natLERec]
  exact (Nat.leRecOn_trans hij hjk x).symm

/-- The composites compose. -/
@[simp↓]
theorem natLERec_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (natLERec f j k hjk).comp (natLERec f i j hij) = natLERec f i k (hij.trans hjk) :=
  ContinuousLinearMap.ext (natLERec_natLERec f hij hjk)

/-- The composites of a sequence of continuous linear maps form a directed system. -/
instance natLERec.directedSystem : DirectedSystem F fun i j h ↦ natLERec f i j h where
  map_self i x := by rw [natLERec_self, ContinuousLinearMap.id_apply]
  map_map k j i hij hjk x := natLERec_natLERec f hij hjk x

/-- A family of maps out of the stages that is compatible with the adjacent maps `f n` is
compatible with all the composites. -/
theorem apply_natLERec_eq {Y : Sort*} (g : ∀ n, F n → Y) (hg : ∀ n x, g (n + 1) (f n x) = g n x)
    {i j : ℕ} (h : i ≤ j) (x : F i) : g j (natLERec f i j h x) = g i x := by
  rw [coe_natLERec]
  exact Nat.apply_leRecOn_eq g hg h x

variable {f} in
/-- The composites of injective continuous linear maps are injective. -/
theorem natLERec_injective (hf : ∀ n, Function.Injective (f n)) {i j : ℕ} (h : i ≤ j) :
    Function.Injective (natLERec f i j h) := by
  rw [coe_natLERec]
  exact Nat.leRecOn_injective h _ hf

end NatLERec

variable {R : Type*} [Semiring R] {F : ℕ → Type*} [∀ n, SeminormedAddCommGroup (F n)]
  [∀ n, Module R (F n)] {f : ∀ n, F n →L[R] F (n + 1)}

/-- The composites of continuous linear maps that do not increase norms do not increase norms. -/
theorem norm_natLERec_apply_le (hf : ∀ n x, ‖f n x‖ ≤ ‖x‖) {i j : ℕ} (h : i ≤ j) (x : F i) :
    ‖natLERec f i j h x‖ ≤ ‖x‖ := by
  induction j, h using Nat.le_induction with
  | base => rw [natLERec_self, ContinuousLinearMap.id_apply]
  | succ j hij ih =>
    rw [natLERec_succ f hij, ContinuousLinearMap.comp_apply]
    exact (hf j _).trans ih

end ContinuousLinearMap
