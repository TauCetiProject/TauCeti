/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Path
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Algebra.Order.ToIntervalMod

/-!
# Rotations of loops as free homotopies

A loop in a space `X`, given on the unit interval `I`, is the restriction of a `1`-periodic curve
`f : ℝ → X`. A continuous family of `1`-periodic curves `P s`, `s ∈ [0, 1]`, is a free homotopy
between the loops of `P 0` and `P 1` (`TauCeti.loopHomotopyOfPeriodic`). Rotating a loop by an
angle `θ` gives the loop `t ↦ f (t + θ)`, and the loops `t ↦ f (t + s θ)`, `s ∈ [0, 1]`, form such
a free homotopy between the two.

## Main definitions

* `TauCeti.loopHomotopyOfPeriodic`: the free homotopy of loops given by a continuous family of
  `1`-periodic curves.
* `TauCeti.rotationHomotopy`: the free homotopy of loops from a loop to the rotated loop.

## Main results

* `TauCeti.exists_continuous_periodic_extension`: a continuous family of loops on `I` extends to a
  continuous family of `1`-periodic curves.
* `TauCeti.continuous_loopHomotopyOfPeriodic`: the free homotopies of a continuous family of
  families of `1`-periodic curves depend continuously on the parameter.
-/

public section

open Function Set ContinuousMap
open scoped unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- A continuous family of loops, as functions on `I` with equal values at `0` and `1`, extends to a
continuous family of `1`-periodic curves. -/
theorem exists_continuous_periodic_extension {Y : Type*} [TopologicalSpace Y] {g : Y × I → X}
    (hg : Continuous g) (h : ∀ y, g (y, 0) = g (y, 1)) :
    ∃ P : Y → ℝ → X, (Continuous fun q : Y × ℝ ↦ P q.1 q.2) ∧ (∀ y, Periodic (P y) 1) ∧
      ∀ y (t : I), g (y, t) = P y t := by
  refine ⟨fun y t ↦ g (y, projIcc 0 1 zero_le_one (Int.fract t)), ?_, fun y t ↦ by simp,
    fun y t ↦ ?_⟩
  · exact ContinuousOn.comp_fract' (f := fun y (t : ℝ) ↦ g (y, projIcc 0 1 zero_le_one t))
      (hg.comp (f := fun q : Y × ℝ ↦ (q.1, projIcc 0 1 zero_le_one q.2))
        (by fun_prop)).continuousOn fun y ↦ by simpa using h y
  · rcases t.property.2.lt_or_eq with ht | ht
    · simp only [Int.fract_eq_self.2 ⟨t.property.1, ht⟩, projIcc_val]
    · simp [show t = 1 from Subtype.ext ht, h]

variable {x y : X}

/-- **A continuous family of periodic curves as a free homotopy of loops.** For a family `P s`,
`s ∈ [0, 1]`, of `1`-periodic curves, continuous in `(s, t)`, the free homotopy of loops which at
the time `s` is the loop `t ↦ P s t`. The loops at the ends are given as paths `γ` and `γ'` with
the values of `P 0` and `P 1`, so that the homotopy can be used between loops whose base points are
not `P 0 0` and `P 1 0` by definition. -/
def loopHomotopyOfPeriodic {P : I → ℝ → X} (hP : Continuous fun q : I × ℝ ↦ P q.1 q.2)
    (hp : ∀ s, Periodic (P s) 1) {γ : Path x x} {γ' : Path y y} (hγ : ∀ t : I, γ t = P 0 t)
    (hγ' : ∀ t : I, γ' t = P 1 t) :
    HomotopyWith γ.toContinuousMap γ'.toContinuousMap fun g ↦ g 0 = g 1 where
  toFun q := P q.1 q.2
  continuous_toFun := hP.comp (f := fun q : I × I ↦ (q.1, (q.2 : ℝ))) (by fun_prop)
  map_zero_left t := by simp [hγ]
  map_one_left t := by simp [hγ']
  prop' s := by simpa using (hp s 0).symm

@[simp]
theorem loopHomotopyOfPeriodic_apply {P : I → ℝ → X} (hP : Continuous fun q : I × ℝ ↦ P q.1 q.2)
    (hp : ∀ s, Periodic (P s) 1) {γ : Path x x} {γ' : Path y y} (hγ : ∀ t : I, γ t = P 0 t)
    (hγ' : ∀ t : I, γ' t = P 1 t) (q : I × I) :
    loopHomotopyOfPeriodic hP hp hγ hγ' q = P q.1 q.2 :=
  (rfl)

/-- The free homotopies of loops given by a family `P μ` of continuous families of `1`-periodic
curves, jointly continuous in the parameter `μ`, depend continuously on `μ`. -/
theorem continuous_loopHomotopyOfPeriodic {Y : Type*} [TopologicalSpace Y] {P : Y → I → ℝ → X}
    (hP : Continuous fun q : Y × I × ℝ ↦ P q.1 q.2.1 q.2.2) (hp : ∀ μ s, Periodic (P μ s) 1)
    {γ : Y → Path x x} {γ' : Y → Path y y} (hγ : ∀ μ (t : I), γ μ t = P μ 0 t)
    (hγ' : ∀ μ (t : I), γ' μ t = P μ 1 t) :
    Continuous fun q : Y × I × I ↦
      loopHomotopyOfPeriodic (hP.comp (Continuous.prodMk_right q.1)) (hp q.1) (hγ q.1) (hγ' q.1)
        q.2 :=
  hP.comp (f := fun q : Y × I × I ↦ (q.1, q.2.1, (q.2.2 : ℝ))) (by fun_prop)

/-- **The rotation of a loop as a free homotopy of loops.** For a continuous `1`-periodic curve `f`,
the free homotopy from the loop `t ↦ f t` to the loop `t ↦ f (t + θ)` which at the time `s` is the
loop `t ↦ f (t + s θ)`. The loops are given as paths `γ` and `γ'` with these values, so that the
homotopy can be used between loops whose base points are not `f 0` and `f θ` by definition. -/
def rotationHomotopy {f : ℝ → X} (hf : Continuous f) (hp : Periodic f 1) (θ : ℝ) {γ : Path x x}
    {γ' : Path y y} (hγ : ∀ t : I, γ t = f t) (hγ' : ∀ t : I, γ' t = f (t + θ)) :
    HomotopyWith γ.toContinuousMap γ'.toContinuousMap fun g ↦ g 0 = g 1 :=
  loopHomotopyOfPeriodic (P := fun s t ↦ f (t + s * θ)) (by fun_prop)
    (fun s ↦ hp.add_const _) (fun t ↦ by simp [hγ]) fun t ↦ by simp [hγ']

@[simp]
theorem rotationHomotopy_apply {f : ℝ → X} (hf : Continuous f) (hp : Periodic f 1) (θ : ℝ)
    {γ : Path x x} {γ' : Path y y} (hγ : ∀ t : I, γ t = f t) (hγ' : ∀ t : I, γ' t = f (t + θ))
    (p : I × I) : rotationHomotopy hf hp θ hγ hγ' p = f (p.2 + p.1 * θ) :=
  (rfl)

end TauCeti
