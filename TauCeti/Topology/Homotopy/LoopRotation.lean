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
`f : ℝ → X`. Rotating it by an angle `θ` gives the loop `t ↦ f (t + θ)`, and the loops
`t ↦ f (t + s θ)`, `s ∈ [0, 1]`, form a free homotopy between the two.

## Main definitions

* `TauCeti.rotationHomotopy`: the free homotopy of loops from a loop to the rotated loop.

## Main results

* `TauCeti.exists_continuous_periodic_extension`: a continuous family of loops on `I` extends to a
  continuous family of `1`-periodic curves.
* `Function.Periodic.eq_of_forall_unitInterval`: a `1`-periodic curve is determined by its values
  on `I`.
-/

public section

open Function Set ContinuousMap
open scoped unitInterval

/-- Two `1`-periodic functions on `ℝ` which agree on `[0, 1]` are equal. -/
theorem Function.Periodic.eq_of_forall_unitInterval {X : Type*} {f g : ℝ → X} (hf : Periodic f 1)
    (hg : Periodic g 1) (h : ∀ t : I, f t = g t) : f = g :=
  hf.eq_of_eqOn_Ico hg one_pos 0 fun t ht ↦ h ⟨t, ht.1, by linarith [ht.2]⟩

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

/-- **The rotation of a loop as a free homotopy of loops.** For a continuous `1`-periodic curve `f`,
the free homotopy from the loop `t ↦ f t` to the loop `t ↦ f (t + θ)` which at the time `s` is the
loop `t ↦ f (t + s θ)`. The loops are given as paths `γ` and `γ'` with these values, so that the
homotopy can be used between loops whose base points are not `f 0` and `f θ` by definition. -/
def rotationHomotopy {f : ℝ → X} (hf : Continuous f) (hp : Periodic f 1) (θ : ℝ) {γ : Path x x}
    {γ' : Path y y} (hγ : ∀ t : I, γ t = f t) (hγ' : ∀ t : I, γ' t = f (t + θ)) :
    HomotopyWith γ.toContinuousMap γ'.toContinuousMap fun g ↦ g 0 = g 1 where
  toFun p := f (p.2 + p.1 * θ)
  continuous_toFun := by fun_prop
  map_zero_left t := by simp [hγ]
  map_one_left t := by simp [hγ']
  prop' s := by simpa [add_comm] using (hp (s * θ)).symm

@[simp]
theorem rotationHomotopy_apply {f : ℝ → X} (hf : Continuous f) (hp : Periodic f 1) (θ : ℝ)
    {γ : Path x x} {γ' : Path y y} (hγ : ∀ t : I, γ t = f t) (hγ' : ∀ t : I, γ' t = f (t + θ))
    (p : I × I) : rotationHomotopy hf hp θ hγ hγ' p = f (p.2 + p.1 * θ) :=
  (rfl)

end TauCeti
