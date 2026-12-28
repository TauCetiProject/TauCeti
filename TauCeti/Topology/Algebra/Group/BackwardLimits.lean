/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Topology.Neighborhoods

/-!
# Limits along backward conjugation orbits

For an element `s` of a group and a function `f` into a topological space,
`backwardLimits s f` records where the values of `f` on `s⁻ⁿ x sⁿ` converge.
This condition needs no topology on the group. It lets us compare the
convergence sets of different functions on the same orbits.
-/

public section

open Filter Topology

namespace TauCeti

variable {G K : Type*} [Group G] [TopologicalSpace K] {s x : G} {f : G → K}

/-- The points where `f` converges along the backward conjugation orbit of `s`. -/
def backwardLimits (s : G) (f : G → K) : Set G :=
  {x | ∃ a, Tendsto (fun n : ℕ ↦ f ((s ^ n)⁻¹ * x * s ^ n)) atTop (𝓝 a)}

theorem backwardLimits_def (s : G) (f : G → K) :
    backwardLimits s f =
      {x | ∃ a, Tendsto (fun n : ℕ ↦ f ((s ^ n)⁻¹ * x * s ^ n)) atTop (𝓝 a)} := (rfl)

theorem mem_backwardLimits_iff :
    x ∈ backwardLimits s f ↔
      ∃ a, Tendsto (fun n : ℕ ↦ f ((s ^ n)⁻¹ * x * s ^ n)) atTop (𝓝 a) := Iff.rfl

@[simp] theorem one_mem_backwardLimits (s : G) (f : G → K) : 1 ∈ backwardLimits s f := by
  refine mem_backwardLimits_iff.mpr ⟨f 1, ?_⟩
  simp only [mul_one, inv_mul_cancel]
  exact tendsto_const_nhds

end TauCeti
