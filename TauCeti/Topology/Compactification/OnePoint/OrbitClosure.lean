/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Orbit closures of subgroups of `PSL(2, ℂ)` on the Riemann sphere

This file introduces the closure of the boundary orbit of a point under a subgroup
`Γ ≤ PSL(2, ℂ)`, together with its first order-theoretic properties. It is a minimal,
self-contained prerequisite for a limit-set interface; the full Kleinian limit set additionally
requires the compactification of `ℍ³`, boundary identification, and invariance under the action.

## Main results

* `OnePoint.orbitClosure`: the closure of the orbit `Γ • x` on `OnePoint ℂ`.
* `OnePoint.isClosed_orbitClosure` and `OnePoint.subset_orbitClosure`: closedness and containment
  of the orbit.
* `OnePoint.orbitClosure_nonempty`: nonemptiness of the closure.
* `OnePoint.orbitClosure_mono`: monotonicity in the subgroup.
* `OnePoint.orbitClosure_bot` and `OnePoint.orbitClosure_top`: the trivial subgroup gives `{x}`,
  the whole group gives the whole sphere.
-/

public section

noncomputable section

open Set
open scoped MatrixGroups

namespace OnePoint

variable {Γ Δ : Subgroup PSL(2, ℂ)} {x : OnePoint ℂ}

/-- The closure of the orbit of `x` under a subgroup `Γ ≤ PSL(2, ℂ)` on the Riemann sphere. -/
def orbitClosure (Γ : Subgroup PSL(2, ℂ)) (x : OnePoint ℂ) : Set (OnePoint ℂ) :=
  closure {y | ∃ γ : Γ, (γ : PSL(2, ℂ)) • x = y}

/-- The orbit closure is closed. -/
theorem isClosed_orbitClosure (Γ : Subgroup PSL(2, ℂ)) (x : OnePoint ℂ) :
    IsClosed (orbitClosure Γ x) :=
  isClosed_closure

/-- The orbit of `x` is contained in its closure. -/
theorem subset_orbitClosure (Γ : Subgroup PSL(2, ℂ)) (x : OnePoint ℂ) :
    {y | ∃ γ : Γ, (γ : PSL(2, ℂ)) • x = y} ⊆ orbitClosure Γ x :=
  subset_closure

/-- The orbit closure of a point is nonempty. -/
theorem orbitClosure_nonempty (Γ : Subgroup PSL(2, ℂ)) (x : OnePoint ℂ) :
    (orbitClosure Γ x).Nonempty :=
  ⟨x, subset_closure ⟨1, one_smul (PSL(2, ℂ)) x⟩⟩

/-- Orbit closures are monotone in the subgroup. -/
theorem orbitClosure_mono (h : Γ ≤ Δ) (x : OnePoint ℂ) :
    orbitClosure Γ x ⊆ orbitClosure Δ x := by
  refine closure_mono ?_
  rintro y ⟨γ, rfl⟩
  exact ⟨Subgroup.inclusion h γ, rfl⟩

/-- The orbit closure under the trivial subgroup is the singleton of the point. -/
theorem orbitClosure_bot (x : OnePoint ℂ) :
    orbitClosure (⊥ : Subgroup PSL(2, ℂ)) x = {x} := by
  ext y
  constructor
  · intro hy
    have hsub : {z | ∃ γ : (⊥ : Subgroup PSL(2, ℂ)), (γ : PSL(2, ℂ)) • x = z} ⊆ {x} := by
      rintro z ⟨γ, rfl⟩
      have hγ : (γ : PSL(2, ℂ)) = 1 := by
        simpa using
          (Subgroup.mem_bot.mp (show (γ : PSL(2, ℂ)) ∈ (⊥ : Subgroup PSL(2, ℂ)) from γ.property))
      simp [hγ]
    exact closure_minimal hsub isClosed_singleton hy
  · intro hy
    rw [mem_singleton_iff] at hy
    rw [hy]
    exact subset_closure ⟨1, one_smul (PSL(2, ℂ)) x⟩

/-- The orbit closure under the whole group is the whole Riemann sphere. -/
theorem orbitClosure_top (x : OnePoint ℂ) :
    orbitClosure (⊤ : Subgroup PSL(2, ℂ)) x = univ := by
  ext y
  simp only [mem_univ, iff_true]
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (PSL(2, ℂ)) x y
  exact subset_closure ⟨⟨g, Subgroup.mem_top g⟩, hg⟩

end OnePoint

end

end
