/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarTwist

/-!
# Continuous twists of matrix representations

Let `R` be a commutative topological ring. A character that twists a continuous representation
`ρ : G → GL n R` to a continuous representation is continuous. So two continuous representations
have the same projectivization exactly when they are twists of each other by a continuous character.

## Main results

* `MonoidHom.continuous_of_scalarTwist`: a character that twists a continuous representation to a
  continuous representation is continuous.
* `ContinuousMonoidHom.projGenLinGroupMk_comp_eq_iff`: two continuous representations have the same
  projectivization exactly when they are twists of each other by a continuous character.
-/

public section

open Matrix

variable {G R n : Type*} [Monoid G] [TopologicalSpace G] [CommRing R] [TopologicalSpace R]
  [IsTopologicalSemiring R] [Fintype n] [DecidableEq n]

/-- **A character that twists a continuous representation to a continuous representation is
continuous**, in positive dimension. -/
theorem MonoidHom.continuous_of_scalarTwist [Nonempty n] {η : G →* Rˣ} {ρ : G →* GL n R}
    (hρ : Continuous ρ) (h : Continuous (η.scalarTwist ρ)) : Continuous η := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have hs : Continuous fun g ↦ GeneralLinearGroup.scalar n (η g) :=
    (h.mul hρ.inv).congr fun g ↦ by simp
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact ((Units.continuous_val.comp hs).matrix_elem i i).congr fun g ↦ by simp
  · exact ((Units.continuous_val.comp hs.inv).matrix_elem i i).congr fun g ↦ by
      simp [← map_inv]

/-- **Two continuous representations have the same projectivization exactly when they are twists of
each other** by a continuous character. -/
theorem ContinuousMonoidHom.projGenLinGroupMk_comp_eq_iff {ρ ρ' : G →ₜ* GL n R} :
    Matrix.ProjGenLinGroup.mk.comp (ρ : G →* GL n R) =
        Matrix.ProjGenLinGroup.mk.comp (ρ' : G →* GL n R) ↔
      ∃ χ : G →ₜ* Rˣ, (χ : G →* Rˣ).scalarTwist (ρ : G →* GL n R) = ρ' := by
  rw [MonoidHom.projGenLinGroupMk_comp_eq_iff]
  refine ⟨fun ⟨η, hη⟩ ↦ ?_, fun ⟨χ, hχ⟩ ↦ ⟨χ, hχ⟩⟩
  cases isEmpty_or_nonempty n
  · exact ⟨1, MonoidHom.ext fun _ ↦ Units.ext (Subsingleton.elim _ _)⟩
  · exact ⟨⟨η, MonoidHom.continuous_of_scalarTwist (map_continuous ρ)
      (hη ▸ map_continuous ρ')⟩, hη⟩
