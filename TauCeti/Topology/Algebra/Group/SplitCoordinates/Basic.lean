/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Real split coordinates for an automorphism of a linear group

Embed the group in a normed algebra with finitely many real coordinates.
The automorphism scales displacements in these coordinates by positive
factors. The coordinates give both an intrinsic topology and quantitative
control on the change under multiplication.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §9.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [NormedRing E] [NormedAlgebra ℝ E]
  [Fintype ι] {D : G ≃ₜ* G}

/-- A group embedding with diagonal displacement coordinates. -/
structure SplitCoordinates (D : G ≃ₜ* G) (E ι : Type*) [NormedRing E] [NormedAlgebra ℝ E]
    [Fintype ι] where
  /-- The faithful representation. -/
  ρ : G →* E
  /-- The representation induces the topology on the group. -/
  embedding : Topology.IsEmbedding ρ
  /-- Real linear coordinates on the representation algebra. -/
  e : E ≃L[ℝ] (ι → ℝ)
  /-- The scale of each coordinate. -/
  scale : ι → ℝ
  /-- Each scale is positive. -/
  scale_pos : ∀ i, 0 < scale i
  /-- A coordinate that vanishes on all displacements has scale one. -/
  scale_eq_one : ∀ i, (∀ g, e (ρ g - 1) i = 0) → scale i = 1
  /-- The displacement coordinates diagonalize the automorphism. -/
  diagonal : ∀ (g : G) (i : ι), e (ρ (D g) - 1) i = scale i * e (ρ g - 1) i

namespace SplitCoordinates

variable (C : SplitCoordinates D E ι)

/-- The coordinate vector of the displacement `ρ g - 1` from the identity. -/
noncomputable def coord (g : G) : ι → ℝ := C.e (C.ρ g - 1)

theorem coord_apply (g : G) : C.coord g = C.e (C.ρ g - 1) := (rfl)

@[simp] theorem coord_one : C.coord 1 = 0 := by simp [coord]

theorem isEmbedding_coord : Topology.IsEmbedding C.coord := by
  exact C.e.toHomeomorph.isEmbedding.comp
    ((Homeomorph.subRight (1 : E)).isEmbedding.comp C.embedding)

theorem continuous_coord : Continuous C.coord := C.isEmbedding_coord.continuous

/-- Split coordinates for the inverse automorphism have reciprocal scales. -/
noncomputable def symm : SplitCoordinates D.symm E ι where
  ρ := C.ρ
  embedding := C.embedding
  e := C.e
  scale i := (C.scale i)⁻¹
  scale_pos i := inv_pos.mpr (C.scale_pos i)
  scale_eq_one i h := by rw [C.scale_eq_one i h, inv_one]
  diagonal g i := by
    have h := C.diagonal (D.symm g) i
    rw [D.apply_symm_apply] at h
    rw [h, inv_mul_cancel_left₀ (C.scale_pos i).ne']

@[simp] theorem symm_ρ : C.symm.ρ = C.ρ := (rfl)

@[simp] theorem symm_e : C.symm.e = C.e := (rfl)

@[simp] theorem symm_scale (i : ι) : C.symm.scale i = (C.scale i)⁻¹ := (rfl)

@[simp] theorem symm_coord : C.symm.coord = C.coord := by
  funext g
  rw [coord_apply, coord_apply, symm_e, symm_ρ]

theorem coord_iterate (n : ℕ) (g : G) (i : ι) :
    C.coord (D^[n] g) i = C.scale i ^ n * C.coord g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    exact C.diagonal _ _

/-- A small coordinate ball lies in any prescribed identity neighborhood. -/
theorem exists_coord_ball {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : G, ‖C.coord g‖ < δ → g ∈ U := by
  rw [C.isEmbedding_coord.isInducing.nhds_eq_comap, C.coord_one] at hU
  obtain ⟨s, hs, h⟩ := mem_comap.mp hU
  obtain ⟨δ, hδ, ht⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨δ, hδ, fun g hg ↦ h (ht (by simpa using hg))⟩

end SplitCoordinates

end TauCeti
