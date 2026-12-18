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
The automorphism scales displacements in these coordinates by nonzero
factors. We define the displacement coordinates and the coordinates for
the inverse automorphism. The formula for iterates gives the powers of
the scales. Each identity neighborhood contains a coordinate ball.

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
  isEmbedding : Topology.IsEmbedding ρ
  /-- Real linear coordinates on the representation algebra. -/
  e : E ≃L[ℝ] (ι → ℝ)
  /-- The scale of each coordinate. -/
  scale : ι → ℝ
  /-- Each scale is nonzero. -/
  scale_ne_zero : ∀ i, scale i ≠ 0
  /-- Fix the scale on coordinates that vanish on every displacement. -/
  scale_eq_one : ∀ i, (∀ g : G, e (ρ g - 1) i = 0) → scale i = 1
  /-- The displacement coordinates diagonalize the automorphism. -/
  diagonal : ∀ (g : G) (i : ι), e (ρ (D g) - 1) i = scale i * e (ρ g - 1) i

namespace SplitCoordinates

/-- The representation and coordinates determine all scales, including unused ones. -/
@[ext] theorem ext {C B : SplitCoordinates D E ι} (hρ : C.ρ = B.ρ) (he : C.e = B.e) :
    C = B := by
  obtain ⟨ρ, _, e, s, _, hz, hd⟩ := C
  obtain ⟨σ, _, f, t, _, hu, hf⟩ := B
  dsimp only at hρ he
  subst σ
  subst f
  have h : s = t := by
    funext i
    by_cases h0 : ∀ g : G, e (ρ g - 1) i = 0
    · exact (hz i h0).trans (hu i h0).symm
    push Not at h0
    obtain ⟨g, hg⟩ := h0
    exact mul_right_cancel₀ hg ((hd g i).symm.trans (hf g i))
  subst t
  rfl

variable (C : SplitCoordinates D E ι)

/-- The coordinate vector of the displacement `ρ g - 1` from the identity. -/
noncomputable def coord (g : G) : ι → ℝ := C.e (C.ρ g - 1)

theorem coord_apply (g : G) : C.coord g = C.e (C.ρ g - 1) := (rfl)

@[simp] theorem coord_one : C.coord 1 = 0 := by simp [coord]

theorem isEmbedding_coord : Topology.IsEmbedding C.coord := by
  exact C.e.toHomeomorph.isEmbedding.comp
    ((Homeomorph.subRight (1 : E)).isEmbedding.comp C.isEmbedding)

theorem continuous_coord : Continuous C.coord := C.isEmbedding_coord.continuous

/-- Split coordinates for the inverse automorphism have reciprocal scales. -/
noncomputable def symm : SplitCoordinates D.symm E ι where
  ρ := C.ρ
  isEmbedding := C.isEmbedding
  e := C.e
  scale i := (C.scale i)⁻¹
  scale_ne_zero i := inv_ne_zero (C.scale_ne_zero i)
  scale_eq_one i h := by rw [C.scale_eq_one i h, inv_one]
  diagonal g i := by
    have h := C.diagonal (D.symm g) i
    rw [D.apply_symm_apply] at h
    rw [h, inv_mul_cancel_left₀ (C.scale_ne_zero i)]

@[simp] theorem symm_ρ : C.symm.ρ = C.ρ := (rfl)

@[simp] theorem symm_e : C.symm.e = C.e := (rfl)

@[simp] theorem symm_scale (i : ι) : C.symm.scale i = (C.scale i)⁻¹ := (rfl)

@[simp] theorem symm_coord : C.symm.coord = C.coord := by
  funext g
  rw [coord_apply, coord_apply, symm_e, symm_ρ]

@[simp] theorem coord_map (g : G) (i : ι) :
    C.coord (D g) i = C.scale i * C.coord g i := C.diagonal g i

@[simp] theorem coord_iterate (n : ℕ) (g : G) (i : ι) :
    C.coord (D^[n] g) i = C.scale i ^ n * C.coord g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', C.coord_map, ih, pow_succ', mul_assoc]

/-- A small coordinate ball lies in any prescribed identity neighborhood. -/
theorem exists_coord_ball {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : G, ‖C.coord g‖ < δ → g ∈ U := by
  rw [C.isEmbedding_coord.isInducing.nhds_eq_comap, C.coord_one] at hU
  obtain ⟨s, hs, h⟩ := mem_comap.mp hU
  obtain ⟨δ, hδ, ht⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨δ, hδ, fun g hg ↦ h (ht (by simpa using hg))⟩

end SplitCoordinates

end TauCeti
