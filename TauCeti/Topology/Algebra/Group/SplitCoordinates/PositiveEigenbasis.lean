/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Contracting
import TauCeti.LinearAlgebra.Basis.Diagonal

/-!
# Split coordinates for a diagonal conjugation action

The positive eigenbasis determines coordinates on group displacements. Coordinates
with scale at least one vanish on the contracting subgroup.

## References

These coordinates prepare the entropy argument of G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous
spaces*, Invent. Math. 116 (1994), Lemma 9.2 and Proposition 9.3, pp. 381–383.
-/

public section

open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)
open TauCeti TauCeti.ContinuousAut

namespace Module.End.PositiveEigenbasis

section

variable {E G ι : Type*} [Ring E] [Algebra ℝ E] [Group G] {ρ : G →* Eˣ} {s : G}
  (A : PositiveEigenbasis (Units.conjLinear ℝ (ρ s)) ι)

/-- Conjugation by the inverse element has reciprocal scales. -/
noncomputable def inv :
    PositiveEigenbasis (Units.conjLinear ℝ (ρ s⁻¹)) ι :=
  A.ofMulEqOne (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one])

@[simp] theorem inv_b : A.inv.b = A.b := by simp only [inv, ofMulEqOne_b]

@[simp] theorem inv_eigenvalue (i : ι) : A.inv.eigenvalue i = (A.eigenvalue i)⁻¹ := by
  simp only [inv, ofMulEqOne_eigenvalue]

end

variable {E G ι : Type*} [NormedRing E] [NormedAlgebra ℝ E]
  [Group G] [TopologicalSpace G] {ρ : G →* Eˣ} {s : G}
  (A : PositiveEigenbasis (Units.conjLinear ℝ (ρ s)) ι)

section

variable [Fintype ι] [SeparatelyContinuousMul G]

open Classical in
/-- A diagonal adjoint action gives `SplitCoordinates`. Each scale is the corresponding
eigenvalue of `A`, except at coordinates that vanish on every displacement `ρ g - 1`.
At these coordinates the scale is one, as required by `SplitCoordinates.scale_eq_one`. -/
noncomputable def splitCoordinates (hρ : Topology.IsEmbedding ρ) :
    SplitCoordinates (conj s) E ι where
  ρ := (Units.coeHom E).comp ρ
  isEmbedding := by
    have := A.b.finiteDimensional_of_finite
    have := FiniteDimensional.completeSpace ℝ E
    exact Units.isOpenEmbedding_val.isEmbedding.comp hρ
  e := A.b.equivFunL
  scale i := if ∀ g, A.b.equivFun ((ρ g : E) - 1) i = 0 then 1 else A.eigenvalue i
  scale_ne_zero i := by
    split
    · exact one_ne_zero
    · exact (A.eigenvalue_pos i).ne'
  scale_eq_one i h := ite_eq_left h
  diagonal g i := by
    split
    · next hz =>
      rw [one_mul]
      exact (hz _).trans (hz g).symm
    · simp only [Module.Basis.equivFunL_apply, MonoidHom.comp_apply, Units.coeHom_apply]
      rw [← A.b.repr_apply_eq_mul_of_apply_eq_smul A.b A.apply_basis,
        map_sub (Units.conjLinear ℝ (ρ s))]
      simp [conj_apply, Units.conjLinear_apply, mul_assoc]

@[simp] theorem splitCoordinates_ρ (hρ : Topology.IsEmbedding ρ) :
    (A.splitCoordinates hρ).ρ = (Units.coeHom E).comp ρ := (rfl)

@[simp] theorem splitCoordinates_e (hρ : Topology.IsEmbedding ρ) :
    (A.splitCoordinates hρ).e = A.b.equivFunL := (rfl)

@[simp] theorem splitCoordinates_coord (hρ : Topology.IsEmbedding ρ) (g : G) :
    (A.splitCoordinates hρ).coord g = A.b.equivFun ((ρ g : E) - 1) := by
  rw [SplitCoordinates.coord_apply, splitCoordinates_e, splitCoordinates_ρ,
    MonoidHom.comp_apply, Units.coeHom_apply]
  funext i
  rw [Module.Basis.equivFunL_apply, Module.Basis.equivFun_apply]

open Classical in
theorem splitCoordinates_scale (hρ : Topology.IsEmbedding ρ) (i : ι) :
    (A.splitCoordinates hρ).scale i =
      if ∀ g, A.b.equivFun ((ρ g : E) - 1) i = 0 then 1 else A.eigenvalue i :=
  (rfl)

theorem splitCoordinates_scale_pos (hρ : Topology.IsEmbedding ρ) (i : ι) :
    0 < (A.splitCoordinates hρ).scale i := by
  rw [splitCoordinates_scale]
  split
  · exact zero_lt_one
  · exact A.eigenvalue_pos i

end

variable [Finite ι] [IsTopologicalGroup G]

/-- Read the contraction condition directly from the displacement coordinates. -/
theorem mem_contractingSubgroup_iff (hρ : Topology.IsEmbedding ρ) (g : G) :
    g ∈ contractingSubgroup (conj s) ↔
      ∀ i, 1 ≤ A.eigenvalue i → A.b.equivFun ((ρ g : E) - 1) i = 0 := by
  let := Fintype.ofFinite ι
  rw [mem_contractingSubgroup,
    (A.splitCoordinates hρ).tendsto_iterate_nhds_one_iff_coord_eq_zero, splitCoordinates_coord]
  refine forall_congr' fun i ↦ ?_
  rw [abs_of_pos (A.splitCoordinates_scale_pos hρ i), splitCoordinates_scale]
  split
  · next hz => simp [hz g]
  · rfl

end Module.End.PositiveEigenbasis
