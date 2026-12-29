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

open ContinuousMulEquiv (contractingSubgroup)
open TauCeti TauCeti.ContinuousAut

namespace Module.End.PositiveEigenbasis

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
  scale_eq_one i h := ite_eq_left (by
    simpa only [Module.Basis.equivFunL_apply, Module.Basis.equivFun_apply,
      MonoidHom.comp_apply, Units.coeHom_apply] using h)
  diagonal g i := by
    simp only [Module.Basis.equivFunL_apply, MonoidHom.comp_apply, Units.coeHom_apply]
    split
    · next hz =>
      simp only [Module.Basis.equivFun_apply] at hz
      rw [one_mul, hz, hz]
    · rw [← A.b.repr_apply_eq_mul_of_apply_eq_smul A.b A.apply_basis,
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

/-- Conjugation by `s` contracts `g` to one exactly when each coordinate of `ρ g - 1`
with eigenvalue at least one is zero. -/
theorem mem_contractingSubgroup_iff (hρ : Topology.IsEmbedding ρ) (g : G) :
    g ∈ contractingSubgroup (conj s) ↔
      ∀ i, 1 ≤ A.eigenvalue i → A.b.equivFun ((ρ g : E) - 1) i = 0 := by
  let := Fintype.ofFinite ι
  rw [(A.splitCoordinates hρ).mem_contractingSubgroup_iff, splitCoordinates_coord]
  refine forall_congr' fun i ↦ ?_
  rw [abs_of_pos (A.splitCoordinates_scale_pos hρ i), splitCoordinates_scale]
  split
  · next hz => simp [hz g]
  · rfl

end Module.End.PositiveEigenbasis
