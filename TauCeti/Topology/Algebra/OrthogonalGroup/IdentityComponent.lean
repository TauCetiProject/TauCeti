/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OrthogonalGroup
public import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The identity component of the real orthogonal group

The real orthogonal group `O(n)` has two path components, cut out by the sign of the determinant
(`TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq`). This file identifies the connected component
of the identity: an orthogonal matrix lies in it exactly when its determinant is `1`, so the
identity component of `O(n)` is the special orthogonal group `SO(n)`. The determinant is
continuous with values in the discrete set `{1, -1}`, hence constant on connected sets, and two
orthogonal matrices with the same determinant are joined by a path.

The same holds for `O(n)` read in the invertible matrices, as the unitary subgroup of `GL n ℝ`,
which is the carrier of its Lie group structure
(`TauCeti.Lie.matrixUnitaryLieGroup`): taking underlying matrices is a homeomorphism onto
Mathlib's `Matrix.orthogonalGroup n ℝ` (`TauCeti.unitarySubgroupUnitsContinuousMulEquiv`).

## Main results

* `TauCeti.Matrix.mem_connectedComponent_one_orthogonalGroup_iff`: an orthogonal matrix lies in
  the identity component of `O(n)` exactly when its determinant is `1`.
* `Matrix.GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff`: the same for the
  unitary subgroup of `GL n ℝ`.
-/

public section

namespace TauCeti.Matrix

open _root_.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The identity component of the real orthogonal group is the special orthogonal group**: an
orthogonal matrix lies in the connected component of the identity exactly when its determinant is
`1`. The determinant is continuous with values in the discrete set `{1, -1}`, so it is constant on
the component, and conversely orthogonal matrices with the same determinant are joined by a path
(`TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq`). -/
theorem mem_connectedComponent_one_orthogonalGroup_iff {A : orthogonalGroup ι ℝ} :
    A ∈ connectedComponent (1 : orthogonalGroup ι ℝ) ↔ (A : _root_.Matrix ι ι ℝ).det = 1 := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ pathComponent_subset_component _
    (mem_pathComponent_iff.2 (joined_orthogonalGroup_iff_det_eq.2 (by
      rw [hA, OneMemClass.coe_one, det_one])))⟩
  have hmaps : Set.MapsTo (fun B : orthogonalGroup ι ℝ ↦ (B : _root_.Matrix ι ι ℝ).det)
      (connectedComponent 1) ({1, -1} : Set ℝ) := fun B _ ↦
    det_eq_one_or_neg_one_of_mem_orthogonalGroup B.property
  have h := isPreconnected_connectedComponent.constant_of_mapsTo
    (isDiscrete_iff_discreteTopology.2 inferInstance)
    continuous_subtypeVal.matrix_det.continuousOn hmaps mem_connectedComponent hA
  simpa using h.symm

end TauCeti.Matrix

namespace Matrix.GeneralLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The identity component of the unitary subgroup of `GL n ℝ`**, the orthogonal group `O(n)`
read in the invertible matrices, consists of the matrices of determinant `1`. Taking underlying
matrices is a homeomorphism onto `Matrix.orthogonalGroup n ℝ`, where this is
`TauCeti.Matrix.mem_connectedComponent_one_orthogonalGroup_iff`. -/
theorem mem_connectedComponent_one_unitarySubgroup_iff {g : unitarySubgroup (GL ι ℝ)} :
    g ∈ connectedComponent (1 : unitarySubgroup (GL ι ℝ)) ↔
      ((g : GL ι ℝ) : Matrix ι ι ℝ).det = 1 := by
  let e := TauCeti.unitarySubgroupUnitsContinuousMulEquiv (Matrix ι ι ℝ)
  have he : ((e g : unitary (Matrix ι ι ℝ)) : Matrix ι ι ℝ) = ((g : GL ι ℝ) : Matrix ι ι ℝ) := by
    simp [e, unitarySubgroupUnitsEquiv_apply_coe]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have h := e.continuous.image_connectedComponent_subset 1 (Set.mem_image_of_mem e hg)
    rw [show e.toHomeomorph 1 = 1 from map_one e] at h
    rw [← he]
    exact TauCeti.Matrix.mem_connectedComponent_one_orthogonalGroup_iff.1 h
  · have h : e g ∈ connectedComponent 1 :=
      TauCeti.Matrix.mem_connectedComponent_one_orthogonalGroup_iff.2
        (he ▸ hg)
    simpa using e.symm.continuous.image_connectedComponent_subset 1
      (Set.mem_image_of_mem e.symm h)

end Matrix.GeneralLinearGroup
