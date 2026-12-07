/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic
public import TauCeti.Topology.Grassmannian.SphereBundle.SpecialUnitary
public import TauCeti.Topology.Homotopy.SerreFibration.TotalSpace

/-!
# The complex special unitary groups are simply connected

For every finite index type `ι`, the complex special unitary group `SU(ι)` is simply connected
(`Matrix.instSimplyConnectedSpaceSpecialUnitaryGroupComplex`).

The proof is the classical induction on the size along the sphere bundles
`SU(n) → SU(1 + n) → S^(2n+1)`, `A ↦ A e₀` (`TauCeti.specialUnitarySphereMap`). For `n ≥ 1` this
evaluation map is locally trivial with fibre `SU(n)`
(`TauCeti.exists_trivialization_specialUnitarySphereMap`), and its base, the unit sphere of
`ℂ^(1 + n)`, has real dimension `2n + 2 > 2`, so it is simply connected
(`TauCeti.simplyConnectedSpace_sphere_of_lt_finrank`). The total space of a locally trivial map
with simply connected base and fibre is simply connected
(`TauCeti.simplyConnectedSpace_of_exists_trivialization`), which carries the induction from
`SU(n)` to `SU(1 + n)`. It starts from `SU(0)` and `SU(1)`, which are points. A general finite
index type is reduced to `Fin (Fintype.card ι)` by reindexing rows and columns.

For `SU(2)` this recovers `Matrix.instSimplyConnectedSpaceSpecialUnitaryGroupFinTwoComplex`,
proved without the fibration from the unit quaternions, a three-sphere. Over `ℝ` the analogous
statement is false: `SO(n)` is not simply connected for `n ≥ 2`
(`TauCeti.not_simplyConnectedSpace_specialOrthogonalGroup`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.2 (the fibre bundles
  `SU(n) → SU(n + 1) → S^(2n+1)` and the long exact sequence of homotopy groups).
-/

public section

open Metric

namespace Matrix

/-- `SU(n)` is simply connected for every `n`, by induction along the sphere bundles
`SU(n) → SU(1 + n) → S^(2n+1)`. -/
private theorem simplyConnectedSpace_specialUnitaryGroup_fin :
    ∀ n : ℕ, SimplyConnectedSpace (specialUnitaryGroup (Fin n) ℂ)
  | 0 => SimplyConnectedSpace.ofContractible _
  | 1 => SimplyConnectedSpace.ofContractible _
  | n + 2 => by
    have := simplyConnectedSpace_specialUnitaryGroup_fin (n + 1)
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin (1 + (n + 1)))) 1) :=
      TauCeti.simplyConnectedSpace_sphere_of_lt_finrank (by
        rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
        omega) 0 zero_le_one
    have h : SimplyConnectedSpace (specialUnitaryGroup (Fin (1 + (n + 1))) ℂ) :=
      TauCeti.simplyConnectedSpace_of_exists_trivialization
        (TauCeti.exists_trivialization_specialUnitarySphereMap (𝕜 := ℂ) (n := n + 1))
    rwa [show 1 + (n + 1) = n + 2 by omega] at h

/-- **The complex special unitary group `SU(ι)` is simply connected**, for every finite index
type `ι`. -/
instance instSimplyConnectedSpaceSpecialUnitaryGroupComplex {ι : Type*} [Fintype ι]
    [DecidableEq ι] : SimplyConnectedSpace (specialUnitaryGroup ι ℂ) := by
  have := simplyConnectedSpace_specialUnitaryGroup_fin (Fintype.card ι)
  let e := Fintype.equivFin ι
  -- Reindexing rows and columns along `e` preserves unitarity and the determinant.
  let hSU : specialUnitaryGroup ι ℂ ≃ₜ specialUnitaryGroup (Fin (Fintype.card ι)) ℂ :=
    { toEquiv := (reindex e e).subtypeEquiv fun A => by
        simp [mem_specialUnitaryGroup_iff, reindex_apply]
      continuous_toFun := (continuous_subtypeVal.matrix_reindex e e).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.matrix_reindex e.symm e.symm).subtype_mk _ }
  exact hSU.toHomotopyEquiv.simplyConnectedSpace

end Matrix
