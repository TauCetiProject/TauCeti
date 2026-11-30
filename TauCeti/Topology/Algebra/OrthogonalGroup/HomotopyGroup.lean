/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.OrthogonalGroup
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent

/-!
# Homotopy groups of `SO(n)` and `O(n)`

Since `SO(n)` embeds as a closed subgroup onto the identity path component of `O(n)`, the
inclusion `SO(n) → O(n)` induces bijections on all positive-dimensional homotopy groups `π_N`
(`Matrix.specialOrthogonalGroup.bijective_homotopyGroup_map_toOrthogonalGroup`).

## Main results

* `Matrix.specialOrthogonalGroup.bijective_homotopyGroup_map_toOrthogonalGroup`: the inclusion
  `SO(n) → O(n)` induces bijections on `π_N` for every nonempty `N`.
-/

public section

namespace Matrix.specialOrthogonalGroup

open Topology

/-- In positive dimension, the inclusion `SO(n) → O(n)` induces bijections on homotopy groups
(since `SO(n)` embeds onto the identity path component of `O(n)`). -/
theorem bijective_homotopyGroup_map_toOrthogonalGroup {n : ℕ} (N : Type*) [Nonempty N] :
    Function.Bijective (HomotopyGroup.map (N := N)
      ⟨toOrthogonalGroup (n := Fin n) (R := ℝ), continuous_toOrthogonalGroup⟩
      (map_one toOrthogonalGroup)) :=
  HomotopyGroup.bijective_map_of_isEmbedding_of_pathComponent_subset
    (isClosedEmbedding_toOrthogonalGroup (n := Fin n) (R := ℝ)).isEmbedding
    (fun A hA ↦ by
      have hdet : (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
        simpa using (TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq.1 hA).symm
      exact ⟨⟨A, A.property, hdet⟩, Subtype.ext (coe_toOrthogonalGroup _)⟩)
    (map_one toOrthogonalGroup)

end Matrix.specialOrthogonalGroup
