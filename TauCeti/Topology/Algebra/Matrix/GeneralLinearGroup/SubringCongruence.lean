/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence

/-!
# Topology of the congruence subgroups of `GL_n` attached to a subring

Let `R` be a commutative topological ring and `𝒪` a subring. The congruence subgroups
`TauCeti.subringCongruenceSubgroup n 𝒪 c` of `GL_n(R)` are open if `𝒪` is open
(`TauCeti.isOpen_subringCongruenceSubgroup`), and compact if `𝒪` is compact and `R` is Hausdorff
(`TauCeti.isCompact_subringCongruenceSubgroup`). For the valuation subring of a
valued field see `Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring`.
-/

public section

open Matrix

namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {𝒪 : Subring R}

/-- The congruence subgroup of level `c` consists of the units of the matrices over `𝒪` with
`c (γ - 1)` a matrix over `𝒪`. -/
private theorem coe_subringCongruenceSubgroup (c : R) :
    (subringCongruenceSubgroup n 𝒪 c : Set (GL n R)) =
      ((𝒪.matrix (n := n)).toSubmonoid.units : Set (GL n R)) ∩
        {γ | c • ((γ : Matrix n n R) - 1) ∈ (𝒪.matrix (n := n)).toSubmonoid} :=
  Set.ext fun _ ↦ mem_subringCongruenceSubgroup.trans
    (and_assoc.symm.trans (and_congr_left' (Submonoid.mem_units_iff _ _).symm))

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The congruence subgroups of `GL_n` over an open subring are open. -/
theorem isOpen_subringCongruenceSubgroup (h𝒪 : IsOpen (𝒪 : Set R)) (c : R) :
    IsOpen (subringCongruenceSubgroup n 𝒪 c : Set (GL n R)) := by
  have hM : IsOpen ((𝒪.matrix (n := n)).toSubmonoid : Set (Matrix n n R)) := by
    convert h𝒪.matrix (m := n) (n := n)
    exact Set.ext fun _ ↦ Subring.mem_matrix
  rw [coe_subringCongruenceSubgroup]
  exact (Submonoid.isOpen_units hM).inter
    (hM.preimage ((Units.continuous_val.sub continuous_const).const_smul c))

/-- The congruence subgroups of `GL_n` over a compact subring are compact. -/
theorem isCompact_subringCongruenceSubgroup [T2Space R] (h𝒪 : IsCompact (𝒪 : Set R)) (c : R) :
    IsCompact (subringCongruenceSubgroup n 𝒪 c : Set (GL n R)) := by
  have hM : IsCompact ((𝒪.matrix (n := n)).toSubmonoid : Set (Matrix n n R)) := by
    convert h𝒪.matrix (m := n) (n := n)
    exact Set.ext fun _ ↦ Subring.mem_matrix
  rw [coe_subringCongruenceSubgroup]
  exact (Submonoid.units_isCompact hM).inter_right
    (hM.isClosed.preimage ((Units.continuous_val.sub continuous_const).const_smul c))

end TauCeti
