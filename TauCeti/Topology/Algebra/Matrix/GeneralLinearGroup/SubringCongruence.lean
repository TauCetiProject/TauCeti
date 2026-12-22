/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Topology of the congruence subgroups of `GL_n` attached to a subring

Let `R` be a commutative topological ring and `𝒪` an open subring. The congruence subgroups
`TauCeti.subringCongruenceSubgroup n 𝒪 c` of `GL_n(R)` are open
(`TauCeti.isOpen_subringCongruenceSubgroup`). If `𝒪` is also compact and `R` is Hausdorff, they
are compact (`TauCeti.isCompact_subringCongruenceSubgroup`). For the valuation subring of a
valued field see `Valued.isOpen_range_generalLinearGroup_map_valuationSubring`.
-/

public section

open Matrix

namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] {𝒪 : Subring R}

/-- The congruence subgroups of `GL_n` over an open subring are open. -/
theorem isOpen_subringCongruenceSubgroup (h𝒪 : IsOpen (𝒪 : Set R)) (c : R) :
    IsOpen (subringCongruenceSubgroup n 𝒪 c : Set (GL n R)) := by
  have hM : IsOpen ((𝒪.matrix (n := n)).toSubmonoid : Set (Matrix n n R)) := by
    convert h𝒪.matrix (m := n) (n := n)
    exact Set.ext fun _ ↦ Subring.mem_matrix
  have h : (subringCongruenceSubgroup n 𝒪 c : Set (GL n R)) =
      ((𝒪.matrix (n := n)).toSubmonoid.units : Set (GL n R)) ∩
        {γ | c • ((γ : Matrix n n R) - 1) ∈ (𝒪.matrix (n := n)).toSubmonoid} :=
    Set.ext fun _ ↦ mem_subringCongruenceSubgroup.trans
      (and_assoc.symm.trans (and_congr_left' (Submonoid.mem_units_iff _ _).symm))
  rw [h]
  exact (Submonoid.isOpen_units hM).inter
    (hM.preimage ((Units.continuous_val.sub continuous_const).const_smul c))

/-- The congruence subgroups of `GL_n` over an open and compact subring are compact. -/
theorem isCompact_subringCongruenceSubgroup [T2Space R] (h𝒪 : IsOpen (𝒪 : Set R))
    (h𝒪c : IsCompact (𝒪 : Set R)) (c : R) :
    IsCompact (subringCongruenceSubgroup n 𝒪 c : Set (GL n R)) := by
  have hM : IsCompact ((𝒪.matrix (n := n)).toSubmonoid : Set (Matrix n n R)) := by
    convert h𝒪c.matrix (m := n) (n := n)
    exact Set.ext fun _ ↦ Subring.mem_matrix
  refine (Submonoid.units_isCompact hM).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_subringCongruenceSubgroup h𝒪 c)) fun γ hγ ↦ ?_
  have h := mem_subringCongruenceSubgroup.1 hγ
  exact (Submonoid.mem_units_iff _ _).2 ⟨h.1, h.2.1⟩

end TauCeti
