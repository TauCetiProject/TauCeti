/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubringCongruence.Valuation
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Topology of the congruence subgroups of `GL_n` attached to a subring

Let `R` be a commutative topological ring and `𝒪` a subring. The congruence subgroups
`TauCeti.subringCongruenceSubgroup n 𝒪 c` of `GL_n(R)` are open if `𝒪` is open
(`TauCeti.isOpen_subringCongruenceSubgroup`), and compact if `𝒪` is compact and `R` is Hausdorff
(`TauCeti.isCompact_subringCongruenceSubgroup`). If `R` is a field with the topology of a valuative
relation and `𝒪` its ring of integers, every neighbourhood of `1` contains the subgroups of level
`a⁻¹` for small `a ≠ 0` (`TauCeti.eventually_subringCongruenceSubgroup_subset`). For the valuation
subring of a valued field see `Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring`.
-/

public section

open Matrix Topology ValuativeRel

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

/-- Every neighbourhood of `1` in `GL_m(F)`, for a field `F` with a valuative topology, for instance
a nonarchimedean local field, contains the congruence subgroups of level `a⁻¹` for all sufficiently
small `a ≠ 0`. -/
theorem eventually_subringCongruenceSubgroup_subset {m F : Type*} [Fintype m] [DecidableEq m]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsValuativeTopology F]
    {U : Set (GL m F)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ a in 𝓝[≠] (0 : F), (subringCongruenceSubgroup m 𝒪[F] a⁻¹ : Set (GL m F)) ⊆ U := by
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  obtain ⟨γ, hγ⟩ := exists_forall_valuation_sub_one_lt_mem_of_mem_nhds_one hU
  have h : ∀ᶠ a : F in 𝓝[≠] 0, valuation F a < min (γ : ValueGroupWithZero F) 1 :=
    mem_nhdsWithin_of_mem_nhds <| (IsValuativeTopology.mem_nhds_zero_iff _).2
      ⟨Units.mk0 _ (lt_min γ.zero_lt one_pos).ne', fun _ h ↦ h⟩
  filter_upwards [h, self_mem_nhdsWithin] with a ha ha0 g hg
  obtain ⟨haγ, ha1⟩ := lt_min_iff.1 ha
  obtain ⟨h₁, h₂⟩ := (mem_subringCongruenceSubgroup_inv_iff ha0 ha1.le).1 hg
  exact hγ g (fun i j ↦ (h₁ i j).trans_lt haγ) fun i j ↦ (h₂ i j).trans_lt haγ

end TauCeti
