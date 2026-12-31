/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Smoothness of representations inflated from the residue field

Let `K` be a valued field with valuation ring `𝒪` and residue field `𝓀`, and `H` a subgroup of
`GL_m(K)`. A representation of `H` whose restriction to `H ∩ GL_m(𝒪)` is inflated from a
representation of `GL_m(𝓀)` is smooth, because the intersection of `H` with the open subgroup
`ker (GL_m(𝒪) → GL_m(𝓀))` is open in `H` and acts trivially. An example is an extension to
`Z GL_m(𝒪)`, for `Z` the centre, of a representation of `GL_m(𝓀)`.

## Main results

* `Representation.isSmooth_of_residue_valued`: the statement for a valued field.
* `Representation.isSmooth_of_residue`: the statement for a field with the topology of a valuative
  relation, for example a nonarchimedean local field.
-/

public section

open Matrix TauCeti ValuativeRel

namespace Representation

variable {A V m : Type*} [Semiring A] [AddCommMonoid V] [Module A V] [Fintype m] [DecidableEq m]

/-- **A representation inflated from the residue field is smooth.** Let `K` be a valued field with
valuation ring `𝒪`, and `σ` a representation of a subgroup `H` of `GL_m(K)` whose restriction to
`H ∩ GL_m(𝒪)` is inflated from a representation `τ` of `GL_m` of the residue field. Then `σ` is
smooth. -/
theorem isSmooth_of_residue_valued {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [Valued K Γ₀] {H : Subgroup (GL m K)} {σ : Representation A H V}
    {τ : Representation A
      (GL m (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)) V}
    (hσ : ∀ (g : GL m (Valued.v (R := K)).valuationSubring)
      (hg : GeneralLinearGroup.map (Valued.v (R := K)).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (Valued.v (R := K)).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (Valued.v (R := K)).valuationSubring) g)) :
    IsSmooth σ := by
  have hN := isOpen_map_ker_residue (K := K) (m := m)
  rw [ValuationSubring.map_algebraMap_eq_map_subtype] at hN
  refine isSmooth_of_isOpen_of_forall_apply_eq (N := Subgroup.subgroupOf _ H)
    (hN.preimage continuous_subtypeVal) ?_
  rintro ⟨_, hg⟩ ⟨g, hgN, rfl⟩ v
  have h1 : σ ⟨_, hg⟩ = 1 := by rw [hσ g hg, MonoidHom.mem_ker.1 hgN, map_one]
  exact LinearMap.congr_fun h1 v

/-- **A representation inflated from the residue field is smooth**, for a field `F` with the
topology of a valuative relation, for example a nonarchimedean local field. Let `𝒪` be the valuation
ring and `𝓀` the residue field, and `σ` a representation of a subgroup `H` of `GL_m(F)` whose
restriction to `H ∩ GL_m(𝒪)` is inflated from a representation `τ` of `GL_m(𝓀)`. Then `σ` is
smooth. -/
theorem isSmooth_of_residue {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsValuativeTopology F] {H : Subgroup (GL m F)} {σ : Representation A H V}
    {τ : Representation A (GL m (IsLocalRing.ResidueField (valuation F).valuationSubring)) V}
    (hσ : ∀ (g : GL m (valuation F).valuationSubring)
      (hg : GeneralLinearGroup.map (valuation F).valuationSubring.subtype g ∈ H),
      σ ⟨GeneralLinearGroup.map (valuation F).valuationSubring.subtype g, hg⟩ =
        τ (GeneralLinearGroup.map (IsLocalRing.residue (valuation F).valuationSubring) g)) :
    IsSmooth σ := by
  -- The topology of this uniform structure is by definition the given one, and `Valued.v` for the
  -- resulting instance `Valued F (ValueGroupWithZero F)` is by definition `valuation F`, see
  -- `IsValuativeTopology.v_eq_valuation`. The types in `hσ` depend on it, so it is not rewritten.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  exact isSmooth_of_residue_valued hσ

end Representation
