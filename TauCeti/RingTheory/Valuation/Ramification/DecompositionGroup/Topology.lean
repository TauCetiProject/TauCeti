/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Subgroup
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.Topology.Algebra.MulAction.Discrete
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Closedness of decomposition and inertia groups at a place of a fixed closure

Let a topological group `Γ` act continuously on a field `Ω` with the discrete topology, and let
`A` be a valuation subring of `Ω`. For a topological group, continuity of the action is equivalent
to every point stabiliser being open (`continuousSMul_iff_stabilizer_isOpen`); this does not make
the decomposition group open. The decomposition group of `A`, the set of Frobenius elements for
any `q` at `A`, and the inertia group of `A` are closed in `Γ`. Closedness of these subgroups is
what makes the corresponding quotients of `Γ` Hausdorff.

## Main definitions

* `ValuationSubring.inertiaSubgroupEquiv`: Mathlib's inertia subgroup, a subgroup of the
  decomposition subgroup, is topologically isomorphic to the inertia group in `Gal(L/K)`.

## Main results

* `ValuationSubring.isClosed_decompositionGroup`: the decomposition group is closed; it is the
  stabiliser of the set `A` (`MulAction.isClosed_stabilizer_set`).
* `ValuationSubring.isClosed_setOfPred_isFrob`: the Frobenius elements for `q` form a closed set.
* `ValuationSubring.isClosed_inertiaGroup`: the inertia group is closed.
* `ValuationSubring.isClosed_decompositionSubgroup`: Mathlib's decomposition subgroup is closed in
  `Gal(L/K)` for the Krull topology, for an algebraic extension `L / K`.
* `ValuationSubring.isClosed_inertiaGroup_algEquiv`: the inertia group is closed in `Gal(L/K)` for
  the Krull topology, for an algebraic extension `L / K`.
* `ValuationSubring.isOpen_stabilizer_residueField`: the stabilizers of the action of the
  decomposition subgroup on the residue field are open, for an algebraic extension `L / K`.
* `ValuationSubring.compactSpace_decompositionSubgroup`,
  `ValuationSubring.compactSpace_inertiaSubgroup`: Mathlib's two subgroups are compact, for a normal
  extension `L / K`.

## Provenance

`New.isClosed_decompGroup` and `New.isClosed_inertiaGroup` in
`grh/src/Lib/ClassField/Places/DecompositionCyclotomic.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Pointwise

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω) [TopologicalSpace Γ] [TopologicalSpace Ω] [DiscreteTopology Ω]
  [ContinuousSMul Γ Ω]

/-- **The decomposition group is closed** when `Γ` acts continuously on the discrete `Ω`. -/
instance isClosed_decompositionGroup : IsClosed (A.decompositionGroup Γ : Set Γ) := by
  rw [decompositionGroup_eq_stabilizer_coe]
  exact MulAction.isClosed_stabilizer_set (isClopen_discrete _)

/-- **The Frobenius elements for `q` form a closed set** when `Γ` acts continuously on the
discrete `Ω`. -/
theorem isClosed_setOfPred_isFrob (q : ℕ) : IsClosed {σ : Γ | A.IsFrob Γ q σ} := by
  have : {σ : Γ | A.IsFrob Γ q σ} = (A.decompositionGroup Γ : Set Γ) ∩
      ⋂ x ∈ A, (fun σ : Γ ↦ σ • x) ⁻¹' {y | y - x ^ q ∈ A.nonunits} := by
    ext σ
    simp [isFrob_iff]
  rw [this]
  exact (isClosed_decompositionGroup Γ A).inter (isClosed_biInter fun x _ ↦
    (isClosed_discrete _).preimage (by fun_prop))

/-- **The inertia group is closed** when `Γ` acts continuously on the discrete `Ω`. -/
instance isClosed_inertiaGroup : IsClosed (A.inertiaGroup Γ : Set Γ) := by
  have h : (A.inertiaGroup Γ : Set Γ) = {σ : Γ | A.IsFrob Γ 1 σ} :=
    Set.ext fun _ ↦ mem_inertiaGroup_iff Γ A
  rw [h]
  exact isClosed_setOfPred_isFrob Γ A 1

/-- **The decomposition subgroup is closed in the Krull topology**, for a valuation subring `B` of
an algebraic extension `L / K`. -/
theorem isClosed_decompositionSubgroup {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (B : ValuationSubring L) :
    IsClosed (B.decompositionSubgroup K : Set (L ≃ₐ[K] L)) := by
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[K] L) L :=
    continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
  convert isClosed_decompositionGroup (L ≃ₐ[K] L) B using 2
  ext σ
  rw [mem_decompositionGroup_iff, MulAction.mem_stabilizer_iff]

/-- **The inertia group is closed in the Krull topology**, for a valuation subring `B` of an
algebraic extension `L / K`. -/
theorem isClosed_inertiaGroup_algEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (B : ValuationSubring L) :
    IsClosed (B.inertiaGroup (L ≃ₐ[K] L) : Set (L ≃ₐ[K] L)) := by
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[K] L) L :=
    continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
  exact isClosed_inertiaGroup _ B

/-- **The two forms of the inertia group are topologically isomorphic**: the inertia subgroup of the
decomposition subgroup of `B` and the inertia group of `B` in `Gal(L/K)`, both with the topology
induced by the Krull topology. -/
noncomputable def inertiaSubgroupEquiv (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) : B.inertiaSubgroup K ≃ₜ* B.inertiaGroup (L ≃ₐ[K] L) :=
  ((ContinuousMulEquiv.refl _).ofSubgroups (B.inertiaSubgroup K)
    ((B.inertiaGroup (L ≃ₐ[K] L)).subgroupOf (B.decompositionSubgroup K)) (by
      rw [inertiaGroup_algEquiv_eq_map_inertiaSubgroup, Subgroup.subgroupOf,
        Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
      exact Subgroup.map_id _)).trans
    (Subgroup.subgroupOfContinuousMulEquivOfLe
      (B.inertiaGroup_algEquiv_eq_map_inertiaSubgroup.trans_le (Subgroup.map_subtype_le _)))

/-- `inertiaSubgroupEquiv` does not change the underlying automorphism. -/
@[simp]
theorem coe_inertiaSubgroupEquiv (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) (σ : B.inertiaSubgroup K) :
    (B.inertiaSubgroupEquiv K σ : L ≃ₐ[K] L) = (σ : B.decompositionSubgroup K) := by
  rw [inertiaSubgroupEquiv, ContinuousMulEquiv.trans_apply,
    Subgroup.subgroupOfContinuousMulEquivOfLe_apply, Subgroup.subgroupOfEquivOfLe_apply_coe,
    ContinuousMulEquiv.coe_ofSubgroups_apply, ContinuousMulEquiv.refl_apply]

/-- The inverse of `inertiaSubgroupEquiv` does not change the underlying automorphism. -/
@[simp]
theorem coe_inertiaSubgroupEquiv_symm (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) (σ : B.inertiaGroup (L ≃ₐ[K] L)) :
    (((B.inertiaSubgroupEquiv K).symm σ : B.decompositionSubgroup K) : L ≃ₐ[K] L) = σ := by
  rw [← coe_inertiaSubgroupEquiv, ContinuousMulEquiv.apply_symm_apply]

/-- **The decomposition group acts continuously on the residue field**: the stabilizer in the
decomposition subgroup of an element of the residue field is open, for a valuation subring `B` of an
algebraic extension `L / K`. -/
theorem isOpen_stabilizer_residueField {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (B : ValuationSubring L) (x : IsLocalRing.ResidueField B) :
    IsOpen (MulAction.stabilizer (B.decompositionSubgroup K) x :
      Set (B.decompositionSubgroup K)) := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  refine Subgroup.isOpen_mono (H₁ := (MulAction.stabilizer (L ≃ₐ[K] L) (a : L)).subgroupOf _)
    (fun d hd ↦ ?_) ((stabilizer_isOpen_of_isIntegral _).preimage continuous_subtypeVal)
  rw [MulAction.mem_stabilizer_iff, ← IsLocalRing.ResidueField.residue_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_decompositionSubgroup_smul]
  exact MulAction.mem_stabilizer_iff.1 (Subgroup.mem_subgroupOf.1 hd)

/-- The decomposition subgroup of a valuation subring of a normal extension is compact. -/
instance compactSpace_decompositionSubgroup {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Normal K L] (B : ValuationSubring L) : CompactSpace (B.decompositionSubgroup K) :=
  isCompact_iff_compactSpace.1 B.isClosed_decompositionSubgroup.isCompact

/-- The inertia subgroup of a valuation subring of a normal extension is compact. -/
instance compactSpace_inertiaSubgroup {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Normal K L] (B : ValuationSubring L) : CompactSpace (B.inertiaSubgroup K) :=
  have : CompactSpace (B.inertiaGroup (L ≃ₐ[K] L)) :=
    isCompact_iff_compactSpace.1 B.isClosed_inertiaGroup_algEquiv.isCompact
  (B.inertiaSubgroupEquiv K).symm.toHomeomorph.compactSpace

end ValuationSubring
