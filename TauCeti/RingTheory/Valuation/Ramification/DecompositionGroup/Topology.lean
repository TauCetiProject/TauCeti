/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.Topology.Algebra.MulAction.Discrete
import TauCeti.FieldTheory.KrullTopology

/-!
# Closedness of decomposition and inertia groups at a place of a fixed closure

Let a topological group `Γ` act continuously on a field `Ω` with the discrete topology, and let
`A` be a valuation subring of `Ω`. For a topological group, continuity of the action is equivalent
to every point stabiliser being open (`continuousSMul_iff_stabilizer_isOpen`); this does not make
the decomposition group open. The decomposition group of `A`, the set of Frobenius elements for
any `q` at `A`, and the inertia group of `A` are closed in `Γ`. Closedness of these subgroups is
what makes the corresponding quotients of `Γ` Hausdorff.

## Main results

* `ValuationSubring.isClosed_decompositionGroup`: the decomposition group is closed; it is the
  stabiliser of the set `A` (`MulAction.isClosed_stabilizer_set`).
* `ValuationSubring.isClosed_setOfPred_isFrob`: the Frobenius elements for `q` form a closed set.
* `ValuationSubring.isClosed_inertiaGroup`: the inertia group is closed.
* `ValuationSubring.isClosed_inertiaGroup_algEquiv`: the inertia group is closed in `Gal(L/K)` for
  the Krull topology, for an algebraic extension `L / K`.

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

end ValuationSubring
