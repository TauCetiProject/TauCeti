/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.GroupTheory.GroupAction.SubMulAction

/-!
# Discrete stabilizers and proper discontinuity on invariant subsets

Let a topological group `G` act on `X`, let `H` be a subgroup of `G` and `S` an `H`-invariant
subset of `X`. If the stabilizer in `G` of a point `s` of `S` lies in `H`, then the stabilizer of
`s` in `H` is homeomorphic to its stabilizer in `G`, so one is discrete exactly when the other is
(`SubMulAction.discreteTopology_stabilizer_iff`). This is the locally free counterpart of
`SubMulAction.stabilizer_eq_bot_iff`.

An action is properly discontinuous on an invariant subset `S` of `X` exactly when the finiteness
condition holds for the compact subsets of `X` contained in `S`
(`SubMulAction.properlyDiscontinuousSMul_iff`).
-/

public section

namespace SubMulAction

open MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X] {H : Subgroup G}
  (S : SubMulAction H X)

/-- **Local freeness on an invariant subset.** If the stabilizer in `G` of a point `s` of `S` lies
in `H`, then `s` has discrete stabilizer in `H` exactly when it has discrete stabilizer in `G`. -/
theorem discreteTopology_stabilizer_iff {s : S} (hle : stabilizer G (s : X) ≤ H) :
    DiscreteTopology (stabilizer H s) ↔ DiscreteTopology (stabilizer G (s : X)) := by
  rw [S.stabilizer_eq_subgroupOf]
  exact (Subgroup.subgroupOfContinuousMulEquivOfLe hle).discreteTopology_iff

/-- An action is properly discontinuous on an invariant subspace `S` exactly when, for all compact
sets `K` and `L` of the ambient space contained in `S`, only finitely many scalars move `K` to
meet `L`. -/
theorem properlyDiscontinuousSMul_iff {M X : Type*} [TopologicalSpace X] [SMul M X]
    (S : SubMulAction M X) :
    ProperlyDiscontinuousSMul M S ↔ ∀ K L : Set X, IsCompact K → IsCompact L →
      K ⊆ S → L ⊆ S → {m : M | ((m • ·) '' K ∩ L).Nonempty}.Finite := by
  constructor
  · intro h K L hK hL hKS hLS
    have key {A : Set X} (hA : IsCompact A) (hAS : A ⊆ S) : IsCompact ((↑) ⁻¹' A : Set S) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hA fun x hx ↦ ⟨⟨x, hAS hx⟩, rfl⟩
    refine (h.finite_disjoint_inter_image (key hK hKS) (key hL hLS)).subset ?_
    rintro m ⟨_, ⟨x, hx, rfl⟩, hmx⟩
    exact ⟨m • ⟨x, hKS hx⟩, ⟨⟨x, hKS hx⟩, hx, rfl⟩, by rwa [Set.mem_preimage, S.val_smul]⟩
  · refine fun h ↦ ⟨fun {K L} hK hL ↦ ?_⟩
    refine (h _ _ (hK.image continuous_subtypeVal) (hL.image continuous_subtypeVal)
      (Subtype.coe_image_subset _ K) (Subtype.coe_image_subset _ L)).subset ?_
    rintro m ⟨_, ⟨x, hx, rfl⟩, hmx⟩
    exact ⟨m • (x : X), ⟨x, ⟨x, hx, rfl⟩, rfl⟩, ⟨m • x, hmx, S.val_smul m x⟩⟩

end SubMulAction
