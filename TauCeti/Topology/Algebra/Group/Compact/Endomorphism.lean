/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Injective endomorphisms of compact locally connected groups

Let `K` be a compact Hausdorff topological group which is locally connected, such as a compact Lie
group. An injective continuous endomorphism `φ` of `K` whose range is open is surjective
(`MonoidHom.surjective_of_injective_of_isOpen_range`).

The identity component `K₀` of `K` is open, because `K` is locally connected, so it has finite
index in the compact group `K`. It lies in the open subgroup `φ(K)`. The map `φ` is a closed
embedding, so the preimage `φ⁻¹(K₀)` is homeomorphic to `K₀ ∩ φ(K) = K₀`; it is connected and
contains `1`, hence equals `K₀`. Counting indices,
`[K : K₀] = [φ(K) : K₀] [K : φ(K)]` and `[φ(K) : K₀] = [K : φ⁻¹(K₀)] = [K : K₀]`, so
`[K : φ(K)] = 1`.

Local connectedness is needed. On the compact group `(ℤ / 2)^ℕ` of sequences, which is totally
disconnected, the shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` is an injective continuous endomorphism
whose range `{x | x₀ = 0}` is an open subgroup of index two.

## Main results

* `MonoidHom.surjective_of_injective_of_isOpen_range`: an injective continuous endomorphism with
  open range of a compact locally connected Hausdorff group is surjective.
-/

public section

open Function Topology

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [LocallyConnectedSpace K]

/-- **Injective endomorphisms with open range of compact locally connected groups are onto.** An
injective continuous endomorphism of a compact, locally connected, Hausdorff topological group,
whose range is open, is surjective. -/
@[to_additive /-- **Injective endomorphisms with open range of compact locally connected additive
groups are onto.** An injective continuous endomorphism of a compact, locally connected, Hausdorff
additive topological group, whose range is open, is surjective. -/]
theorem MonoidHom.surjective_of_injective_of_isOpen_range (φ : K →* K) (hφ : Continuous φ)
    (hinj : Injective φ) (hopen : IsOpen (φ.range : Set K)) : Surjective φ := by
  -- The identity component `K₀` is open of finite index and lies in the open range of `φ`.
  set K₀ := Subgroup.connectedComponentOfOne K
  have : Finite (K ⧸ K₀) := K₀.quotient_finite_of_isOpen isOpen_connectedComponent
  have : K₀.FiniteIndex := K₀.finiteIndex_of_finite_quotient
  have hK₀range : K₀ ≤ φ.range := Subgroup.connectedComponentOfOne_le_of_isOpen hopen
  -- The preimage of `K₀` under the closed embedding `φ` is homeomorphic to `K₀`, so it is `K₀`.
  have hcomap : K₀.comap φ = K₀ := by
    refine le_antisymm (fun k hk ↦ ?_) fun k hk ↦
      Subgroup.map_connectedComponentOfOne_le hφ ⟨k, hk, rfl⟩
    have himage : φ '' (K₀.comap φ : Set K) = K₀ := by
      rw [Subgroup.coe_comap, Set.image_preimage_eq_inter_range, Set.inter_eq_left]
      exact fun a ha ↦ hK₀range ha
    have hconn : IsPreconnected (K₀.comap φ : Set K) := by
      rw [← (hφ.isClosedEmbedding hinj).isInducing.isPreconnected_image, himage]
      exact isConnected_connectedComponent.isPreconnected
    exact hconn.subset_connectedComponent (K₀.comap φ).one_mem hk
  -- Counting indices: `[K : K₀] = [φ(K) : K₀] [K : φ(K)]` and `[φ(K) : K₀] = [K : K₀]`.
  have hmul := Subgroup.relIndex_mul_index hK₀range
  rw [← Subgroup.index_comap, hcomap] at hmul
  have htop : φ.range = ⊤ :=
    Subgroup.index_eq_one.mp ((Nat.mul_eq_left K₀.index_ne_zero_of_finite).mp hmul)
  exact MonoidHom.range_eq_top.mp htop
