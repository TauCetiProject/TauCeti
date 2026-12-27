/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction

import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Actions with open stabilisers and invariant neighbourhoods of zero

Let a monoid `G` with a topology act on an additive topological group `M` by additive
endomorphisms. If every orbit map `g ↦ g • x` is continuous and zero has a basis of `G`-stable
neighbourhoods, then the action is jointly continuous
(`TauCeti.continuousSMul_of_continuous_orbitMap_of_hasBasis`). The stability makes the maps
`x ↦ g • x` equicontinuous at zero, and equicontinuity together with continuity of the orbits gives
joint continuity. This criterion also applies to the extension of such an action to a completion,
where orbit maps are continuous without stabilisers being open.

For a group `G`, an open stabiliser makes the orbit map locally constant, so if every element of
`M` has an open stabiliser and zero has a basis of `G`-stable neighbourhoods, then the action is
jointly continuous (`TauCeti.continuousSMul_of_isOpen_stabilizer_of_hasBasis`). For
discrete `M` this is one direction of Mathlib's `continuousSMul_iff_stabilizer_isOpen`. The
criterion applies to the action of a profinite Galois group on a union of finite Galois extensions
with a non-discrete topology, such as the action of the absolute Galois group of `ℚ_p` on an
algebraic closure of `ℚ_p` with its `p`-adic topology.
-/

public section

open Filter Topology

namespace TauCeti

/-- **An action with continuous orbit maps and a basis of stable neighbourhoods of zero is
continuous.** -/
theorem continuousSMul_of_continuous_orbitMap_of_hasBasis {G M : Type*} [Monoid G]
    [TopologicalSpace G] [AddGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] (horbit : ∀ x : M, Continuous fun g : G ↦ g • x)
    {ι : Sort*} {p : ι → Prop} {s : ι → Set M} (hs : (𝓝 (0 : M)).HasBasis p s)
    (hinv : ∀ i, p i → ∀ (g : G), ∀ x ∈ s i, g • x ∈ s i) : ContinuousSMul G M := by
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨g₀, x₀⟩ ↦ ?_⟩
  -- near `(g₀, x₀)`, `g • x = g • (x - x₀) + g • x₀`, and the first summand is small
  have hzero : Tendsto (fun q : G × M ↦ q.1 • (q.2 - x₀)) (𝓝 (g₀, x₀)) (𝓝 0) := by
    refine hs.tendsto_right_iff.mpr fun i hi ↦ ?_
    have hsub : Tendsto (fun q : G × M ↦ q.2 - x₀) (𝓝 (g₀, x₀)) (𝓝 0) :=
      (continuous_snd.sub continuous_const).tendsto' _ _ (sub_self x₀)
    filter_upwards [hsub (hs.mem_of_mem hi)] with q hq using hinv i hi _ _ hq
  have horbit₀ : Tendsto (fun q : G × M ↦ q.1 • x₀) (𝓝 (g₀, x₀)) (𝓝 (g₀ • x₀)) :=
    ((horbit x₀).comp continuous_fst).tendsto (g₀, x₀)
  simpa [ContinuousAt, ← smul_add] using hzero.add horbit₀

/-- **An action with open stabilisers and a basis of stable neighbourhoods of zero is
continuous.** -/
theorem continuousSMul_of_isOpen_stabilizer_of_hasBasis {G M : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [AddGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M]
    (hstab : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G))
    {ι : Sort*} {p : ι → Prop} {s : ι → Set M} (hs : (𝓝 (0 : M)).HasBasis p s)
    (hinv : ∀ i, p i → ∀ (g : G), ∀ x ∈ s i, g • x ∈ s i) : ContinuousSMul G M :=
  continuousSMul_of_continuous_orbitMap_of_hasBasis
    (fun x ↦ (isLocallyConstant_smul_of_isOpen_stabilizer (hstab x)).continuous) hs hinv

end TauCeti
