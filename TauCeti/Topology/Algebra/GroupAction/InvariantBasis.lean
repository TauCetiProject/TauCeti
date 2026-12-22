/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction

/-!
# Actions with open stabilisers and invariant neighbourhoods of zero

Let a topological group `G` act on an additive topological group `M` by additive automorphisms. If
every element of `M` has an open stabiliser and zero has a basis of `G`-stable neighbourhoods, then
the action is jointly continuous (`TauCeti.continuousSMul_of_isOpen_stabilizer_of_hasBasis`). For
discrete `M` this is one direction of Mathlib's `continuousSMul_iff_stabilizer_isOpen`. The
criterion applies to the action of a profinite Galois group on a union of finite Galois extensions
with a non-discrete topology, such as the action of the absolute Galois group of `ℚ_p` on an
algebraic closure of `ℚ_p` with its `p`-adic topology.
-/

public section

open Filter Topology

namespace TauCeti

/-- **An action with open stabilisers and a basis of stable neighbourhoods of zero is
continuous.** -/
theorem continuousSMul_of_isOpen_stabilizer_of_hasBasis {G M : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [AddGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M]
    (hstab : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G))
    {ι : Sort*} {p : ι → Prop} {s : ι → Set M} (hs : (𝓝 (0 : M)).HasBasis p s)
    (hinv : ∀ i, p i → ∀ (g : G), ∀ x ∈ s i, g • x ∈ s i) : ContinuousSMul G M := by
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨g₀, x₀⟩ ↦ ?_⟩
  -- near `(g₀, x₀)`, `g • x = g • (x - x₀) + g₀ • x₀`, and the first summand is small
  have hzero : Tendsto (fun q : G × M ↦ q.1 • (q.2 - x₀)) (𝓝 (g₀, x₀)) (𝓝 0) := by
    refine hs.tendsto_right_iff.mpr fun i hi ↦ ?_
    have hsub : Tendsto (fun q : G × M ↦ q.2 - x₀) (𝓝 (g₀, x₀)) (𝓝 0) :=
      (continuous_snd.sub continuous_const).tendsto' _ _ (sub_self x₀)
    filter_upwards [hsub (hs.mem_of_mem hi)] with q hq using hinv i hi _ _ hq
  have hstab₀ : ∀ᶠ q : G × M in 𝓝 (g₀, x₀), q.1 • x₀ = g₀ • x₀ := by
    have hopen : IsOpen {g : G | g₀⁻¹ * g ∈ MulAction.stabilizer G x₀} :=
      (hstab x₀).preimage (continuous_const_mul g₀⁻¹)
    filter_upwards [(hopen.preimage continuous_fst).mem_nhds (by simp : (g₀, x₀) ∈ _)] with q hq
    have hq : (g₀⁻¹ * q.1) • x₀ = x₀ := hq
    rwa [mul_smul, inv_smul_eq_iff] at hq
  have hadd := hzero.add_const (g₀ • x₀)
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [hstab₀] with q hq
  rw [← hq, ← smul_add, sub_add_cancel]

end TauCeti
