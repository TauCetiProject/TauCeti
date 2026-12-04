/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Open-ideal membership from uniform norm bounds on finite modules

Let `O` be a commutative ring with a compact topology and continuous subtraction, `T` a finite
`O`-module, `G` a compact topological space, and `E` a normed additive group with a continuous
`O`-action. For any `O`-linear map `Φ : T →ₗ[O] (G → E)` whose values are continuous with trivial
kernel, every open ideal `I : Ideal O` admits `ε > 0` such that `∀ g, ‖Φ t g‖ ≤ ε` forces
`t ∈ I • ⊤` (`LinearMap.exists_pos_mem_smul_top_of_forall_norm_le`).

When `I = Ideal.span {a}` is an open principal ideal, this yields divisibility `∃ s : T, a • s = t`
(`LinearMap.exists_pos_exists_smul_eq_of_forall_norm_le`).

## Attribution

Adapted and generalized from `New.Period.exists_pos_mem_pow_of_norm_trace_le` in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean> at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace LinearMap

open scoped Topology

/-- For a finite module `T` over a commutative ring `O` with a compact topology and continuous
subtraction, a compact space `G`, a normed additive group `E` with continuous `O`-action, and an
`O`-linear map `Φ : T →ₗ[O] (G → E)` whose values are continuous with trivial kernel, every open
ideal `I : Ideal O` admits `ε > 0` such that `∀ g, ‖Φ t g‖ ≤ ε` forces `t ∈ I • ⊤`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_le
    {O G E T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O] [ContinuousSub O]
    [TopologicalSpace G] [CompactSpace G]
    [NormedAddCommGroup E] [Module O E] [ContinuousSMul O E]
    [AddCommGroup T] [Module O T] [Module.Finite O T]
    (Φ : T →ₗ[O] G → E) (hcont : ∀ t : T, Continuous (Φ t))
    (hker : ∀ t : T, (∀ g : G, Φ t g = 0) → t = 0)
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖Φ t g‖ ≤ ε) → t ∈ I • (⊤ : Submodule O T) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' O T
  have hsingle (i : Fin n) (r : O) : Pi.single i r = r • Pi.single i (1 : O) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  have h_joint : Continuous fun p : (Fin n → O) × G ↦ Φ (π p.fst) p.snd := by
    have h_eq : (fun p : (Fin n → O) × G ↦ Φ (π p.fst) p.snd) =
        fun p ↦ ∑ i, p.fst i • Φ (π (Pi.single i 1)) p.snd := by
      ext ⟨x, g⟩
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsingle, map_smul, map_smul, Pi.smul_apply]
    rw [h_eq]
    fun_prop
  let Ψ : C(Fin n → O, C(G, E)) := ContinuousMap.curry ⟨_, h_joint⟩
  have hU_open : IsOpen (π ⁻¹' ((I • (⊤ : Submodule O T) : Submodule O T) : Set T)) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    refine Filter.mem_of_superset
      ((isOpen_set_pi Set.finite_univ fun i _ ↦
        hI.preimage (continuous_sub_right (x i))).mem_nhds ?_) ?_
    · intro i _
      simp
    · intro y hy
      have hdiff : π (y - x) ∈ I • (⊤ : Submodule O T) := by
        rw [← Finset.univ_sum_single (y - x), map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [hsingle, map_smul]
        exact Submodule.smul_mem_smul (hy i (Set.mem_univ i)) Submodule.mem_top
      have hadd := Submodule.add_mem _ hdiff hx
      simpa [map_sub] using hadd
  have hnear : ∀ᶠ φ : C(G, E) in 𝓝 0,
      ∀ x ∈ Ψ ⁻¹' {φ}, π x ∈ I • (⊤ : Submodule O T) := by
    refine Ψ.continuous.isClosedMap.eventually_nhds_fiber 0 fun x hx ↦ hU_open.mem_nhds ?_
    have h0 : π x = 0 := hker (π x) fun g ↦ by
      have hg := congrArg (fun f : C(G, E) ↦ f g) hx
      simpa [Ψ] using hg
    simp [h0]
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hπ t
  have hmem : Ψ x ∈ Metric.closedBall (0 : C(G, E)) ε := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_le _ hε.le).mpr fun g ↦ by simpa [Ψ] using ht g
  exact hball hmem x rfl

/-- Principal-ideal specialization of `LinearMap.exists_pos_mem_smul_top_of_forall_norm_le`:
when `Ideal.span {a}` is open in `O`, uniformly small values of `Φ t` force divisibility by `a`
in `T`. -/
theorem exists_pos_exists_smul_eq_of_forall_norm_le
    {O G E T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O] [ContinuousSub O]
    [TopologicalSpace G] [CompactSpace G]
    [NormedAddCommGroup E] [Module O E] [ContinuousSMul O E]
    [AddCommGroup T] [Module O T] [Module.Finite O T]
    (Φ : T →ₗ[O] G → E) (hcont : ∀ t : T, Continuous (Φ t))
    (hker : ∀ t : T, (∀ g : G, Φ t g = 0) → t = 0)
    {a : O} (ha : IsOpen (Ideal.span {a} : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖Φ t g‖ ≤ ε) → ∃ s : T, a • s = t := by
  obtain ⟨ε, hε, hmem⟩ := Φ.exists_pos_mem_smul_top_of_forall_norm_le hcont hker ha
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have h := hmem t ht
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨s, -, hs⟩ := h
  exact ⟨s, hs⟩

end LinearMap
