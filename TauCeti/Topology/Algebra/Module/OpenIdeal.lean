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
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Basic

/-!
# Open-ideal membership from uniform norm bounds on finite modules

Let `O` be a commutative ring with a compact topology and continuous subtraction, `T` a finite
`O`-module, `G` any indexing type, and `E` a normed additive group with a continuous `O`-action.
For any `O`-linear map `Φ : T →ₗ[O] (G → E)` with trivial kernel, every open ideal `I : Ideal O`
admits `ε > 0` such that `∀ g, ‖Φ t g‖ ≤ ε` forces `t ∈ I • ⊤`
(`LinearMap.exists_pos_mem_smul_top_of_forall_norm_le`).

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
subtraction, any indexing type `G`, a normed additive group `E` with continuous `O`-action, and an
`O`-linear map `Φ : T →ₗ[O] (G → E)` with trivial kernel, every open ideal `I : Ideal O` admits
`ε > 0` such that `∀ g, ‖Φ t g‖ ≤ ε` forces `t ∈ I • ⊤`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_le
    {O G E T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O] [ContinuousSub O]
    [NormedAddCommGroup E] [Module O E] [ContinuousSMul O E]
    [AddCommGroup T] [Module O T] [Module.Finite O T]
    (Φ : T →ₗ[O] G → E)
    (hker : ∀ t : T, (∀ g : G, Φ t g = 0) → t = 0)
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖Φ t g‖ ≤ ε) → t ∈ I • (⊤ : Submodule O T) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' O T
  let Ψ : (Fin n → O) → (G → E) := fun x g ↦ Φ (π x) g
  have hΨ : Continuous Ψ := continuous_pi fun g ↦ by
    have h_eq : (fun x : Fin n → O ↦ Φ (π x) g) =
        fun x ↦ ∑ i, x i • Φ (π (fun j ↦ if i = j then 1 else 0)) g := by
      ext x
      simpa only [LinearMap.comp_apply, Finset.sum_apply, Pi.smul_apply] using
        congrArg (fun f : G → E ↦ f g) ((Φ.comp π).pi_apply_eq_sum_univ x)
    rw [h_eq]
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hU_open : IsOpen (π ⁻¹' ((I • (⊤ : Submodule O T) : Submodule O T) : Set T)) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    refine Filter.mem_of_superset ((isOpen_set_pi Set.finite_univ fun i _ ↦
      hI.preimage (continuous_sub_right (x i))).mem_nhds fun _ _ ↦ by simp) fun y hy ↦ ?_
    have hdiff : π (y - x) ∈ I • (⊤ : Submodule O T) := by
      rw [← Finset.univ_sum_single (y - x), map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hs : Pi.single i (y i - x i) = (y i - x i) • Pi.single i (1 : O) := by
        simpa using Pi.single_smul (f := fun _ : Fin n ↦ O) i (y i - x i) (1 : O)
      rw [Pi.sub_apply, hs, map_smul]
      exact Submodule.smul_mem_smul (hy i (Set.mem_univ i)) Submodule.mem_top
    simpa [map_sub] using Submodule.add_mem _ hdiff hx
  have hnear : ∀ᶠ φ : G → E in 𝓝 0, ∀ x ∈ Ψ ⁻¹' {φ}, π x ∈ I • (⊤ : Submodule O T) := by
    refine hΨ.isClosedMap.eventually_nhds_fiber 0 fun x hx ↦ hU_open.mem_nhds ?_
    have h0 : π x = 0 := hker (π x) fun g ↦ by simpa [Ψ] using congrArg (fun f : G → E ↦ f g) hx
    simp [h0]
  rw [Filter.Eventually, nhds_pi, Filter.mem_pi] at hnear
  obtain ⟨s, hs, u, hu, hsu⟩ := hnear
  choose δ hδ_pos hδ_ball using fun g ↦ Metric.mem_nhds_iff.mp (hu g)
  by_cases hne : hs.toFinset.Nonempty
  · refine ⟨(hs.toFinset.inf' hne δ) / 2,
      half_pos ((Finset.lt_inf'_iff hne).mpr fun g _ ↦ hδ_pos g), fun t ht ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hπ t
    refine hsu (fun g hg ↦ hδ_ball g ?_) x rfl
    rw [Metric.mem_ball, Pi.zero_apply, dist_zero_right]
    linarith [ht g, hδ_pos g, Finset.inf'_le δ (hs.mem_toFinset.mpr hg)]
  · refine ⟨1, one_pos, fun t _ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hπ t
    exact hsu (fun g hg ↦ absurd ⟨g, hs.mem_toFinset.mpr hg⟩ hne) x rfl

/-- Principal-ideal specialization of `LinearMap.exists_pos_mem_smul_top_of_forall_norm_le`:
when `Ideal.span {a}` is open in `O`, uniformly small values of `Φ t` force divisibility by `a`
in `T`. -/
theorem exists_pos_exists_smul_eq_of_forall_norm_le
    {O G E T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O] [ContinuousSub O]
    [NormedAddCommGroup E] [Module O E] [ContinuousSMul O E]
    [AddCommGroup T] [Module O T] [Module.Finite O T]
    (Φ : T →ₗ[O] G → E)
    (hker : ∀ t : T, (∀ g : G, Φ t g = 0) → t = 0)
    {a : O} (ha : IsOpen (Ideal.span {a} : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖Φ t g‖ ≤ ε) → ∃ s : T, a • s = t := by
  obtain ⟨ε, hε, hmem⟩ := Φ.exists_pos_mem_smul_top_of_forall_norm_le hker ha
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have h := hmem t ht
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨s, -, hs⟩ := h
  exact ⟨s, hs⟩

end LinearMap
