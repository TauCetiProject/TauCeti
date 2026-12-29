/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.MulAction

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Actions with open stabilisers and invariant neighbourhoods of zero

Let a topological group `G` act on an additive topological group `M` by additive automorphisms. If
every element of `M` has an open stabiliser and zero has a basis of `G`-stable neighbourhoods, then
the action is jointly continuous (`TauCeti.continuousSMul_of_isOpen_stabilizer_of_hasBasis`). For
discrete `M` this is one direction of Mathlib's `continuousSMul_iff_stabilizer_isOpen`. The
criterion applies to the action of a profinite Galois group on a union of finite Galois extensions
with a non-discrete topology, such as the action of the absolute Galois group of `ℚ_p` on an
algebraic closure of `ℚ_p` with its `p`-adic topology.

A basis of `G`-stable neighbourhoods of zero also makes the action of `G` on a uniform additive
group uniformly equicontinuous (`TauCeti.uniformEquicontinuous_smul_of_hasBasis`).

Invariant neighbourhoods also come from small orbits. Let a group, with no topology, act by
homeomorphisms on a space `X`. If points near `x` have their whole orbits in a set `s`, as for an
equicontinuous action and a neighbourhood `s` of a fixed point `x`, then `x` has a `G`-stable open
neighbourhood in `s`
(`TauCeti.exists_isOpen_forall_smul_mem_subset_of_eventually`). In particular, for an action on a
seminormed group with `‖g • x‖ ≤ C ‖x‖`, the point `0` has arbitrarily small invariant open
neighbourhoods (`TauCeti.exists_isOpen_forall_smul_mem_subset_of_norm_smul_le`).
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
  have hstab₀ : ∀ᶠ q : G × M in 𝓝 (g₀, x₀), q.1 • x₀ = g₀ • x₀ :=
    (continuous_fst.tendsto (g₀, x₀)).eventually
      ((isLocallyConstant_smul_of_isOpen_stabilizer (hstab x₀)).eventually_eq g₀)
  have hadd := hzero.add_const (g₀ • x₀)
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [hstab₀] with q hq
  rw [← hq, ← smul_add, sub_add_cancel]

/-- **An action with a basis of stable neighbourhoods of zero is uniformly equicontinuous.** -/
theorem uniformEquicontinuous_smul_of_hasBasis {G M : Type*} [AddGroup M] [UniformSpace M]
    [IsUniformAddGroup M] [DistribSMul G M] {ι : Type*} {p : ι → Prop} {s : ι → Set M}
    (hs : (𝓝 (0 : M)).HasBasis p s) (hinv : ∀ i, p i → ∀ (g : G), ∀ x ∈ s i, g • x ∈ s i) :
    UniformEquicontinuous fun g : G ↦ (g • · : M → M) := by
  refine (hs.uniformity_of_nhds_zero.uniformEquicontinuous_iff hs.uniformity_of_nhds_zero).2
    fun i hi ↦ ⟨i, hi, fun x y hxy g ↦ ?_⟩
  simpa only [Set.mem_ofPred_eq, ← smul_sub] using hinv i hi g _ hxy

/-- **Invariant neighbourhoods from small orbits.** Let a group act by homeomorphisms. If the orbits
of all points near `x` lie in `s`, then `x` has an invariant open neighbourhood contained in `s`:
the interior of the set of points whose orbit lies in `s`. For a jointly continuous action of a
compact monoid see `TauCeti.exists_isOpen_forall_smul_mem_subset`. -/
theorem exists_isOpen_forall_smul_mem_subset_of_eventually {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] {x : X} {s : Set X}
    (hs : ∀ᶠ y in 𝓝 x, ∀ g : G, g • y ∈ s) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ (∀ g : G, ∀ y ∈ W, g • y ∈ W) ∧ W ⊆ s := by
  refine ⟨interior {y | ∀ g : G, g • y ∈ s}, isOpen_interior, mem_interior_iff_mem_nhds.2 hs,
    fun g y hy ↦ ?_, fun y hy ↦ by simpa using interior_subset hy 1⟩
  rw [mem_interior_iff_mem_nhds] at hy ⊢
  have h := (continuous_const_smul g⁻¹).continuousAt (x := g • y)
  rw [ContinuousAt, inv_smul_smul] at h
  filter_upwards [h hy] with z hz k
  simpa [mul_smul] using hz (k * g)

/-- **Invariant neighbourhoods for a uniformly bounded action.** Let a group act by homeomorphisms
on a seminormed group with `‖g • x‖ ≤ C ‖x‖`. Then every neighbourhood of `0` contains an invariant
open neighbourhood of `0`. -/
theorem exists_isOpen_forall_smul_mem_subset_of_norm_smul_le {G X : Type*} [Group G]
    [SeminormedAddCommGroup X] [MulAction G X] [ContinuousConstSMul G X] {C : ℝ}
    (hC : ∀ (g : G) (x : X), ‖g • x‖ ≤ C * ‖x‖) {U : Set X} (hU : U ∈ 𝓝 0) :
    ∃ W : Set X, IsOpen W ∧ 0 ∈ W ∧ (∀ g : G, ∀ x ∈ W, g • x ∈ W) ∧ W ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hlim : Tendsto (fun x : X ↦ C * ‖x‖) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_norm).tendsto' _ _ (by simp)
  refine exists_isOpen_forall_smul_mem_subset_of_eventually ?_
  filter_upwards [hlim.eventually_lt_const hr] with x hx g
  exact hrU (mem_ball_zero_iff.2 ((hC g x).trans_lt hx))

end TauCeti
