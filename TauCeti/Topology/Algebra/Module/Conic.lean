/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Algebra.Module.Conic

/-!
# Topology of conic sets

Let `s` be a conic set (`TauCeti.IsConic`), a set invariant under multiplication by positive
scalars, in a topological module. This file proves that the closure, the interior and the
frontier of `s` are conic, and that the origin is attached to `s` as soon as `s` is nonempty:
the positive multiples `c • x` of a point `x ∈ s` tend to `0` as `c` decreases to `0`.

Consequently a nonempty closed conic set contains `0` (`TauCeti.IsConic.zero_mem`), so for closed
sets, invariance under all scalars (`MulAction.IsInvariantBlock`) is the same as being conic and
symmetric under negation (`IsClosed.isInvariantBlock_iff_isConic`). The origin is an interior
point of a conic set only when the set is the whole space
(`TauCeti.IsConic.zero_mem_interior_iff`).

The statements about the origin assume that `0` is approached by positive scalars, in the form
`(𝓝[>] (0 : 𝕜)).NeBot`; this holds for `ℝ` and for every linearly ordered field with the order
topology. Some such hypothesis is needed: on `ℝ` with the discrete topology, the set `(0, ∞)` is
conic, nonempty and closed, and does not contain `0`.
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace TauCeti

variable {𝕜 M : Type*} [TopologicalSpace M] {s : Set M}

section ConstSMul

variable [Zero 𝕜] [LT 𝕜] [SMul 𝕜 M] [ContinuousConstSMul 𝕜 M]

/-- The closure of a conic set is conic. -/
theorem IsConic.closure (h : IsConic 𝕜 s) : IsConic 𝕜 (_root_.closure s) :=
  isConic_iff.2 fun c hc _ hx ↦
    map_mem_closure (continuous_const_smul c) hx fun _ hy ↦ h.smul_mem hc hy

end ConstSMul

/-- The interior of a conic set is conic. -/
theorem IsConic.interior [GroupWithZero 𝕜] [Preorder 𝕜] [MulAction 𝕜 M]
    [ContinuousConstSMul 𝕜 M] (h : IsConic 𝕜 s) : IsConic 𝕜 (_root_.interior s) :=
  isConic_iff.2 fun _ hc _ hx ↦ interior_maximal
    (smul_set_subset_iff.2 fun _ hy ↦ h.smul_mem hc (interior_subset hy))
    (isOpen_interior.smul₀ hc.ne') (smul_mem_smul_set hx)

/-- Over a linearly ordered semifield, the frontier of a conic set is conic. -/
theorem IsConic.frontier [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [MulAction 𝕜 M]
    [ContinuousConstSMul 𝕜 M] (h : IsConic 𝕜 s) : IsConic 𝕜 (_root_.frontier s) := by
  rw [frontier_eq_closure_inter_closure]
  exact h.closure.inter h.compl.closure

section ZeroMem

variable [TopologicalSpace 𝕜]

/-- A nonempty conic set has `0` in its closure: the positive multiples `c • x` of a point of the
set tend to `0` as `c` decreases to `0`. -/
theorem IsConic.zero_mem_closure [Zero 𝕜] [Preorder 𝕜] [(𝓝[>] (0 : 𝕜)).NeBot] [Zero M]
    [SMulWithZero 𝕜 M] [ContinuousSMul 𝕜 M] (h : IsConic 𝕜 s) (hne : s.Nonempty) :
    (0 : M) ∈ _root_.closure s := by
  obtain ⟨x, hx⟩ := hne
  have hlim : Tendsto (fun c : 𝕜 ↦ c • x) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : 𝕜) 0 (zero_smul 𝕜 x)).mono_left
      nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun _ hc ↦ h.smul_mem hc hx)

/-- A nonempty closed conic set contains `0`. -/
theorem IsConic.zero_mem [Zero 𝕜] [Preorder 𝕜] [(𝓝[>] (0 : 𝕜)).NeBot] [Zero M]
    [SMulWithZero 𝕜 M] [ContinuousSMul 𝕜 M] (h : IsConic 𝕜 s) (hs : IsClosed s)
    (hne : s.Nonempty) : (0 : M) ∈ s :=
  hs.closure_subset (h.zero_mem_closure hne)

/-- The origin is an interior point of a conic set only when the set is the whole space: otherwise
the complement is a nonempty conic set, with `0` in its closure. -/
theorem IsConic.zero_mem_interior_iff [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [(𝓝[>] (0 : 𝕜)).NeBot] [Zero M] [MulActionWithZero 𝕜 M] [ContinuousSMul 𝕜 M]
    (h : IsConic 𝕜 s) : (0 : M) ∈ _root_.interior s ↔ s = univ := by
  refine ⟨fun h0 ↦ ?_, fun hs ↦ by simp [hs]⟩
  by_contra hs
  have h0c := h.compl.zero_mem_closure (nonempty_compl.2 hs)
  rw [closure_compl] at h0c
  exact h0c h0

/-- A closed set is invariant under all scalars exactly when it is conic and symmetric under
negation: nonemptiness and closedness put `0` in it. -/
theorem _root_.IsClosed.isInvariantBlock_iff_isConic [Ring 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    [(𝓝[>] (0 : 𝕜)).NeBot] [AddCommGroup M] [Module 𝕜 M] [ContinuousSMul 𝕜 M] (hs : IsClosed s) :
    MulAction.IsInvariantBlock 𝕜 s ↔ IsConic 𝕜 s ∧ ∀ x ∈ s, -x ∈ s := by
  rw [TauCeti.isInvariantBlock_iff_isConic]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, h.1.zero_mem hs⟩⟩

end ZeroMem

end TauCeti
