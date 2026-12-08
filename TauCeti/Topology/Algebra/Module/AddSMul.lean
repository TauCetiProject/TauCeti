/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Moving a short time along a direction

In a topological module `E` over a topological semiring `R` (more generally, whenever
`0 • w = 0`, scalar multiplication is continuous and addition is continuous in each argument), the
point `b + t • w` tends to `b` as `t` tends to `0`, also within any set of times such as
`Set.Ioi 0`. This is the limit used to approach a point along a ray. Over a linearly ordered
semiring with the order topology, every short enough initial segment `[0, σ] • w` of the ray along
`w` lies in a given neighbourhood of `0` (`TauCeti.eventually_nhdsGT_forall_Icc_smul_mem`).
-/

public section

open Filter Set Topology

namespace TauCeti

/-- Moving from `b` in the direction `w` for a short time, taken in any set `s` of times, stays
close to `b`. -/
theorem tendsto_add_smul_nhdsWithin_zero {R E : Type*} [Zero R] [TopologicalSpace R]
    [AddZeroClass E] [TopologicalSpace E] [SeparatelyContinuousAdd E] [SMulWithZero R E]
    [ContinuousSMul R E]
    (s : Set R) (b w : E) : Tendsto (fun t : R => b + t • w) (𝓝[s] 0) (𝓝 b) :=
  tendsto_nhdsWithin_of_tendsto_nhds <| by
    have h : Tendsto (fun t : R => t • w) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : R))).smul_const w
    simpa [Function.comp_def] using
      ((SeparatelyContinuousAdd.continuous_const_add (a := b)).tendsto 0).comp h

/-- For a neighbourhood `s` of `0`, every short enough initial segment `[0, σ] • w` of the ray
along `w` lies in `s`. -/
theorem eventually_nhdsGT_forall_Icc_smul_mem {R E : Type*} [Semiring R] [LinearOrder R]
    [NoMaxOrder R] [TopologicalSpace R] [OrderTopology R] [AddCommMonoid E] [TopologicalSpace E]
    [Module R E] [ContinuousSMul R E] {s : Set E} (hs : s ∈ 𝓝 (0 : E)) (w : E) :
    ∀ᶠ σ in 𝓝[>] (0 : R), ∀ τ ∈ Icc 0 σ, τ • w ∈ s := by
  have h : Tendsto (fun τ : R ↦ τ • w) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : R))).smul_const w
  obtain ⟨b, hb, hbs⟩ := exists_Ico_subset_of_mem_nhds (h hs) (exists_gt 0)
  filter_upwards [Ioo_mem_nhdsGT hb] with σ hσ τ hτ
  exact hbs ⟨hτ.1, hτ.2.trans_lt hσ.2⟩

end TauCeti
