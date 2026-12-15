/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Uniform control of translates

Compact support permits uniform estimates over the whole space, including
the part of a trajectory that leaves a fixed compact set.
-/

public section

open Filter Set
open scoped Topology

namespace HasCompactSupport

variable {G X : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

section Translates

variable {E : Type*} [UniformSpace E] [Zero E] {f : X → E}

/-- Translates of a compactly supported continuous function converge uniformly
as the translating element varies. -/
theorem tendstoUniformly_smul (hk : HasCompactSupport f)
    (hf : Continuous f) (g : G) :
    TendstoUniformly (fun h : G ↦ fun x ↦ f (h • x)) (fun x ↦ f (g • x)) (𝓝 g) := by
  intro t ht
  obtain ⟨s, ⟨hs, ho, hsymm⟩, hst : s ⊆ t⟩ :=
    uniformity_hasBasis_open_symmetric.mem_iff.mp ht
  have hop : IsOpen {p : G × X | (f p.2, f (p.1 • p.2)) ∈ s} :=
    ho.preimage ((hf.comp continuous_snd).prodMk (hf.comp (continuous_fst.smul continuous_snd)))
  have hsub : {(1 : G)} ×ˢ tsupport f ⊆ {p : G × X | (f p.2, f (p.1 • p.2)) ∈ s} := by
    rintro ⟨h, x⟩ ⟨rfl : h = 1, _⟩
    simp only [mem_ofPred_eq, one_smul]
    exact refl_mem_uniformity hs
  obtain ⟨U, V, hu, _, h1, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hk.isCompact hop hsub
  have H {a : G} {x : X} (ha : a ∈ U) (hx : x ∈ tsupport f) :
      (f x, f (a • x)) ∈ s := huv (a := (a, x)) ⟨ha, hv hx⟩
  have hu' : U ∈ 𝓝 (1 : G) := hu.mem_nhds (h1 rfl)
  have hL : Tendsto (fun h ↦ h * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 g)).mul_const g⁻¹
  have hR : Tendsto (fun h ↦ g * h⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 g)).inv.const_mul g
  filter_upwards [hL hu', hR hu'] with h hL' hR' x
  apply hst
  by_cases hx : g • x ∈ tsupport f
  · simpa [mul_smul] using H hL' hx
  by_cases hy : h • x ∈ tsupport f
  · simpa [mul_smul] using SetRel.symm s (H hR' hy)
  rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]
  exact refl_mem_uniformity hs

end Translates

variable {E : Type*} [PseudoMetricSpace E] [Zero E] {f : X → E}

/-- A translate close to a fixed translate stays uniformly close when the
fixed translate is scaled by a monoid element that tends to the identity. -/
theorem eventually_dist_smul_le {M : Type*} [Monoid M] [TopologicalSpace M]
    [MulAction M E] [ContinuousSMul M E]
    (hk : HasCompactSupport f) (hf : Continuous f)
    {ι : Type*} {l : Filter ι} {g : G} {h : ι → G} {w : ι → M}
    (hh : Tendsto h l (𝓝 g)) (hw : Tendsto w l (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x, dist (f (h i • x)) (w i • f (g • x)) ≤ ε := by
  have ho : IsOpen {p : M × E | dist p.2 (p.1 • p.2) < ε / 2} :=
    isOpen_lt (continuous_snd.dist (continuous_fst.smul continuous_snd)) continuous_const
  have hs : {(1 : M)} ×ˢ range f ⊆ {p : M × E | dist p.2 (p.1 • p.2) < ε / 2} := by
    rintro ⟨m, y⟩ ⟨rfl : m = 1, _⟩
    simpa using half_pos hε
  obtain ⟨U, V, hu, _, h1, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (hk.isCompact_range hf) ho hs
  have hlim := hk.tendstoUniformly_smul hf g
  filter_upwards [hh.eventually (Metric.tendstoUniformly_iff.mp hlim _ (half_pos hε)),
    hw (hu.mem_nhds (h1 rfl))] with i hi hi' x
  have hdist : dist (f (g • x)) (w i • f (g • x)) < ε / 2 :=
    huv (a := (w i, f (g • x))) ⟨hi', hv (mem_range_self _)⟩
  apply (dist_triangle _ (f (g • x)) _).trans
  rw [dist_comm (f (h i • x))]
  exact (add_le_add (hi x).le hdist.le).trans (add_halves ε).le

end HasCompactSupport
