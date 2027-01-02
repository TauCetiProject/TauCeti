/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.ExtendFrom
import TauCeti.Topology.Connected.Basic

/-!
# Extending lifts through closed maps over a closed discrete set

Let `K` be a Hausdorff space, `v : K → Y` a closed map and `w : X → Y` a continuous map. Let `φ`
be a continuous lift of `w` through `v` defined off a closed discrete subset of `X`. If at every
removed point `x` the fibre `v⁻¹(w x)` is finite and `x` has arbitrarily small neighbourhoods which
stay connected when `x` is removed, then the continuous extension of `φ` is a continuous lift of
`w` on all of `X` (`TauCeti.continuous_extendFrom_and_comp_extendFrom_eq`).

Near a removed point `x` the lift tends to the finite fibre `v⁻¹(w x)`, because `v` is closed. By
the connectedness hypothesis it tends to a single point of the fibre
(`Filter.Tendsto.exists_mem_tendsto_nhds`). Since only isolated points are removed, this limit
makes the extension continuous at `x`; no regularity of `K` is needed.

The connectedness hypothesis holds on manifolds modelled on a real normed space of dimension
greater than one (`TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton`), hence on Riemann
surfaces, where the extension of a holomorphic lift is holomorphic by the removable singularity
theorem. It is used for maps of Riemann surfaces into a common image and for lifting
homeomorphisms of glued nodal curves to their normalizations. The dense-domain extension theorem
`Dense.continuous_extend_and_comp_eq_of_totallyDisconnected_fibers` is used to extend maps between
unbranched parts of topological branched covers of the sphere.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **A lift through a closed map extends over a closed discrete set.** Let `K` be a Hausdorff
space, `v : K → Y` a closed map, `w : X → Y` continuous and `A` a codiscrete subset of `X`. Suppose
that every point `x ∉ A` has arbitrarily small neighbourhoods `V` with `V \ {x}` connected, and that
the fibre `v⁻¹(w x)` is finite. If `φ : X → K` is continuous on `A`, with `v ∘ φ = w` on `A`, then
its extension `extendFrom A φ` is continuous and satisfies `v ∘ extendFrom A φ = w` everywhere. -/
theorem continuous_extendFrom_and_comp_extendFrom_eq {X K Y : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [T2Space K] [TopologicalSpace Y] {v : K → Y} (hvc : IsClosedMap v)
    {w : X → Y} (hw : Continuous w) {A : Set X} (hA : A ∈ codiscrete X)
    (hX : ∀ x ∉ A, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}))
    (hfib : ∀ x ∉ A, (v ⁻¹' {w x}).Finite) {φ : X → K} (hφ : ContinuousOn φ A)
    (h : EqOn (v ∘ φ) w A) : Continuous (extendFrom A φ) ∧ v ∘ extendFrom A φ = w := by
  have hAx (x : X) : A ∈ 𝓝[≠] x := mem_codiscrete_iff_forall_mem_nhdsNE.1 hA x
  have hAo : IsOpen A := (mem_codiscrete'.1 hA).1
  have heq : EqOn (extendFrom A φ) φ A := extendFrom_extends hφ
  -- At a removed point the lift has a limit in the fibre, which is the value of the extension.
  have key (x : X) (hx : x ∉ A) : ∃ a, v a = w x ∧ Tendsto φ (𝓝[A] x) (𝓝 a) ∧
      extendFrom A φ x = a := by
    have hAeq : 𝓝[A] x = 𝓝[≠] x :=
      le_antisymm (nhdsWithin_mono x fun z hz ↦ ne_of_mem_of_not_mem hz hx)
        (nhdsWithin_le_iff.2 (hAx x))
    -- Every punctured neighbourhood contains a connected one inside `A`.
    have hsmall (s : Set X) (hs : s ∈ 𝓝[≠] x) : ∃ t ∈ 𝓝[≠] x, t ⊆ s ∩ A ∧ IsConnected t := by
      obtain ⟨V, hVx, hVs, hV⟩ := hX x hx _ (insert_mem_nhds_iff.2 (inter_mem hs (hAx x)))
      exact ⟨V \ {x}, sdiff_mem_nhdsWithin_compl hVx _, fun z hz ↦ (hVs hz.1).resolve_left hz.2,
        hV⟩
    have hne : (𝓝[≠] x).NeBot := forall_mem_nonempty_iff_neBot.1 fun s hs ↦ by
      obtain ⟨t, -, hts, ht⟩ := hsmall s hs
      exact ht.nonempty.mono (hts.trans inter_subset_left)
    -- The lift tends to the finite fibre since `v` is closed, hence to one point of it.
    have hfibre : Tendsto φ (𝓝[≠] x) (𝓝ˢ (v ⁻¹' {w x})) :=
      (tendsto_comap_iff.2 ((hw.continuousAt.mono_left nhdsWithin_le_nhds).congr'
        (mem_of_superset (hAx x) fun z hz ↦ (h hz).symm))).mono_right hvc.comap_nhds_le
    obtain ⟨a, ha, hφa⟩ := hfibre.exists_mem_tendsto_nhds (hfib x hx) fun s hs ↦ by
      obtain ⟨t, ht, hts, htc⟩ := hsmall s hs
      exact ⟨t, ht, hts.trans inter_subset_left,
        htc.isPreconnected.image φ (hφ.mono (hts.trans inter_subset_right))⟩
    rw [← hAeq] at hφa hne
    exact ⟨a, ha, hφa, extendFrom_eq (mem_closure_iff_nhdsWithin_neBot.2 hne) hφa⟩
  refine ⟨continuous_iff_continuousAt.2 fun x ↦ ?_, funext fun x ↦ ?_⟩
  · by_cases hx : x ∈ A
    · exact (hφ.continuousAt (hAo.mem_nhds hx)).congr
        (mem_of_superset (hAo.mem_nhds hx) fun z hz ↦ (heq hz).symm)
    -- Near `x` there are only `x` itself and points of `A`.
    obtain ⟨a, -, hφa, hxa⟩ := key x hx
    rw [ContinuousAt, ← nhdsWithin_eq_nhds.2 (insert_mem_nhds_iff.2 (hAx x)), nhdsWithin_insert,
      hxa]
    exact tendsto_sup.2 ⟨hxa ▸ tendsto_pure_nhds _ _,
      hφa.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (heq hz).symm)⟩
  · by_cases hx : x ∈ A
    · exact (congrArg v (heq hx)).trans (h hx)
    obtain ⟨a, hva, -, hxa⟩ := key x hx
    rw [Function.comp_apply, hxa, hva]

end TauCeti
