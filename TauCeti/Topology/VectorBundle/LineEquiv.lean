/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic

import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Isomorphisms of line bundles from local frames

Let `E` and `E'` be topological vector bundles over `B` with model fibre a nontrivially normed field
`𝕜`, and `Φ b : E b →ₗ[𝕜] E' b` a family of linear maps of the fibres. Continuity of `Φ` on total
spaces is a local question, and for lines it is decided by a single frame on each side: if near
every point `b₀` the map `Φ` carries some section `σ` of `E`, continuous at `b₀` and nonzero there,
to a section `σ'` of `E'` continuous at `b₀`, then `Φ` is continuous on total spaces
(`TauCeti.VectorBundle.continuous_totalSpaceMk_of_eventually_apply_eq`). Indeed near `b₀` every
vector is `c • σ` with a coefficient `c` continuous on the total space, read off in a
trivialization, and `Φ` sends it to `c • σ'`. For a family of linear equivalences the same frames,
with the roles exchanged, show that the inverse is continuous
(`TauCeti.VectorBundle.continuous_totalSpaceMk_symm_of_eventually_apply_eq`), so `Φ` is an
isomorphism of line bundles.

This is how two line bundles are identified by clutching: over each set of an open cover one
exhibits a frame of each bundle and checks that the fibrewise map carries one to the other. It is
used to identify a complex line carrying a section with prescribed zeros with the line bundle of the
zero divisor (`TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine`).

## Main results

* `TauCeti.VectorBundle.continuous_totalSpaceMk_of_eventually_apply_eq`: a family of linear maps of
  lines carrying local frames to local frames is continuous on total spaces.
* `TauCeti.VectorBundle.continuous_totalSpaceMk_symm_of_eventually_apply_eq`: so is the inverse of a
  family of linear equivalences.
-/

public section

open Bundle Filter Topology

namespace TauCeti.VectorBundle

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] {E : B → Type*}
  [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace 𝕜 E)] [FiberBundle 𝕜 E] [VectorBundle 𝕜 𝕜 E]
variable {E' : B → Type*} [∀ b, AddCommGroup (E' b)] [∀ b, Module 𝕜 (E' b)]
  [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace 𝕜 E')] [FiberBundle 𝕜 E']
  [VectorBundle 𝕜 𝕜 E']

/-- **A map of line bundles carrying local frames to local frames is continuous.** Let `E` and `E'`
be vector bundles with model fibre `𝕜` and `Φ b : E b →ₗ[𝕜] E' b` linear maps. Suppose that near
every point `b₀` some section `σ` of `E`, continuous at `b₀` and nonzero there, is carried by `Φ`
to a section `σ'` of `E'` continuous at `b₀`. Then `Φ` is continuous on total spaces. -/
theorem continuous_totalSpaceMk_of_eventually_apply_eq (Φ : ∀ b, E b →ₗ[𝕜] E' b)
    (hΦ : ∀ b₀, ∃ σ : ∀ b, E b, ∃ σ' : ∀ b, E' b,
      ContinuousAt (fun b ↦ TotalSpace.mk' 𝕜 b (σ b)) b₀ ∧
      ContinuousAt (fun b ↦ TotalSpace.mk' 𝕜 b (σ' b)) b₀ ∧ σ b₀ ≠ 0 ∧
      ∀ᶠ b in 𝓝 b₀, Φ b (σ b) = σ' b) :
    Continuous fun v : TotalSpace 𝕜 E ↦ TotalSpace.mk' 𝕜 v.proj (Φ v.proj v.snd) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ ?_
  obtain ⟨σ, σ', hσ, hσ', hσ₀, hΦσ⟩ := hΦ v₀.proj
  set e := trivializationAt 𝕜 E v₀.proj
  have hb₀ : v₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hproj := (FiberBundle.continuous_proj 𝕜 E).continuousAt (x := v₀)
  -- Near `v₀` every vector is `c v • σ v.proj`, where `c v` is the ratio of the coordinates of `v`
  -- and of `σ v.proj` in the chart `e`; so `Φ` sends it to `c v • σ' v.proj`.
  have he : ContinuousAt e v₀ :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 hb₀))
  have hσe : ContinuousAt (fun b ↦ (e (TotalSpace.mk' 𝕜 b (σ b))).2) v₀.proj := by
    have he' : ContinuousAt e (TotalSpace.mk' 𝕜 v₀.proj (σ v₀.proj)) :=
      e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 hb₀))
    exact continuous_snd.continuousAt.comp
      (ContinuousAt.comp (f := fun b ↦ TotalSpace.mk' 𝕜 b (σ b)) (x := v₀.proj) he' hσ)
  have hσe₀ : (e (TotalSpace.mk' 𝕜 v₀.proj (σ v₀.proj))).2 ≠ 0 :=
    (e.snd_apply_ne_zero_iff 𝕜 (v := TotalSpace.mk' 𝕜 v₀.proj (σ v₀.proj)) hb₀).2 hσ₀
  set c : TotalSpace 𝕜 E → 𝕜 := fun v ↦ (e v).2 / (e (TotalSpace.mk' 𝕜 v.proj (σ v.proj))).2
  have hc : ContinuousAt c v₀ :=
    (continuous_snd.continuousAt.comp he).div (hσe.comp hproj) hσe₀
  have hev : ∀ᶠ v in 𝓝 v₀, v.snd = c v • σ v.proj ∧ Φ v.proj (σ v.proj) = σ' v.proj := by
    filter_upwards [hproj.eventually (e.open_baseSet.mem_nhds hb₀),
      hproj.eventually (hσe.eventually_ne hσe₀), hproj.eventually hΦσ] with v hv hv₀ hvΦ
    refine ⟨?_, hvΦ⟩
    rw [← e.symm_apply_apply_mk hv v.snd, ← e.symm_apply_apply_mk hv (c v • σ v.proj),
      e.snd_apply_mk_smul hv, smul_eq_mul, div_mul_cancel₀ _ hv₀]
  refine ContinuousAt.congr ((continuous_smul 𝕜 𝕜 E').continuousAt.comp
    (hc.prodMk (hσ'.comp hproj))) ?_
  filter_upwards [hev] with v ⟨hv, hvΦ⟩
  simp only [Function.comp_apply, TotalSpace.mk', hv, map_smul, hvΦ]

/-- **A family of linear equivalences of line bundles carrying local frames to local frames is an
isomorphism.** Under the hypotheses of
`TauCeti.VectorBundle.continuous_totalSpaceMk_of_eventually_apply_eq`, the inverse of a family of
linear equivalences `Φ b : E b ≃ₗ[𝕜] E' b` is continuous on total spaces as well. -/
theorem continuous_totalSpaceMk_symm_of_eventually_apply_eq (Φ : ∀ b, E b ≃ₗ[𝕜] E' b)
    (hΦ : ∀ b₀, ∃ σ : ∀ b, E b, ∃ σ' : ∀ b, E' b,
      ContinuousAt (fun b ↦ TotalSpace.mk' 𝕜 b (σ b)) b₀ ∧
      ContinuousAt (fun b ↦ TotalSpace.mk' 𝕜 b (σ' b)) b₀ ∧ σ b₀ ≠ 0 ∧
      ∀ᶠ b in 𝓝 b₀, Φ b (σ b) = σ' b) :
    Continuous fun v : TotalSpace 𝕜 E' ↦ TotalSpace.mk' 𝕜 v.proj ((Φ v.proj).symm v.snd) := by
  refine continuous_totalSpaceMk_of_eventually_apply_eq (fun b ↦ (Φ b).symm.toLinearMap)
    fun b₀ ↦ ?_
  obtain ⟨σ, σ', hσ, hσ', hσ₀, hΦσ⟩ := hΦ b₀
  refine ⟨σ', σ, hσ', hσ, ?_, hΦσ.mono fun b hb ↦ ?_⟩
  · rw [← hΦσ.self_of_nhds]
    exact (Φ b₀).map_ne_zero_iff.2 hσ₀
  · simp [← hb]

end TauCeti.VectorBundle
