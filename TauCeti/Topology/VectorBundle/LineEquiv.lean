/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.VectorBundle.Basic

import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Isomorphisms of line bundles from local frames

Let `E` be a topological vector bundle over `B` whose model fibre `F` has dimension one over a
nontrivially normed field `𝕜`, `E'` any topological vector bundle over `B`, and
`Φ b : E b →ₗ[𝕜] E' b` a family of linear maps of the fibres. Continuity of `Φ` on total spaces is a
local question, and since `E` is a line it is decided by a single local frame: if near every point
`b₀` the map `Φ` carries some section `σ` of `E`, continuous at `b₀` and nonzero there, to a section
`σ'` of `E'` continuous at `b₀`, then `Φ` is continuous on total spaces
(`TauCeti.VectorBundle.continuous_totalSpaceMk_of_eventually_apply_eq`). Indeed near `b₀` every
vector is `c • σ` with a coefficient `c` continuous on the total space, and `Φ` sends it to
`c • σ'`. For a family of continuous linear equivalences the inverse is then continuous as well
(`TauCeti.continuous_bundle_symm`), so `Φ` is an isomorphism of line bundles.

This is how two line bundles are identified by clutching: over each set of an open cover one
exhibits a frame of each bundle and checks that the fibrewise map carries one to the other. It is
used to identify a complex line carrying a section with prescribed zeros with the line bundle of the
zero divisor (`TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine`).

## Main results

* `TauCeti.VectorBundle.continuous_totalSpaceMk_of_eventually_apply_eq`: a family of linear maps
  out of a line bundle carrying local frames to continuous local sections is continuous on total
  spaces.
-/

public section

open Bundle Filter Topology

namespace TauCeti.VectorBundle

variable {𝕜 B F F' : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : B → Type*}
  [∀ b, AddCommGroup (E' b)] [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

/-- **A linear map out of a line bundle carrying a local frame to continuous sections is
continuous.** Let `E` be a vector bundle whose model fibre has dimension one, `E'` any vector
bundle, and `Φ b : E b →ₗ[𝕜] E' b` linear maps. Suppose that near every point `b₀` some section `σ`
of `E`, continuous at `b₀` and nonzero there, is carried by `Φ` to a section `σ'` of `E'` continuous
at `b₀`. Then `Φ` is continuous on total spaces. -/
theorem continuous_totalSpaceMk_of_eventually_apply_eq (hF : Module.finrank 𝕜 F = 1)
    (Φ : ∀ b, E b →ₗ[𝕜] E' b)
    (hΦ : ∀ b₀, ∃ σ : ∀ b, E b, ∃ σ' : ∀ b, E' b,
      ContinuousAt (fun b ↦ TotalSpace.mk' F b (σ b)) b₀ ∧
      ContinuousAt (fun b ↦ TotalSpace.mk' F' b (σ' b)) b₀ ∧ σ b₀ ≠ 0 ∧
      ∀ᶠ b in 𝓝 b₀, Φ b (σ b) = σ' b) :
    Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj (Φ v.proj v.snd) := by
  classical
  refine continuous_iff_continuousAt.2 fun v₀ ↦ ?_
  obtain ⟨σ, σ', hσ, hσ', hσ₀, hΦσ⟩ := hΦ v₀.proj
  have hproj := (FiberBundle.continuous_proj F E).continuousAt (x := v₀)
  -- Near `v₀` every vector is `c v • σ v.proj`, where `c v` is its coordinate along `σ v.proj`; so
  -- `Φ` sends it to `c v • σ' v.proj`.
  set c : TotalSpace F E → 𝕜 := fun v ↦
    if hv : σ v.proj ≠ 0 then lineCoord hF hv v.snd else 0
  have hev : ∀ᶠ v in 𝓝 v₀, v.snd = c v • σ v.proj ∧ Φ v.proj (σ v.proj) = σ' v.proj := by
    filter_upwards [hproj.eventually (hσ.eventually_section_ne_zero 𝕜 hσ₀),
      hproj.eventually hΦσ] with v hv hvΦ
    exact ⟨by simp only [c, dite_eq_left hv, lineCoord_smul_self], hvΦ⟩
  have hc : ContinuousAt c v₀ :=
    continuousAt_of_eventually_eq_smul (φ := fun v ↦ TotalSpace.mk' F v.proj (σ v.proj))
      (hσ.comp hproj) continuousAt_id (hev.mono fun v hv ↦ by simp [← hv.1]) hσ₀
  refine ContinuousAt.congr ((continuous_smul 𝕜 F' E').continuousAt.comp
    (hc.prodMk (hσ'.comp hproj))) ?_
  filter_upwards [hev] with v ⟨hv, hvΦ⟩
  simp only [Function.comp_apply, TotalSpace.mk', hv, map_smul, hvΦ]

end TauCeti.VectorBundle
