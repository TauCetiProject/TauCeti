/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL.Coords
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
public import TauCeti.Topology.PL.Structure

/-!
# Smooth compatibility of PL structures

A PL structure on a smooth manifold, possibly with boundary, is compatible with the given atlas
if a finite smooth triangulation compares to the displayed triangulation by a PL homeomorphism.
Postcomposing both triangulations with a diffeomorphism preserves the comparison homeomorphism.

## Main declarations

* `TauCeti.PLStructure.Compatible` defines compatibility with the given atlas.
* `TauCeti.PLStructure.compatible_iff` characterizes compatibility by the existence of a finite
  smooth triangulation with a PL comparison homeomorphism.
* `TauCeti.PLStructure.Compatible.map` transports compatibility along a diffeomorphism.
-/

public section

open _root_.AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped Manifold ContDiff

namespace TauCeti.PLStructure

universe u

variable {d : ℕ} [NeZero d] {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) N]

/-- A PL structure `s` is compatible if some finite smooth triangulation `g` has a comparison
homeomorphism `g.trans s.e.symm` that is PL in both directions in barycentric coordinates. -/
structure Compatible [IsManifold (𝓡∂ d) ∞ M] (s : PLStructure M d) : Prop where
  private mk ::
  /-- A finite smooth triangulation with a PL comparison homeomorphism. -/
  private exists_smoothTriangulation :
    ∃ (κ : Type u) (_ : Finite κ) (L : AbstractSimplicialComplex κ) (g : Realization L ≃ₜ M),
      IsSmoothTriangulation (𝓡∂ d) ∞ g ∧ IsPLHomeomorph (g.trans s.e.symm)

/-- The witness characterization of compatibility with the given smooth atlas. -/
theorem compatible_iff [IsManifold (𝓡∂ d) ∞ M] {s : PLStructure M d} :
    s.Compatible ↔
      ∃ (κ : Type u) (_ : Finite κ) (L : AbstractSimplicialComplex κ) (g : Realization L ≃ₜ M),
        IsSmoothTriangulation (𝓡∂ d) ∞ g ∧ IsPLHomeomorph (g.trans s.e.symm) :=
  ⟨fun h => h.exists_smoothTriangulation, fun h => ⟨h⟩⟩

/-- A diffeomorphism transports a compatible PL structure to a compatible PL structure. -/
theorem Compatible.map [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ N]
    {s : PLStructure M d} (hs : s.Compatible)
    (Φ : M ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ N) : (s.map Φ.toHomeomorph).Compatible := by
  obtain ⟨κ, hκ, L, g, hg, hPL⟩ := compatible_iff.mp hs
  refine compatible_iff.mpr
    ⟨κ, hκ, L, g.trans Φ.toHomeomorph, hg.trans_diffeomorph Φ le_rfl (by simp), ?_⟩
  have hcomparison :
      (g.trans Φ.toHomeomorph).trans (s.e.trans Φ.toHomeomorph).symm = g.trans s.e.symm :=
    Homeomorph.ext fun x => by
      simp only [Homeomorph.trans_apply, Homeomorph.symm_trans_apply, Homeomorph.symm_apply_apply]
  rw [map_e]
  -- `PLStructure.map` preserves the target complex by definition.
  exact hcomparison.symm ▸ hPL

end TauCeti.PLStructure
