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
# Smooth compatibility of PL structures on surfaces

A two-dimensional PL structure is compatible with a smooth half-plane atlas if a finite smooth
triangulation compares to the displayed triangulation by a PL homeomorphism. Postcomposing both
triangulations with a diffeomorphism gives the same comparison homeomorphism.

## Main declarations

* `TauCeti.PLStructure.Compatible` defines compatibility with the given atlas.
* `TauCeti.PLStructure.Compatible.map` transports compatibility along a diffeomorphism.
-/

public section

open _root_.AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped Manifold ContDiff

namespace TauCeti.PLStructure

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- A PL structure `s` is compatible if some finite smooth triangulation `g` has a comparison
homeomorphism `g.trans s.e.symm` that is PL in both directions in barycentric coordinates. -/
@[expose] def Compatible (s : PLStructure M 2) : Prop :=
  ∃ (κ : Type u) (_ : Finite κ) (L : AbstractSimplicialComplex κ) (g : Realization L ≃ₜ M),
    IsSmoothTriangulation (𝓡∂ 2) ∞ g ∧ IsPLHomeomorph (g.trans s.e.symm)

/-- A diffeomorphism transports a compatible PL structure to a compatible PL structure. -/
theorem Compatible.map {s : PLStructure M 2} (hs : s.Compatible)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ N) : (s.map Φ.toHomeomorph).Compatible := by
  obtain ⟨κ, hκ, L, g, hg, hPL⟩ := hs
  refine ⟨κ, hκ, L, g.trans Φ.toHomeomorph, hg.trans_diffeomorph Φ le_rfl (by simp), ?_⟩
  rw [map_e]
  change IsPLHomeomorph (L := s.K)
    ((g.trans Φ.toHomeomorph).trans (s.e.trans Φ.toHomeomorph).symm)
  have hcomparison :
      (g.trans Φ.toHomeomorph).trans (s.e.trans Φ.toHomeomorph).symm = g.trans s.e.symm :=
    Homeomorph.ext fun x => by
      simp only [Homeomorph.trans_apply, Homeomorph.symm_trans_apply, Homeomorph.symm_apply_apply]
  rw [hcomparison]
  exact hPL

end TauCeti.PLStructure
