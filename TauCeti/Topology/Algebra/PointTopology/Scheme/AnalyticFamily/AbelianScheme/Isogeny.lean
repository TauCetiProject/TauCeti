/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice
import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.QuasiInverse

/-!
# Isogenies of complex abelian schemes on period lattices

An isogeny `f : A ⟶ B` of abelian schemes over `Spec ℂ` has a quasi-inverse `g : B ⟶ A`: both
composites are multiplication by the degree of `f`. On the period lattices, `f` is therefore
invertible up to a nonzero integer.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.exists_periodLatticeMap_comp_eq_deg_zsmul`: an
  isogeny is invertible up to its degree on the period lattices.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {A B : AbelianScheme (Spec (.of ℂ))}

/-- An isogeny of complex abelian schemes is invertible up to its degree, a positive integer, on the
period lattices. -/
theorem IsIsogeny.exists_periodLatticeMap_comp_eq_deg_zsmul {f : A ⟶ B} (hf : IsIsogeny f) :
    ∃ g : B ⟶ A,
      periodLatticeMap g ∘ₗ periodLatticeMap f =
        (AbelianVariety.deg (toAbelianVarietyFunctor.map f) : ℤ) • LinearMap.id ∧
      periodLatticeMap f ∘ₗ periodLatticeMap g =
        (AbelianVariety.deg (toAbelianVarietyFunctor.map f) : ℤ) • LinearMap.id := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_toOverHom_comp_eq_mulBy_deg
  refine ⟨g, ?_, ?_⟩
  · rw [← periodLatticeMap_comp, periodLatticeMap_eq_zsmul_iff, h₁]
  · rw [← periodLatticeMap_comp, periodLatticeMap_eq_zsmul_iff, h₂]

end TauCeti.AlgebraicGeometry.AbelianScheme
