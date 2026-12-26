/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice
import TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity.LocallyNoetherian
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse

/-!
# Isogenies of complex abelian schemes on period lattices

An isogeny `f : A ⟶ B` of abelian schemes over `Spec ℂ` has a quasi-inverse `g : B ⟶ A`: both
composites are multiplication by the degree of `f`. On the period lattices, `f` is therefore
invertible up to a nonzero integer.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.exists_periodLatticeMap_comp_eq_zsmul`: an
  isogeny is invertible up to a nonzero integer on the period lattices.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {A B : AbelianScheme (Spec (.of ℂ))}

/-- An isogeny of complex abelian schemes is invertible up to a nonzero integer on the period
lattices. -/
theorem IsIsogeny.exists_periodLatticeMap_comp_eq_zsmul {f : A ⟶ B} (hf : IsIsogeny f) :
    ∃ (g : B ⟶ A) (m : ℤ), m ≠ 0 ∧ periodLatticeMap g ∘ₗ periodLatticeMap f = m • LinearMap.id ∧
      periodLatticeMap f ∘ₗ periodLatticeMap g = m • LinearMap.id := by
  have hf' := (isIsogeny_toAbelianVarietyFunctor_map_iff f).2 hf
  obtain ⟨g', h₁, h₂⟩ := hf'.exists_comp_eq_mulBy_deg
  have : (toAbelianVarietyFunctor (K := ℂ)).IsEquivalence := by
    rw [← fieldEquivalence_functor]
    infer_instance
  obtain ⟨g, rfl⟩ := (toAbelianVarietyFunctor (K := ℂ)).map_surjective g'
  have key {C : AbelianScheme (Spec (.of ℂ))} (n : ℤ) (u : C ⟶ C)
      (hu : toAbelianVarietyFunctor.map u = AbelianVariety.mulBy C.toAbelianVariety n) :
      periodLatticeMap u = n • LinearMap.id := by
    rw [← C.periodLatticeMap_mulBy n]
    -- Applied as terms: `C.toAbelianVariety.toOver` is `C.toOver` only after unfolding.
    exact congrArg _ <| toOverHom_injective <|
      (toOverHom_toAbelianVarietyFunctor_map u).symm.trans <|
        (congrArg AbelianVariety.Hom.toOverHom hu).trans <|
        (toOverHom_mulBy_toAbelianVariety C n).trans
          (toOverHom_homEquivIsMonHom_symm_apply ⟨C.mulBy n, inferInstance⟩).symm
  refine ⟨g, AbelianVariety.deg (toAbelianVarietyFunctor.map f),
    Int.natCast_ne_zero.2 (AbelianVariety.deg_pos hf').ne', ?_, ?_⟩
  · rw [← periodLatticeMap_comp]
    exact key _ _ ((Functor.map_comp _ _ _).trans h₁)
  · rw [← periodLatticeMap_comp]
    exact key _ _ ((Functor.map_comp _ _ _).trans h₂)

end TauCeti.AlgebraicGeometry.AbelianScheme
