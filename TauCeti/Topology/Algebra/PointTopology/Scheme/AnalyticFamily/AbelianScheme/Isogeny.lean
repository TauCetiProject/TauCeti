/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.QuasiInverse
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme.Isogeny
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Tangent.Space

/-!
# Isogenies of complex abelian schemes on period lattices

An isogeny `f : A ⟶ B` of abelian schemes over `Spec ℂ` has a quasi-inverse `g : B ⟶ A`: both
composites are multiplication by the degree of `f`. On the period lattices, `f` is therefore
invertible up to a nonzero integer. The `ℂ`-linear lift of `f` to the uniformising spaces is an
isomorphism. It carries the period lattice of `A` into the period lattice of `B`, and its index
there is the order `deg f` of the kernel of `A(ℂ) → B(ℂ)`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.exists_periodLatticeMap_comp_eq_deg_zsmul`: an
  isogeny is invertible up to its degree on the period lattices.
* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.linearLift_bijective`: the `ℂ`-linear lift of
  an isogeny to uniformising spaces is bijective.
* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.relIndex_periodLattice_eq_deg`: the index of
  the period lattices under an isogeny is its degree.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B : AbelianScheme (Spec (.of ℂ))}

/-- An isogeny of complex abelian schemes is invertible up to its degree, a positive integer, on the
period lattices. -/
theorem IsIsogeny.exists_periodLatticeMap_comp_eq_deg_zsmul {f : A ⟶ B} (hf : IsIsogeny f) :
    ∃ g : B ⟶ A,
      periodLatticeMap g ∘ₗ periodLatticeMap f =
        (AbelianVariety.deg (toAbelianVarietyHom f) : ℤ) • LinearMap.id ∧
      periodLatticeMap f ∘ₗ periodLatticeMap g =
        (AbelianVariety.deg (toAbelianVarietyHom f) : ℤ) • LinearMap.id := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_toOverHom_comp_eq_mulBy_deg
  refine ⟨g, ?_, ?_⟩
  · rw [← periodLatticeMap_comp, periodLatticeMap_eq_zsmul_iff, h₁]
  · rw [← periodLatticeMap_comp, periodLatticeMap_eq_zsmul_iff, h₂]

/-- **The linear lift of an isogeny is bijective**, for any uniformisations of the two complex
abelian schemes, since the tangent map of an isogeny is bijective in characteristic zero. -/
theorem IsIsogeny.linearLift_bijective {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)}
    {e' : V' →+ Additive (Points (R := ℂ) B.toOver.hom)} {f : A ⟶ B} (hf : IsIsogeny f)
    (h : IsUniformization e) (h' : IsUniformization e') :
    Function.Bijective (h.linearLift h' (toOverHom f)) := by
  have hF : h.linearLift h' (toOverHom f) = (toAbelianVarietyTangentSpaceEquiv h').symm ∘
      AbelianVariety.tangentSpaceMap (toAbelianVarietyHom f) ∘
        toAbelianVarietyTangentSpaceEquiv h := funext fun v ↦ by
    rw [Function.comp_apply, Function.comp_apply, LinearEquiv.eq_symm_apply,
      toAbelianVarietyTangentSpaceEquiv_linearLift]
  have hd := AbelianVariety.tangentSpaceMap_bijective_of_natCast_deg_ne_zero (K := ℂ)
    (Nat.cast_ne_zero.2 (AbelianVariety.deg_pos ((isIsogeny_toAbelianVarietyHom_iff f).2 hf)).ne')
  rw [hF]
  exact (LinearEquiv.bijective _).comp (hd.comp (LinearEquiv.bijective _))

/-- **The index of the period lattices under an isogeny is its degree**: the period lattice of `A`
has index `deg f` in the preimage of the period lattice of `B` under the `ℂ`-linear lift of `f` to
the uniformising spaces. -/
theorem IsIsogeny.relIndex_periodLattice_eq_deg {f : A ⟶ B} (hf : IsIsogeny f) :
    A.periodLattice.toAddSubgroup.relIndex
        (B.periodLattice.comap ((A.isUniformization_uniformization.linearLift
          B.isUniformization_uniformization (toOverHom f)).restrictScalars ℤ)).toAddSubgroup =
      AbelianVariety.deg (toAbelianVarietyHom f) := by
  have := ((isIsogeny_toAbelianVarietyHom_iff f).2 hf).etale_of_charZero
  have h : (B.periodLattice.comap ((A.isUniformization_uniformization.linearLift
      B.isUniformization_uniformization (toOverHom f)).restrictScalars ℤ)).toAddSubgroup =
      B.uniformization.ker.comap (A.isUniformization_uniformization.linearLift
        B.isUniformization_uniformization (toOverHom f)).toAddMonoidHom := by
    ext v
    simp [mem_periodLattice_iff]
  rw [h, AddSubgroup.toIntSubmodule_toAddSubgroup, IsUniformization.relIndex_ker_linearLift,
    hf.natCard_ker_mapMonoidHom_eq_deg ℂ]

end TauCeti.AlgebraicGeometry.AbelianScheme
