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
import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme.AbelianVariety

/-!
# Isogenies of complex abelian schemes on period lattices

An isogeny `f : A ⟶ B` of abelian schemes over `Spec ℂ` has a quasi-inverse `g : B ⟶ A`: both
composites are multiplication by the degree of `f`. On the period lattices, `f` is therefore
invertible up to a nonzero integer. The `ℂ`-linear lift of `f` to the uniformising spaces carries
the period lattice of `A` into the period lattice of `B`, and its index there is the order `deg f`
of the kernel of `A(ℂ) → B(ℂ)`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.exists_periodLatticeMap_comp_eq_deg_zsmul`: an
  isogeny is invertible up to its degree on the period lattices.
* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.natCard_ker_mapMonoidHom_eq_deg`: the kernel of
  an isogeny on complex points has `deg f` elements.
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

/-- **The kernel of an isogeny on complex points** has as many elements as the degree. -/
theorem IsIsogeny.natCard_ker_mapMonoidHom_eq_deg {f : A ⟶ B} (hf : IsIsogeny f) :
    Nat.card (mapMonoidHom (R := ℂ) (toOverHom f)).ker =
      AbelianVariety.deg (toAbelianVarietyHom f) := by
  have hf' := (isIsogeny_toAbelianVarietyHom_iff f).2 hf
  have := hf'.etale_of_charZero
  rw [← hf'.natCard_ker_eq_deg ℂ]
  refine (Nat.card_congr (Equiv.subtypeEquiv
    (Additive.ofMul.trans ((A.pointsEquiv ℂ).toEquiv.trans Additive.toMul)) fun P ↦ ?_)).symm
  -- The identification of the points is natural in `f`, so it matches the two kernels.
  have key : AbelianVariety.Points.mapHom ℂ (toAbelianVarietyHom f) (.ofMul P) = 0 ↔
      (mapMonoidHom (R := ℂ) (toOverHom f)).toAdditive (A.pointsEquiv ℂ (.ofMul P)) = 0 := by
    rw [← pointsEquiv_mapHom, EmbeddingLike.map_eq_zero_iff (f := B.pointsEquiv ℂ)]
  rw [← toMul_eq_one, AbelianVariety.Points.toMul_mapHom, toMul_ofMul,
    MonoidHom.toAdditive_apply_apply, ofMul_eq_zero] at key
  simpa only [MonoidHom.mem_ker, IsMonHom.monoidHom_apply, Equiv.trans_apply,
    AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv] using key

/-- **The index of the period lattices under an isogeny is its degree**: the period lattice of `A`
has index `deg f` in the preimage of the period lattice of `B` under the `ℂ`-linear lift of `f` to
the uniformising spaces. -/
theorem IsIsogeny.relIndex_periodLattice_eq_deg {f : A ⟶ B} (hf : IsIsogeny f) :
    A.periodLattice.toAddSubgroup.relIndex
        (B.periodLattice.comap ((A.isUniformization_uniformization.linearLift
          B.isUniformization_uniformization (toOverHom f)).restrictScalars ℤ)).toAddSubgroup =
      AbelianVariety.deg (toAbelianVarietyHom f) := by
  have h : (B.periodLattice.comap ((A.isUniformization_uniformization.linearLift
      B.isUniformization_uniformization (toOverHom f)).restrictScalars ℤ)).toAddSubgroup =
      B.uniformization.ker.comap (A.isUniformization_uniformization.linearLift
        B.isUniformization_uniformization (toOverHom f)).toAddMonoidHom := by
    ext v
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, LinearMap.restrictScalars_apply,
      mem_periodLattice_iff, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
      AddMonoidHom.mem_ker]
  rw [h, AddSubgroup.toIntSubmodule_toAddSubgroup, IsUniformization.relIndex_ker_linearLift,
    hf.natCard_ker_mapMonoidHom_eq_deg]

end TauCeti.AlgebraicGeometry.AbelianScheme
