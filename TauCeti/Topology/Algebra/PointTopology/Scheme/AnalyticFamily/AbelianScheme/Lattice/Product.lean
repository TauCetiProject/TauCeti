/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Tangent.Space

/-!
# The period lattice of a product of complex abelian schemes

Let `A` and `B` be abelian schemes over `Spec ℂ`. The lifts of the two projections of `A × B` to the
uniformising spaces identify the uniformising space of `A × B` with the product of those of `A` and
`B`, and the period lattice of `A × B` with the product of the period lattices.

## Main results

The names are in the namespace `TauCeti.AlgebraicGeometry.AbelianScheme`.

* `prod_point_eq_one_iff`: a complex point of `A × B` is trivial exactly when its projections are.
* `exists_linearEquiv_periodLattice_prod`: the identification of the uniformising spaces, which
  matches the period lattices and is compatible with the tangent maps of the projections.
-/

public section

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B : AbelianScheme (Spec (.of ℂ))}

/-- A complex point of a product is trivial exactly when its two projections are. -/
theorem prod_point_eq_one_iff (x : Points (R := ℂ) (A.prod B).toOver.hom) :
    x = 1 ↔ mapMonoidHom (R := ℂ) (toOverHom (prod.fst A B)) x = 1 ∧
      mapMonoidHom (R := ℂ) (toOverHom (prod.snd A B)) x = 1 := by
  refine ⟨fun h ↦ by rw [h, map_one, map_one]; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := (overHomMulEquiv ℂ (A.prod B).toOver).surjective x
  rw [mapMonoidHom_apply, coe_overHomMulEquiv, ← overHomEquiv_comp, ← coe_overHomMulEquiv,
    EmbeddingLike.map_eq_one_iff] at h₁ h₂
  rw [EmbeddingLike.map_eq_one_iff]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [← prod.toOverHom_fst, h₁, MonObj.one_comp]
  · rw [← prod.toOverHom_snd, h₂, MonObj.one_comp]

/-- **The uniformising space of a product** is the product of the uniformising spaces: there is an
isomorphism that identifies the period lattices and is compatible with the tangent maps of the two
projections. -/
theorem exists_linearEquiv_periodLattice_prod : ∃ F :
    (Fin ((A.prod B).relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) ≃ₗ[ℂ]
      (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) ×
        (Fin (B.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ),
    (∀ v, v ∈ (A.prod B).periodLattice ↔ F v ∈ A.periodLattice.prod B.periodLattice) ∧
    (∀ z, AbelianVariety.tangentSpaceMap (toAbelianVarietyHom (prod.fst A B))
      (toAbelianVarietyTangentSpaceEquiv (A.prod B).isUniformization_uniformization (F.symm z)) =
        toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization z.1) ∧
    ∀ z, AbelianVariety.tangentSpaceMap (toAbelianVarietyHom (prod.snd A B))
      (toAbelianVarietyTangentSpaceEquiv (A.prod B).isUniformization_uniformization (F.symm z)) =
        toAbelianVarietyTangentSpaceEquiv B.isUniformization_uniformization z.2 := by
  have h := (A.prod B).isUniformization_uniformization
  let G := (h.linearLift A.isUniformization_uniformization (toOverHom (prod.fst A B))).prod
      (h.linearLift B.isUniformization_uniformization (toOverHom (prod.snd A B)))
  have hG (v) : v ∈ (A.prod B).periodLattice ↔ G v ∈ A.periodLattice.prod B.periodLattice := by
    have hv : G v = (h.linearLift A.isUniformization_uniformization (toOverHom (prod.fst A B)) v,
      h.linearLift B.isUniformization_uniformization (toOverHom (prod.snd A B)) v) := rfl
    rw [hv, mem_periodLattice_iff, Submodule.mem_prod, mem_periodLattice_iff,
      mem_periodLattice_iff, h.apply_linearLift, h.apply_linearLift, ← mapMonoidHom_apply,
      ← mapMonoidHom_apply]
    exact prod_point_eq_one_iff ((A.prod B).uniformization v).toMul
  -- A line in the kernel of `G` consists of periods, so it is zero.
  have hinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun v hv ↦ ?_
    have h0 : LinearMap.toSpanSingleton ℂ _ v = 0 := h.linearMap_ext fun z ↦ by
      have hz : z • v ∈ (A.prod B).periodLattice := by
        rw [hG, map_smul, hv, smul_zero]
        exact Submodule.zero_mem _
      rw [LinearMap.toSpanSingleton_apply, LinearMap.zero_apply, map_zero]
      exact (A.prod B).mem_periodLattice_iff.1 hz
    simpa using LinearMap.congr_fun h0 1
  let F := LinearEquiv.ofInjectiveOfFinrankEq G hinj <| by
    rw [Module.finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun]
    exact relativeDimension_prod A B _
  have hF (z) : G (F.symm z) = z := F.apply_symm_apply z
  refine ⟨F, hG, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [← toAbelianVarietyTangentSpaceEquiv_linearLift h A.isUniformization_uniformization]
    exact congrArg _ (congrArg Prod.fst (hF z))
  · rw [← toAbelianVarietyTangentSpaceEquiv_linearLift h B.isUniformization_uniformization]
    exact congrArg _ (congrArg Prod.snd (hF z))

end TauCeti.AlgebraicGeometry.AbelianScheme
