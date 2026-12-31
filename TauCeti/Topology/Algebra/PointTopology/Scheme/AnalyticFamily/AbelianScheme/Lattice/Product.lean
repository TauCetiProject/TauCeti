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

* `exists_linearEquiv_periodLattice_prod`: the identification of the uniformising spaces, which
  matches the period lattices and is compatible with the tangent maps of the projections.
-/

public section

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B : AbelianScheme (Spec (.of ℂ))}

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
  have hG_apply (v) :
      G v = (h.linearLift A.isUniformization_uniformization (toOverHom (prod.fst A B)) v,
        h.linearLift B.isUniformization_uniformization (toOverHom (prod.snd A B)) v) := by
    rw [LinearMap.coe_prod, Function.prod_apply]
  have hG (v) : v ∈ (A.prod B).periodLattice ↔ G v ∈ A.periodLattice.prod B.periodLattice := by
    rw [hG_apply, mem_periodLattice_iff, Submodule.mem_prod, mem_periodLattice_iff,
      mem_periodLattice_iff, h.apply_linearLift, h.apply_linearLift, ofMul_eq_zero, ofMul_eq_zero,
      ← toMul_eq_one, point_tensorObj_eq_one_iff, mapMonoidHom_apply, mapMonoidHom_apply]
    simp only [prod.toOverHom_fst, prod.toOverHom_snd]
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
  have hFG (v) : F v = G v :=
    LinearMap.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq G hinj _) v
  have hF (z) :
      (h.linearLift A.isUniformization_uniformization (toOverHom (prod.fst A B)) (F.symm z),
        h.linearLift B.isUniformization_uniformization (toOverHom (prod.snd A B)) (F.symm z)) =
          z := by
    rw [← hG_apply, ← hFG, F.apply_symm_apply]
  refine ⟨F, fun v ↦ by rw [hFG, hG], fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [← toAbelianVarietyTangentSpaceEquiv_linearLift h A.isUniformization_uniformization]
    exact congrArg _ (Prod.ext_iff.1 (hF z)).1
  · rw [← toAbelianVarietyTangentSpaceEquiv_linearLift h B.isUniformization_uniformization]
    exact congrArg _ (Prod.ext_iff.1 (hF z)).2

end TauCeti.AlgebraicGeometry.AbelianScheme
