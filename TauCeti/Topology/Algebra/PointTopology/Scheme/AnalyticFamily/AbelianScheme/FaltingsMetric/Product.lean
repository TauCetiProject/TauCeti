/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.FaltingsMetric.Basic

/-!
# The Faltings metric of a product

For abelian schemes `A` and `B` over `Spec ℂ` of relative dimensions `m` and `n`, the top exterior
power of the cotangent space of `A × B` at zero is spanned by the products `p^* α ∧ q^* β` of pulled
back top-degree elements, for the projections `p` and `q`. This file proves

`⟨p^* α ∧ q^* β, p^* α' ∧ q^* β'⟩ = ⟨α, α'⟩ ⟨β, β'⟩`

for the Faltings metrics: the period lattice of `A × B` is the product of the period lattices.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.faltingsForm_prod`: the Faltings metric of a product.

## References

* G. Faltings, C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter V, Definition 4.1.
-/

public section

open CategoryTheory AlgebraicGeometry Module exteriorPower ZLattice
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B : AbelianScheme (Spec (.of ℂ))}

/-- A complex point of a product is trivial exactly when its two projections are. -/
private theorem prod_point_eq_one_iff (x : Points (R := ℂ) (A.prod B).toOver.hom) :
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

/-- The uniformising space of a product is the product of the uniformising spaces: there is an
isomorphism that identifies the period lattices and is compatible with the tangent maps of the two
projections. -/
private theorem exists_linearEquiv_prod : ∃ F :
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

/-- **The Faltings metric of a product of abelian schemes** of relative dimensions `m` and `n`: for
the two projections `p` and `q`, one has
`⟨p^* α ∧ q^* β, p^* α' ∧ q^* β'⟩ = ⟨α, α'⟩ ⟨β, β'⟩`. -/
theorem faltingsForm_prod {m n : ℕ} (hm : A.relativeDimension (IsLocalRing.closedPoint ℂ) = m)
    (hn : B.relativeDimension (IsLocalRing.closedPoint ℂ) = n)
    (α α' : ⋀[ℂ]^m A.toAbelianVariety.CotangentSpace)
    (β β' : ⋀[ℂ]^n B.toAbelianVariety.CotangentSpace) :
    (A.prod B).faltingsForm (m + n)
        (wedge ℂ _ m n
          (map m (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.fst A B))) α)
          (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.snd A B))) β))
        (wedge ℂ _ m n
          (map m (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.fst A B))) α')
          (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.snd A B))) β')) =
      A.faltingsForm m α α' * B.faltingsForm n β β' := by
  subst hm hn
  have hA := A.isUniformization_uniformization
  have hB := B.isUniformization_uniformization
  have h := (A.prod B).isUniformization_uniformization
  obtain ⟨F, hΛ, h₁, h₂⟩ := exists_linearEquiv_prod (A := A) (B := B)
  let T := toAbelianVarietyTangentSpaceEquiv h
  let b := Pi.basisFun ℂ (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)))
  let b' := Pi.basisFun ℂ (Fin (B.relativeDimension (IsLocalRing.closedPoint ℂ)))
  -- The value of the form of `p^* x ∧ q^* y` on the product basis.
  have hval (x : ⋀[ℂ]^_ A.toAbelianVariety.CotangentSpace)
      (y : ⋀[ℂ]^_ B.toAbelianVariety.CotangentSpace) :
      ((uniformizationFormEquiv h _ (wedge ℂ _ _ _
        (map _ (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.fst A B))) x)
        (map _ (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom (prod.snd A B))) y))
          ).compLinearMap F.symm.toLinearMap)
          (Sum.elim (fun i ↦ (b i, 0)) (fun i ↦ (0, b' i)) ∘ finSumFinEquiv.symm) =
        uniformizationFormEquiv hA _ x b * uniformizationFormEquiv hB _ y b' := by
    have hv : (fun i ↦ T (F.symm ((Sum.elim (fun i ↦ (b i, 0)) (fun i ↦ (0, b' i)) ∘
        finSumFinEquiv.symm) i))) =
          Fin.append (fun i ↦ T (F.symm (b i, 0))) fun i ↦ T (F.symm (0, b' i)) := by
      ext i : 1
      induction i using Fin.addCases <;> simp
    rw [AlternatingMap.compLinearMap_apply, uniformizationFormEquiv_apply]
    refine (congrArg _ hv).trans ?_
    rw [AbelianVariety.exteriorPowerCotangentEquiv_wedge_map_append _ _ _ _ _
        fun j ↦ (h₁ _).trans (map_zero _),
      AbelianVariety.exteriorPowerCotangentEquiv_map,
      AbelianVariety.exteriorPowerCotangentEquiv_map, AlternatingMap.compLinearMap_apply,
      AlternatingMap.compLinearMap_apply, uniformizationFormEquiv_apply,
      uniformizationFormEquiv_apply]
    simp only [T, h₁, h₂]
  have hΛ' : A.periodLattice.prod B.periodLattice =
      (A.prod B).periodLattice.comap (F.symm.toLinearMap.restrictScalars ℤ) := by
    ext z
    exact ((hΛ (F.symm z)).trans (by rw [F.apply_symm_apply])).symm
  have := (A.prod B).discreteTopology_periodLattice
  have := (A.prod B).isZLattice_periodLattice
  rw [faltingsForm_def, faltingsForm_def, faltingsForm_def,
    ← topFormInner_compLinearMap_of_eq F.symm hΛ',
    topFormInner_prod _ finSumFinEquiv (hval α β) (hval α' β')]

end TauCeti.AlgebraicGeometry.AbelianScheme
