/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.IsometricAction.Prod
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum

/-!
# Isometric actions on orthogonal direct sums

Two actions `Φ₁` and `Φ₂` of a group `G` on vector bundles `E₁ → M` and `E₂ → M` by fibrewise
linear isometries, covering the same action of `G` on `M`, give the componentwise action
`g • (v, w) = (g • v, g • w)` on the orthogonal direct sum `TauCeti.HermitianSum 𝕜 E₁ E₂`
(`TauCeti.IsometricBundleAction.hermitianSum`), whose fibres carry the orthogonal sum
`‖(v, w)‖² = ‖v‖² + ‖w‖²` of the metrics. The componentwise maps are isometries for this norm, and
they are continuous in charts because the sum has the bundle structure of the Whitney sum
`E₁ ×ᵇ E₂`, on which they are those of `TauCeti.IsometricBundleAction.prod`.

This is the action on the even and odd bundles `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` of a
product of two equivariant elliptic operators, between which the equivariant index
(`TauCeti.sectionChartSobolevEquivariantIndex`) is taken with the orthogonal sums of the metrics.

## Main definitions

* `TauCeti.IsometricBundleAction.hermitianSum`: the componentwise action on an orthogonal direct
  sum.

## Main results

* `TauCeti.IsometricBundleAction.toProd_hermitianSum_apply`: the action is componentwise.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (sums of `G`-vector bundles).
-/

public section

noncomputable section

open Bundle

namespace TauCeti

namespace IsometricBundleAction

variable {𝕜 M F₁ F₂ : Type*} [RCLike 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : M → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace 𝕜 (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace 𝕜 (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {G : Type*} [Group G] [MulAction G M]
  (Φ₁ : IsometricBundleAction 𝕜 F₁ E₁ G) (Φ₂ : IsometricBundleAction 𝕜 F₂ E₂ G)

/-- The componentwise map `(v, w) ↦ (Φ₁ g y v, Φ₂ g y w)` between fibres of the orthogonal sum, a
linear isometry since `‖(v, w)‖² = ‖v‖² + ‖w‖²`. -/
private def hermitianSumMap (g : G) (y : M) :
    HermitianSum 𝕜 E₁ E₂ (g⁻¹ • y) →ₗᵢ[𝕜] HermitianSum 𝕜 E₁ E₂ y where
  toLinearMap := (HermitianSum.toProd y).symm.toLinearMap ∘ₗ
    ((Φ₁ g y).toLinearMap.prodMap (Φ₂ g y).toLinearMap) ∘ₗ
      (HermitianSum.toProd (g⁻¹ • y)).toLinearMap
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      HermitianSum.norm_sq_apply, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply,
      LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map]

private theorem toProd_hermitianSumMap (g : G) (y : M) (v : HermitianSum 𝕜 E₁ E₂ (g⁻¹ • y)) :
    HermitianSum.toProd y (hermitianSumMap Φ₁ Φ₂ g y v) =
      (Φ₁ g y (HermitianSum.toProd _ v).1, Φ₂ g y (HermitianSum.toProd _ v).2) := by
  simp [hermitianSumMap]

/-- **The isometric action on an orthogonal direct sum.** Actions of `G` on `E₁` and `E₂` by
fibrewise linear isometries covering the same action on the base give the componentwise action
`g • (v, w) = (g • v, g • w)` on `TauCeti.HermitianSum 𝕜 E₁ E₂`, whose fibres carry the
orthogonal sum of the metrics. -/
def hermitianSum : IsometricBundleAction 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) G where
  toFun := hermitianSumMap Φ₁ Φ₂
  map_one' s y := (HermitianSum.toProd y).injective <| by
    rw [toProd_hermitianSumMap]
    exact Prod.ext (Φ₁.map_one (fun x ↦ (HermitianSum.toProd x (s x)).1) y)
      (Φ₂.map_one (fun x ↦ (HermitianSum.toProd x (s x)).2) y)
  map_mul' g h s y := (HermitianSum.toProd y).injective <| by
    rw [toProd_hermitianSumMap, toProd_hermitianSumMap, toProd_hermitianSumMap]
    exact Prod.ext (Φ₁.map_mul g h (fun x ↦ (HermitianSum.toProd x (s x)).1) y)
      (Φ₂.map_mul g h (fun x ↦ (HermitianSum.toProd x (s x)).2) y)
  -- `HermitianSum 𝕜 E₁ E₂` is a copy of `E₁ ×ᵇ E₂` with the same trivializations, and
  -- `HermitianSum.toProd` is the identity of a fibre, so the chart expressions of the fibre maps
  -- are, definitionally, those of the componentwise action `Φ₁.prod Φ₂` on the Whitney sum.
  isContinuousBundleMap' g := isContinuousBundleMap_iff.2 fun e he e' he' v ↦
    (@isContinuousBundleMap_iff.1 ((Φ₁.prod Φ₂).isContinuousBundleMap g) e he e' he' v).congr
      fun y _ ↦ by
        simp only [LinearIsometry.coe_toContinuousLinearMap, prod_apply]
        rfl

/-- The action on an orthogonal direct sum is componentwise. -/
@[simp]
theorem toProd_hermitianSum_apply (g : G) (y : M) (v : HermitianSum 𝕜 E₁ E₂ (g⁻¹ • y)) :
    HermitianSum.toProd y (Φ₁.hermitianSum Φ₂ g y v) =
      (Φ₁ g y (HermitianSum.toProd _ v).1, Φ₂ g y (HermitianSum.toProd _ v).2) :=
  toProd_hermitianSumMap Φ₁ Φ₂ g y v

end IsometricBundleAction

end TauCeti
