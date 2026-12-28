/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearIsometry.Prod
public import TauCeti.Topology.VectorBundle.IsometricAction
public import TauCeti.Topology.VectorBundle.Prod

/-!
# Isometric actions on Whitney sums

Two actions `Φ₁` and `Φ₂` of a group `G` on vector bundles `E₁ → M` and `E₂ → M` by fibrewise
linear isometries, covering the same action of `G` on `M`, give the componentwise action
`g • (v, w) = (g • v, g • w)` on the Whitney sum `E₁ ×ᵇ E₂`
(`TauCeti.IsometricBundleAction.prod`). Its fibres `E₁ x × E₂ x` carry the supremum norm, for which
the componentwise maps are again isometries, and its fibre maps are continuous in charts because
those of `Φ₁` and `Φ₂` are (`TauCeti.IsContinuousBundleMap.prodMap`).

For instance, the actions of `G × H` on external tensor products
(`TauCeti.IsometricBundleAction.externalTensor`) give the action on the graded sums
`E₀ ⊠ F₀ ×ᵇ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ×ᵇ E₀ ⊠ F₁` between which the external product of two elliptic
symbols acts, so that operators between these sums can be averaged over `G × H`.

## Main definitions

* `TauCeti.IsometricBundleAction.prod`: the componentwise action on a Whitney sum.

## Main results

* `TauCeti.IsometricBundleAction.prodMap_apply_eq_prod_apply`: componentwise fibre maps that move
  sections as `Φ₁` and `Φ₂` do move sections of `E₁ ×ᵇ E₂` as `Φ₁.prod Φ₂` does.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (sums of `G`-vector bundles).
-/

public section

noncomputable section

open Bundle

namespace TauCeti

namespace IsometricBundleAction

variable {𝕜 M F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : M → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedSpace 𝕜 (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, NormedSpace 𝕜 (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {G : Type*} [Group G] [MulAction G M]
  (Φ₁ : IsometricBundleAction 𝕜 F₁ E₁ G) (Φ₂ : IsometricBundleAction 𝕜 F₂ E₂ G)

/-- **The isometric action on a Whitney sum.** Actions of `G` on `E₁` and `E₂` by fibrewise linear
isometries covering the same action on the base give the componentwise action
`g • (v, w) = (g • v, g • w)` on the Whitney sum `E₁ ×ᵇ E₂`, whose fibres carry the supremum
norm. -/
def prod : IsometricBundleAction 𝕜 (F₁ × F₂) (E₁ ×ᵇ E₂) G where
  toFun g y := (Φ₁ g y).prodMap (Φ₂ g y)
  map_one' s y := by
    simp only [LinearIsometry.prodMap_apply]
    exact Prod.ext (Φ₁.map_one (fun x ↦ (s x).1) y) (Φ₂.map_one (fun x ↦ (s x).2) y)
  map_mul' g h s y := by
    simp only [LinearIsometry.prodMap_apply]
    exact Prod.ext (Φ₁.map_mul g h (fun x ↦ (s x).1) y) (Φ₂.map_mul g h (fun x ↦ (s x).2) y)
  isContinuousBundleMap' g := by
    simpa only [LinearIsometry.toContinuousLinearMap_prodMap] using
      (Φ₁.isContinuousBundleMap g).prodMap (Φ₂.isContinuousBundleMap g)

/-- The action on a Whitney sum is componentwise. -/
@[simp]
theorem prod_apply (g : G) (y : M) (v : E₁ (g⁻¹ • y) × E₂ (g⁻¹ • y)) :
    Φ₁.prod Φ₂ g y v = (Φ₁ g y v.1, Φ₂ g y v.2) :=
  LinearIsometry.prodMap_apply _ _ v

/-- Componentwise maps `A₁ ⊕ A₂ : E₁ y × E₂ y → E₁ x × E₂ x` whose components move sections as
`Φ₁` and `Φ₂` move them by `g` move sections of `E₁ ×ᵇ E₂` as `Φ₁.prod Φ₂` does. The point `y` need
only be propositionally equal to `g⁻¹ • x`, as when the fibre maps are read from a moved point. -/
theorem prodMap_apply_eq_prod_apply {g : G} {x y : M} {A₁ : E₁ y →L[𝕜] E₁ x}
    {A₂ : E₂ y →L[𝕜] E₂ x} (hA₁ : ∀ s : ∀ z, E₁ z, A₁ (s y) = Φ₁ g x (s (g⁻¹ • x)))
    (hA₂ : ∀ s : ∀ z, E₂ z, A₂ (s y) = Φ₂ g x (s (g⁻¹ • x))) (t : ∀ z, (E₁ ×ᵇ E₂) z) :
    A₁.prodMap A₂ (t y) = Φ₁.prod Φ₂ g x (t (g⁻¹ • x)) := by
  rw [prod_apply]
  exact Prod.ext (hA₁ fun z ↦ (t z).1) (hA₂ fun z ↦ (t z).2)

end IsometricBundleAction

end TauCeti
