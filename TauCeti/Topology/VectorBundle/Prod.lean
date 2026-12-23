/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.BundleMap

/-!
# Bundle maps between Whitney sums

The atlas trivializations of a Whitney sum `E₁ ×ᵇ E₂` are the products `e₁.prod e₂` of atlas
trivializations of the summands. Over the base set of such a product, its coordinate maps act
componentwise: `(e₁.prod e₂).continuousLinearMapAt 𝕜 x` is the product map of
`e₁.continuousLinearMapAt 𝕜 x` and `e₂.continuousLinearMapAt 𝕜 x`
(`Bundle.Trivialization.continuousLinearMapAt_prod`), and likewise for the inverse coordinate
maps `symmL` (`Bundle.Trivialization.symmL_prod`). Outside the base set this fails: there the left
side is `0`, while the base point may still lie in the base set of one of the two factors.

So the chart expressions of a componentwise bundle map `(A y).prodMap (B y)` between Whitney sums
are the pairs of chart expressions of `A` and `B`, and the product of two bundle maps continuous in
charts is continuous in charts (`TauCeti.IsContinuousBundleMap.prodMap`).

## Main results

* `Bundle.Trivialization.continuousLinearMapAt_prod`, `Bundle.Trivialization.symmL_prod`: the
  coordinate maps of a product trivialization over its base set.
* `TauCeti.IsContinuousBundleMap.prodMap`: componentwise bundle maps between Whitney sums are
  continuous in charts when both components are.
-/

public section

open Bundle Set

namespace Bundle.Trivialization

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, AddCommMonoid (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂]
  {e₁ : Trivialization F₁ (π F₁ E₁)} {e₂ : Trivialization F₂ (π F₂ E₂)} [e₁.IsLinear 𝕜]
  [e₂.IsLinear 𝕜] {x : B}

/-- Over its base set, the coordinate map of a product trivialization of a Whitney sum is the
product of the coordinate maps of the two factors. -/
theorem continuousLinearMapAt_prod (hx : x ∈ (e₁.prod e₂).baseSet) :
    (e₁.prod e₂).continuousLinearMapAt 𝕜 x =
      (e₁.continuousLinearMapAt 𝕜 x).prodMap (e₂.continuousLinearMapAt 𝕜 x) := by
  rw [← coe_continuousLinearEquivAt_eq' _ hx, continuousLinearEquivAt_prod hx,
    ContinuousLinearEquiv.coe_prodCongr, coe_continuousLinearEquivAt_eq' _ hx.1,
    coe_continuousLinearEquivAt_eq' _ hx.2]

/-- Over its base set, the inverse coordinate map of a product trivialization of a Whitney sum is
the product of the inverse coordinate maps of the two factors. -/
theorem symmL_prod (hx : x ∈ (e₁.prod e₂).baseSet) :
    (e₁.prod e₂).symmL 𝕜 x = (e₁.symmL 𝕜 x).prodMap (e₂.symmL 𝕜 x) := by
  rw [← symm_continuousLinearEquivAt_eq' _ hx, continuousLinearEquivAt_prod hx,
    ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.coe_prodCongr,
    symm_continuousLinearEquivAt_eq' _ hx.1, symm_continuousLinearEquivAt_eq' _ hx.2]

end Bundle.Trivialization

namespace TauCeti

variable {𝕜 M N F₁ F₂ F₁' F₂' : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] [NormedAddCommGroup F₂'] [NormedSpace 𝕜 F₂']
  {E₁ E₂ : M → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedSpace 𝕜 (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, NormedSpace 𝕜 (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {E₁' E₂' : N → Type*} [TopologicalSpace (TotalSpace F₁' E₁')]
  [TopologicalSpace (TotalSpace F₂' E₂')]
  [∀ y, NormedAddCommGroup (E₁' y)] [∀ y, NormedSpace 𝕜 (E₁' y)]
  [∀ y, NormedAddCommGroup (E₂' y)] [∀ y, NormedSpace 𝕜 (E₂' y)]
  [FiberBundle F₁' E₁'] [VectorBundle 𝕜 F₁' E₁'] [FiberBundle F₂' E₂'] [VectorBundle 𝕜 F₂' E₂']
  {ψ : N → M}

/-- **Componentwise bundle maps between Whitney sums.** If the bundle maps
`A y : E₁ (ψ y) → E₁' y` and `B y : E₂ (ψ y) → E₂' y` covering `ψ` are continuous in charts, then
so is the componentwise bundle map `(A y).prodMap (B y) : (E₁ ×ᵇ E₂) (ψ y) → (E₁' ×ᵇ E₂') y`. -/
theorem IsContinuousBundleMap.prodMap {A : ∀ y, E₁ (ψ y) →L[𝕜] E₁' y}
    {B : ∀ y, E₂ (ψ y) →L[𝕜] E₂' y} (hA : IsContinuousBundleMap 𝕜 F₁ F₁' ψ A)
    (hB : IsContinuousBundleMap 𝕜 F₂ F₂' ψ B) :
    IsContinuousBundleMap 𝕜 (F₁ × F₂) (F₁' × F₂') (E := E₁ ×ᵇ E₂) (E' := E₁' ×ᵇ E₂') ψ
      fun y ↦ (A y).prodMap (B y) := by
  -- Atlas trivializations of Whitney sums are products of atlas trivializations, in which the
  -- chart expression of `A.prodMap B` is the pair of chart expressions of `A` and `B`.
  rw [isContinuousBundleMap_iff]
  rintro e he e' he' ⟨v₁, v₂⟩
  obtain ⟨e₁, e₂, _, _, rfl⟩ := he.out
  obtain ⟨e₁', e₂', _, _, rfl⟩ := he'.out
  set s : Set N := ψ ⁻¹' (e₁.prod e₂).baseSet ∩ (e₁'.prod e₂').baseSet
  have h₁ : ContinuousOn (fun y ↦ e₁'.continuousLinearMapAt 𝕜 y (A y (e₁.symmL 𝕜 (ψ y) v₁))) s :=
    (isContinuousBundleMap_iff.1 hA e₁ e₁' v₁).mono fun y hy ↦ ⟨hy.1.1, hy.2.1⟩
  have h₂ : ContinuousOn (fun y ↦ e₂'.continuousLinearMapAt 𝕜 y (B y (e₂.symmL 𝕜 (ψ y) v₂))) s :=
    (isContinuousBundleMap_iff.1 hB e₂ e₂' v₂).mono fun y hy ↦ ⟨hy.1.2, hy.2.2⟩
  refine (h₁.prodMk h₂).congr fun y hy ↦ ?_
  simp only [Trivialization.symmL_prod hy.1, Trivialization.continuousLinearMapAt_prod hy.2,
    ContinuousLinearMap.coe_prodMap', Prod.map_apply]

end TauCeti
