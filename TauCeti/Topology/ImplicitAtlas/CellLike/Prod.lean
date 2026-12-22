/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Prod
public import TauCeti.Topology.ImplicitAtlas.CellLike.Basic
public import Mathlib.Order.UpperLower.Prod

/-!
# Products of cell-like stratified implicit atlases

The product `𝒜₁.prod 𝒜₂` of implicit atlases with boundary on `(X₁, ∂X₁)` and `(X₂, ∂X₂)`
(`TauCeti.ImplicitAtlasWithBoundary.prod`) is an atlas with boundary on `X₁ × X₂` whose boundary
`∂X₁ × X₂ ∪ X₁ × ∂X₂` has forgotten its corners: its local product models smooth the corner
`∂X₁ × ∂X₂` into a half-space. The corners are recorded by a cell-like stratification. If `σ₁` is a
cell-like stratification of `𝒜₁` by a poset `S₁`, with dimensions `dim₁` and boundary faces `∂S₁`,
and `σ₂` one of `𝒜₂` by `S₂`, with `dim₂` and `∂S₂`, then their product `σ₁.prod σ₂`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.prod`, Pardon, Section 6.3) is a
cell-like stratification of `𝒜₁.prod 𝒜₂` by the product poset `S₁ × S₂`, with

* the stratification `σ_I = σ₁_(I₁) × σ₂_(I₂)` of the thickening `X₁_(I₁) × X₂_(I₂)`, for the left
  and right parts `I₁ = I.toLeft` and `I₂ = I.toRight` of `I ⊆ A₁ ⊕ A₂`;
* the dimensions `dim (s₁, s₂) = dim₁ s₁ + dim₂ s₂`;
* the boundary faces `∂S₁ × S₂ ∪ S₁ × ∂S₂`.

Every axiom holds factorwise. The closed stratum of `(s₁, s₂)` in a thickening is the product of
the closed strata, and its boundary is the union of the products of each closed stratum with the
boundary of the other, so the regular loci are cell-like by `TauCeti.IsCellLikeOn.prodMap`, which
smooths the corners of products of manifolds with boundary (`TauCeti.IsManifoldBoundaryPair.prod`).
The obstruction rank of `I` is the sum of those of `I₁` and `I₂`, so the dimensions match. The
cell-like local product models of the factors over the extra obstructions combine into one of the
product by `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_prod`, with first factor the product
of the first factors, stratified by the product of their stratifications
(`TauCeti.IsCellLike.prodMap`).

The base `X₁ × X₂` is stratified by the product of the base stratifications
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.baseStratum_prod`). Products of
compactified moduli spaces carry such stratifications: a broken configuration of a pair of pants
and a cylinder lies in a product of moduli spaces, at a corner where the faces of both factors
meet. For two interval atlases this is the stratification of the square `[0, 1]²` by its four
vertices, four edges and its interior.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.prod`: the product of cell-like
  stratifications of implicit atlases with boundary.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6 (cell-like
  stratified implicit atlases) and Section 6.3 (products).
-/

public section

open Set Topology

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

universe u v

variable {A₁ A₂ : Type*} [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type v} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {T₁ : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type*} [TopologicalSpace X₁] {bd₁ : Set X₁} {d₁ : ℤ}
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type v} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type*} [TopologicalSpace X₂] {bd₂ : Set X₂} {d₂ : ℤ}
  {𝒜₁ : ImplicitAtlasWithBoundary Γ₁ E₁ ρ₁ T₁ act₁ X₁ bd₁ d₁}
  {𝒜₂ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ X₂ bd₂ d₂}
  {S₁ S₂ : Type*} [Preorder S₁] [Preorder S₂] {dim₁ : S₁ → ℤ} {dim₂ : S₂ → ℤ}
  {bdS₁ : LowerSet S₁} {bdS₂ : LowerSet S₂}

/-- **The product of cell-like stratifications** of implicit atlases with boundary (Pardon,
Section 6.3). For cell-like stratifications `σ₁` of `𝒜₁` by `S₁` and `σ₂` of `𝒜₂` by `S₂`, the
product atlas `𝒜₁.prod 𝒜₂` on `X₁ × X₂` is cell-like stratified by `S₁ × S₂`, with the thickening
`X₁_(I₁) × X₂_(I₂)` stratified by `σ₁_(I₁) × σ₂_(I₂)`, the dimensions `dim₁ s₁ + dim₂ s₂` and the
boundary faces `∂S₁ × S₂ ∪ S₁ × ∂S₂`. Its cell-like local product models are the products of those
of the factors. -/
def prod (σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁)
    (σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂) :
    (𝒜₁.prod 𝒜₂).CellLikeStratification (S₁ × S₂) (fun s ↦ dim₁ s.1 + dim₂ s.2)
      (bdS₁ ×ˢ (⊤ : LowerSet S₂) ⊔ (⊤ : LowerSet S₁) ×ˢ bdS₂) where
  stratum I := Prod.map (σ₁.stratum I.toLeft) (σ₂.stratum I.toRight)
  isStratification_stratum I :=
    (σ₁.isStratification_stratum _).prodMap (σ₂.isStratification_stratum _)
  stratum_act I g x := by
    rw [ImplicitAtlas.prodAct_apply]
    exact Prod.ext (σ₁.stratum_act _ _ _) (σ₂.stratum_act _ _ _)
  boundary_eq_preimage I := by
    ext x
    simp [σ₁.mem_boundary_iff, σ₂.mem_boundary_iff]
  stratum_footprintMap I J h x := by
    rw [footprintMap_prod]
    exact Prod.ext (σ₁.stratum_footprintMap _ _) (σ₂.stratum_footprintMap _ _)
  isCellLikeOn_regLocus I := by
    rw [toCore_prod, ImplicitAtlas.Core.regLocus_prod]
    convert (σ₁.isCellLikeOn_regLocus I.toLeft).prodMap (σ₂.isCellLikeOn_regLocus I.toRight)
      using 2 with s
    rw [ImplicitAtlas.sum_finrank_sumElim]
    ring
  exists_openPartialHomeomorph_stratum I J h x hx := by
    simp only [toCore_prod, ImplicitAtlas.Core.regLocus_prod] at hx
    rw [footprintMap_prod] at hx
    have hx' := x.property
    simp only [toCore_prod, ImplicitAtlas.Core.kuranishiZeroSet_prod] at hx'
    obtain ⟨F₁, _, τ₁, hτ₁, e₁, hxe₁, he₁, hστ₁⟩ :=
      σ₁.exists_openPartialHomeomorph_stratum (Finset.toLeft_subset_toLeft h) ⟨x.val.1, hx'.1⟩
        hx.1
    obtain ⟨F₂, _, τ₂, hτ₂, e₂, hxe₂, he₂, hστ₂⟩ :=
      σ₂.exists_openPartialHomeomorph_stratum (Finset.toRight_subset_toRight h) ⟨x.val.2, hx'.2⟩
        hx.2
    obtain ⟨e, hes, he₀, he⟩ := ImplicitAtlas.exists_openPartialHomeomorph_prod e₁ e₂ he₁ he₂
      (Homeomorph.refl (F₁ × F₂))
    refine ⟨F₁ × F₂, inferInstance, Prod.map τ₁ τ₂, ?_, e, hes ▸ ⟨hxe₁, hxe₂⟩, fun y hy ↦ ?_,
      fun y hy ↦ ?_⟩
    · convert hτ₁.prodMap hτ₂ using 2 with s
      rw [ImplicitAtlas.sum_finrank_sumElim]
      ring
    · rw [toCore_prod, ImplicitAtlas.Core.kuranishi_prod]
      exact he y hy
    · rw [hes] at hy
      simp only [he₀, Homeomorph.refl_apply, id_eq, Prod.map_apply', ← hστ₁ _ hy.1,
        ← hστ₂ _ hy.2]

variable (σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁)
  (σ₂ : 𝒜₂.CellLikeStratification S₂ dim₂ bdS₂)

/-- The product stratification of the thickening `X₁_(I₁) × X₂_(I₂)` is `σ₁_(I₁) × σ₂_(I₂)`. -/
@[simp]
theorem stratum_prod (I : Finset (A₁ ⊕ A₂)) (x : T₁ I.toLeft × T₂ I.toRight) :
    (σ₁.prod σ₂).stratum I x = (σ₁.stratum I.toLeft x.1, σ₂.stratum I.toRight x.2) :=
  (rfl)

/-- The base `X₁ × X₂` of the product is stratified by the product of the base stratifications. -/
@[simp]
theorem baseStratum_prod (y : X₁ × X₂) :
    (σ₁.prod σ₂).baseStratum y = (σ₁.baseStratum y.1, σ₂.baseStratum y.2) := by
  simp only [baseStratum_apply, stratum_prod, toCore_prod,
    ImplicitAtlas.Core.baseHomeomorph_prod, Prod.mk.injEq]
  -- `Finset.toLeft ∅` and `Finset.toRight ∅` are `∅` by definition, and the inverse of
  -- `Homeomorph.prodCongr` acts factorwise by definition.
  exact ⟨rfl, rfl⟩

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
