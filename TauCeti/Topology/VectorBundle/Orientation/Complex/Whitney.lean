/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Whitney
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# The Whitney product formula for Euler classes of complex vector bundles

Let `E₁` and `E₂` be complex vector bundles over a common base `B`, of complex ranks `r₁ + 1` and
`r₂ + 1`. Their Euler classes `e(E₁) ∈ H²ʳ¹⁺²(B; ℤ)` and `e(E₂) ∈ H²ʳ²⁺²(B; ℤ)`
(`TauCeti.complexEulerClass`) are those of the underlying real bundles with their canonical
orientations, the top Chern classes `c_{r₁+1}(E₁)` and `c_{r₂+1}(E₂)`. This file proves the
**Whitney product formula**

`e(E₁ ⊕ E₂) = e(E₁) ⌣ e(E₂)`

(`TauCeti.complexEulerClass_prod`), for the fibrewise direct sum `E₁ ×ᵇ E₂`, and likewise for the
orthogonal direct sum `TauCeti.HermitianSum ℂ E₁ E₂` of bundles with fibre inner products
(`TauCeti.complexEulerClass_hermitianSum`).

The canonical orientation of a direct sum of complex vector spaces is the direct-sum orientation of
the canonical orientations of the summands (`TauCeti.VectorBundleOrientation.prod_complex`): a
complex basis `(u₁, …, u_a)` of the first summand followed by a complex basis `(v₁, …, v_b)` of the
second gives the real basis `(u₁, i u₁, …, u_a, i u_a, v₁, i v₁, …, v_b, i v_b)`. So the formula is
the Whitney product formula for oriented real bundles
(`TauCeti.VectorBundleOrientation.eulerClass_reindex_prod`). No sign appears, the real ranks being
even.

Iterated, the formula computes the Euler class of a sum of complex line bundles as the product of
their first Chern classes; for a sum of weight lines over the finite models of a classifying space
of a torus this is the product of the weights, the equivariant Euler class of a complex
representation of the torus.

The statements are made for spaces in the lowest universe, as is the Whitney product formula for
oriented real bundles.

## Main results

* `TauCeti.complexEulerClass_prod`: the Euler class of a direct sum of complex vector bundles is
  the cup product of their Euler classes.
* `TauCeti.complexEulerClass_hermitianSum`: the same for the orthogonal direct sum of complex vector
  bundles with fibre inner products.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9, Property 9.6, and §14 (the top Chern class as the Euler class of the
  underlying real bundle).
-/

public section

noncomputable section

open Bundle CategoryTheory Module

namespace TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {B : Type} [TopologicalSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [FiniteDimensional ℂ F₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₁ : B → Type} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommGroup (E₁ b)]
  [∀ b, Module ℝ (E₁ b)] [∀ b, Module ℂ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
  [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {E₂ : B → Type} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommGroup (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [∀ b, Module ℂ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
  [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  {r₁ r₂ : ℕ}

local instance vectorBundleReal_whitney₁ : VectorBundle ℝ F₁ E₁ :=
    VectorBundle.restrictScalars ℝ ℂ F₁ E₁
local instance vectorBundleReal_whitney₂ : VectorBundle ℝ F₂ E₂ :=
    VectorBundle.restrictScalars ℝ ℂ F₂ E₂
local instance finiteDimensionalReal_whitney₁ : FiniteDimensional ℝ F₁ := Module.Finite.trans ℂ F₁
local instance finiteDimensionalReal_whitney₂ : FiniteDimensional ℝ F₂ := Module.Finite.trans ℂ F₂

/-- **The Whitney product formula for Euler classes of complex vector bundles.** For complex vector
bundles `E₁` and `E₂` of complex ranks `r₁ + 1` and `r₂ + 1` over a common base, the Euler class of
the direct sum `E₁ ⊕ E₂`, of complex rank `r + 1 = r₁ + r₂ + 2`, is the cup product
`e(E₁) ⌣ e(E₂)` of their Euler classes (along the multiplication of `ULift ℤ`):
`c_top(E₁ ⊕ E₂) = c_top(E₁) c_top(E₂)`. -/
theorem complexEulerClass_prod (hF₁ : finrank ℂ F₁ = r₁ + 1) (hF₂ : finrank ℂ F₂ = r₂ + 1)
    {r : ℕ} (hF : finrank ℂ (F₁ × F₂) = r + 1) :
    complexEulerClass (F₁ × F₂) (E₁ ×ᵇ E₂) hF =
      (TopCat.of B).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom (2 * r₁ + 2) (2 * r₂ + 2) (2 * r + 2)
        (by rw [finrank_prod, hF₁, hF₂] at hF; omega)
        (complexEulerClass F₁ E₁ hF₁) (complexEulerClass F₂ E₂ hF₂) := by
  have hm : finrank ℝ F₁ = 2 * r₁ + 1 + 1 := by
    rw [finrank_real_eq_two_mul_finrank_complex, hF₁]; ring
  have hn : finrank ℝ F₂ = 2 * r₂ + 1 + 1 := by
    rw [finrank_real_eq_two_mul_finrank_complex, hF₂]; ring
  have hk : finrank ℝ (F₁ × F₂) = 2 * r + 1 + 1 := by
    rw [finrank_real_eq_two_mul_finrank_complex, hF]; ring
  rw [complexEulerClass_def, complexEulerClass_def, complexEulerClass_def,
    ← VectorBundleOrientation.eulerClass_reindex_prod _ _ hm hn
      (by rw [finrank_prod, hF₁, hF₂] at hF; omega) hk]
  -- The canonical orientation of the direct sum is the direct sum of the canonical orientations.
  exact congrArg (VectorBundleOrientation.eulerClass · hk)
    (VectorBundleOrientation.reindex_prod_reindex_complex _ _ _ _ _ _).symm

section HermitianSum

variable {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]

/-- **The Whitney product formula for an orthogonal direct sum.** For complex vector bundles `E₁`
and `E₂` with fibre inner products, of complex ranks `r₁ + 1` and `r₂ + 1` over a common base, the
Euler class of their orthogonal direct sum `TauCeti.HermitianSum ℂ E₁ E₂` is the cup product
`e(E₁) ⌣ e(E₂)` of their Euler classes (along the multiplication of `ULift ℤ`). -/
theorem complexEulerClass_hermitianSum (hF₁ : finrank ℂ F₁ = r₁ + 1)
    (hF₂ : finrank ℂ F₂ = r₂ + 1) {r : ℕ} (hF : finrank ℂ (F₁ × F₂) = r + 1) :
    complexEulerClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) hF =
      (TopCat.of B).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom (2 * r₁ + 2) (2 * r₂ + 2) (2 * r + 2)
        (by rw [finrank_prod, hF₁, hF₂] at hF; omega)
        (complexEulerClass F₁ E₁ hF₁) (complexEulerClass F₂ E₂ hF₂) := by
  -- `HermitianSum ℂ E₁ E₂` is a copy of `E₁ ×ᵇ E₂`, with the same fibre and total-space topologies.
  let φ (x : B) : HermitianSum ℂ E₁ E₂ x ≃L[ℂ] (E₁ ×ᵇ E₂) x :=
    { HermitianSum.toProd x with
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  rw [← complexEulerClass_prod hF₁ hF₂ hF]
  exact complexEulerClass_eq_of_fiberwise (φ := φ) hF hF continuous_id

end HermitianSum

end TauCeti
