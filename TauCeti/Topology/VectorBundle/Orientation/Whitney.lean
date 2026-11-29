/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Prod
public import TauCeti.Topology.VectorBundle.Thom.Prod
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Thom and Euler classes of direct sums of oriented bundles

Let `E₁` and `E₂` be real vector bundles over a common base `B`, with model fibres `F₁` and `F₂`,
and let `E₁ ⊕ E₂` be their fibrewise direct sum `E₁ ×ᵇ E₂`, with model fibre `F₁ × F₂`. The
product `TauCeti.thomPairCup` of classes of the Thom pairs of `E₁` and `E₂`, `(a, b) ↦ p₁^* a ⌣
p₂^* b`, and its Euler class `TauCeti.eulerClass_thomPairCup` are in
`TauCeti.Topology.VectorBundle.Thom.Prod`.

For orientations `o₁` and `o₂`, the direct sum carries the orientation `o₁.prod o₂`, the first
factor before the second. Normalize Thom-pair classes as in
`TauCeti.VectorBundleOrientation.thomClassOfModel`, by orientations `ω₁`, `ω₂` of the model fibres
and classes `g₁ ∈ Hᵖ(F₁, F₁ ∖ {0})`, `g₂ ∈ H^q(F₂, F₂ ∖ {0})` (without assuming that `g₁` or `g₂`
generates local cohomology, or that the resulting class is a Thom class), and normalize the class
of the direct sum by `ω₁.prod ω₂` and the product `TauCeti.complSingletonPairCross` of `g₁` and
`g₂` at `(0 : F₁)` and `(0 : F₂)`. Then the class of the direct sum so normalized is the product of
the classes of `E₁` and `E₂` (`TauCeti.VectorBundleOrientation.thomClassOfModel_prod`), and so its
Euler class is the cup product of their Euler classes
(`TauCeti.VectorBundleOrientation.eulerClass_thomClassOfModel_prod`). Both hold over an arbitrary
base, for any commutative ring `K`, projective coefficient modules `R₁`, `R₂`, `R₃` over `K`,
arbitrary coefficient modules `M₁`, `M₂`, `M₃`, arbitrary pairings and arbitrary model classes.
The proof reads both sides on the fibre over each point in the product of the preferred
trivializations: it reads the product orientation as the product of the two readings, and
reversing either factor reverses both the orientation and the product of the model classes.

These identities are the Whitney product formulas `U(E₁ ⊕ E₂) = p₁^* U(E₁) ⌣ p₂^* U(E₂)` and
`e(E₁ ⊕ E₂) = e(E₁) ⌣ e(E₂)` for genuine Thom and Euler classes when the factor chain and value
modules are isomorphic to `K` (`R₁, R₂, M₁, M₂ ≃ₗ[K] K`), the pairings `u : R₃ ⟶ R₁ ⊗ R₂` and
`μ : M₁ ⊗ M₂ ⟶ M₃` are isomorphisms — in particular for scalar coefficients `ModuleCat.of K K` with
the standard unitor pairings — and `g₁`, `g₂` generate local cohomology of `F₁`, `F₂`
(`TauCeti.VectorBundleOrientation.isThomClass_thomClassOfModel_prod_of_linearEquiv_of_isIso`,
`TauCeti.VectorBundleOrientation.isThomClass_thomClassOfModel_prod`). The integral form for
`TauCeti.VectorBundleOrientation.thomClass`, normalized by the
generators `Orientation.localCohomologyClass`, further needs the product of the generators
selected by `ω₁` and `ω₂` to be the generator selected by `ω₁.prod ω₂`.

## Main results

* `TauCeti.VectorBundleOrientation.thomClassOfModel_prod`: the class of the direct sum normalized
  by the product of the model classes is the product of the normalized classes of the factors.
* `TauCeti.VectorBundleOrientation.eulerClass_thomClassOfModel_prod`: its Euler class is the cup
  product of the Euler classes of the factors.
* `TauCeti.VectorBundleOrientation.isThomClass_thomClassOfModel_prod_of_linearEquiv_of_isIso` and
  `TauCeti.VectorBundleOrientation.isThomClass_thomClassOfModel_prod`: for coefficient modules
  isomorphic to `K` and isomorphism pairings `u`, `μ` (in particular scalar coefficients
  `ModuleCat.of K K` with the standard unitor pairings), when `g₁` and `g₂` generate local
  cohomology of `F₁` and `F₂`, the normalized class of `E₁ ⊕ E₂` is a Thom class.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9, Property 9.6 (the Euler class of a Whitney sum) and the product formula
  for Thom classes used in its proof.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Module Set

universe w

namespace TauCeti

namespace VectorBundleOrientation

section Whitney

variable {B : Type w} [TopologicalSpace B]
  {F₁ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : B → Type w} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommGroup (E₁ b)]
  [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₂ : B → Type w} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommGroup (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  {m n : ℕ} {K : Type w} [CommRing K] {R₁ R₂ R₃ M₁ M₂ M₃ : ModuleCat.{w} K}
  [Module.Projective K R₁] [Module.Projective K R₂] [Module.Projective K R₃]

/-- **The normalized Thom pair class of a direct sum is the product of those of the factors.**
Let `o₁` and `o₂` be orientations of real vector bundles `E₁` and `E₂` over a common base, and
normalize classes of their Thom pairs by orientations `ω₁`, `ω₂` of the model fibres and classes
`g₁ ∈ Hᵖ(F₁, F₁ ∖ {0})`, `g₂ ∈ H^q(F₂, F₂ ∖ {0})`. The class of the direct sum `E₁ ⊕ E₂`, with the
orientation `o₁.prod o₂` and normalized by `ω₁.prod ω₂` and the product of `g₁` and `g₂`, is the
product `p₁^* U₁ ⌣ p₂^* U₂` of the normalized classes `U₁`, `U₂` of `E₁` and `E₂`
(`TauCeti.thomPairCup`). For coefficient modules isomorphic to `K` and isomorphism pairings `u`, `μ`
(in particular scalar coefficients `ModuleCat.of K K` with the standard unitor pairings), when `g₁`
and `g₂` generate the local cohomology over `K`, so does their product
(`TauCeti.span_singleton_complSingletonPairCross_eq_top_iff_of_linearEquiv_of_isIso`,
`TauCeti.span_singleton_complSingletonPairCross_eq_top_iff`), giving the Whitney product formula
for Thom classes
(`TauCeti.VectorBundleOrientation.isThomClass_thomClassOfModel_prod_of_linearEquiv_of_isIso`,
`TauCeti.VectorBundleOrientation.isThomClass_thomClassOfModel_prod`). -/
theorem thomClassOfModel_prod (o₁ : VectorBundleOrientation F₁ E₁ (Fin m))
    (o₂ : VectorBundleOrientation F₂ E₂ (Fin n)) (hm : finrank ℝ F₁ = m) (hn : finrank ℝ F₂ = n)
    (ω₁ : Orientation ℝ F₁ (Fin m)) (ω₂ : Orientation ℝ F₂ (Fin n)) (u : R₃ ⟶ R₁ ⊗ R₂)
    (μ : M₁ ⊗ M₂ ⟶ M₃)
    (g₁ : (TopPair.ofSubset (X := TopCat.of F₁) ({0}ᶜ : Set F₁)).singularCohomology R₁ K M₁
      (finrank ℝ F₁))
    (g₂ : (TopPair.ofSubset (X := TopCat.of F₂) ({0}ᶜ : Set F₂)).singularCohomology R₂ K M₂
      (finrank ℝ F₂)) :
    (o₁.prod o₂ hm hn).thomClassOfModel (by rw [Fintype.card_fin, Module.finrank_prod, hm, hn])
        (ω₁.prod ω₂ hm hn)
        (complSingletonPairCross K (0 : F₁) (0 : F₂) u μ _ _ _ Module.finrank_prod.symm
          isOpen_compl_singleton isOpen_compl_singleton g₁ g₂) =
      thomPairCup K F₁ E₁ F₂ E₂ u μ _ _ _ Module.finrank_prod.symm
        (o₁.thomClassOfModel (by rw [Fintype.card_fin, hm]) ω₁ g₁)
        (o₂.thomClassOfModel (by rw [Fintype.card_fin, hn]) ω₂ g₂) := by
  symm
  refine eq_thomClassOfModel_of_forall_exists _ _ _ _ fun b ↦ ?_
  let e₁ := trivializationAt F₁ E₁ b
  let e₂ := trivializationAt F₂ E₂ b
  have hb₁ : b ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  have hb₂ : b ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  have hb : b ∈ (e₁.prod e₂).baseSet := ⟨hb₁, hb₂⟩
  -- Read each factor in its own preferred trivialization, and the sum in their product.
  obtain ⟨g₁', hg₁', hr₁⟩ :=
    exists_singularCohomologyMap_fiberThomPairMap_thomClassOfModel o₁
      (by rw [Fintype.card_fin, hm]) ω₁ g₁ e₁ hb₁
  obtain ⟨g₂', hg₂', hr₂⟩ :=
    exists_singularCohomologyMap_fiberThomPairMap_thomClassOfModel o₂
      (by rw [Fintype.card_fin, hn]) ω₂ g₂ e₂ hb₂
  refine ⟨e₁.prod e₂, inferInstance, hb,
    complSingletonPairCross K (0 : F₁) (0 : F₂) u μ _ _ _ Module.finrank_prod.symm
      isOpen_compl_singleton isOpen_compl_singleton g₁' g₂', ?_, ?_⟩
  · -- The product trivialization reads the product orientation as the product of the readings,
    -- and reversing either factor reverses both the orientation and the product class.
    rw [prod_apply, Trivialization.mapOrientation_prod e₁ e₂ hb₁ hb₂ _ _ hm hn]
    rcases hg₁' with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> rcases hg₂' with ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩ <;>
      rw [h₁, h₂]
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨Orientation.prod_neg_right _ _ _ _, map_neg _ _⟩
    · exact Or.inr ⟨Orientation.prod_neg_left _ _ _ _,
        by simp only [complSingletonPairCross_def, map_neg, LinearMap.neg_apply]⟩
    · exact Or.inl ⟨Orientation.prod_neg_neg _ _ _ _,
        by simp only [complSingletonPairCross_def, map_neg, LinearMap.neg_apply, neg_neg]⟩
  · rw [singularCohomologyMap_fiberThomPairMap_thomPairCup, hr₁, hr₂,
      Trivialization.continuousLinearEquivAt_prod]
    exact (e₁.continuousLinearEquivAt ℝ b
        hb₁).complSingletonPairCross_singularCohomologyMap_complZeroPairIso_hom
      (e₂.continuousLinearEquivAt ℝ b hb₂) K u μ _ _ _ _
      (isOpen_compl_zero_fiber F₁ b) (isOpen_compl_zero_fiber F₂ b)
      isOpen_compl_singleton isOpen_compl_singleton g₁' g₂'

/-- **The Euler class of a normalized class of a direct sum.** For orientations `o₁` and `o₂` of
real vector bundles `E₁` and `E₂` over a common base, the Euler class of the class of the Thom pair
of the direct sum `E₁ ⊕ E₂`, with the orientation `o₁.prod o₂` and normalized by `ω₁.prod ω₂` and
the product of the model classes `g₁` and `g₂`, is the cup product of the Euler classes of the
classes of `E₁` and `E₂` normalized by `ω₁, g₁` and `ω₂, g₂`. For coefficient modules isomorphic to
`K` and isomorphism pairings `u`, `μ` (in particular scalar coefficients `ModuleCat.of K K` with the
standard unitor pairings), when `g₁` and `g₂` generate the local cohomology over `K`, all three
classes are Thom classes
(`TauCeti.VectorBundleOrientation.isThomClass_thomClassOfModel_prod_of_linearEquiv_of_isIso`,
`TauCeti.VectorBundleOrientation.isThomClass_thomClassOfModel_prod`), giving the Whitney product
formula `e(E₁ ⊕ E₂) = e(E₁) ⌣ e(E₂)`. -/
theorem eulerClass_thomClassOfModel_prod (o₁ : VectorBundleOrientation F₁ E₁ (Fin m))
    (o₂ : VectorBundleOrientation F₂ E₂ (Fin n)) (hm : finrank ℝ F₁ = m) (hn : finrank ℝ F₂ = n)
    (ω₁ : Orientation ℝ F₁ (Fin m)) (ω₂ : Orientation ℝ F₂ (Fin n)) (u : R₃ ⟶ R₁ ⊗ R₂)
    (μ : M₁ ⊗ M₂ ⟶ M₃)
    (g₁ : (TopPair.ofSubset (X := TopCat.of F₁) ({0}ᶜ : Set F₁)).singularCohomology R₁ K M₁
      (finrank ℝ F₁))
    (g₂ : (TopPair.ofSubset (X := TopCat.of F₂) ({0}ᶜ : Set F₂)).singularCohomology R₂ K M₂
      (finrank ℝ F₂)) :
    TauCeti.eulerClass R₃ K M₃ (F₁ × F₂) (E₁ ×ᵇ E₂) _
        ((o₁.prod o₂ hm hn).thomClassOfModel
          (by rw [Fintype.card_fin, Module.finrank_prod, hm, hn]) (ω₁.prod ω₂ hm hn)
          (complSingletonPairCross K (0 : F₁) (0 : F₂) u μ _ _ _ Module.finrank_prod.symm
            isOpen_compl_singleton isOpen_compl_singleton g₁ g₂)) =
      (TopCat.of B).singularCup K u μ _ _ _ Module.finrank_prod.symm
        (TauCeti.eulerClass R₁ K M₁ F₁ E₁ _
          (o₁.thomClassOfModel (by rw [Fintype.card_fin, hm]) ω₁ g₁))
        (TauCeti.eulerClass R₂ K M₂ F₂ E₂ _
          (o₂.thomClassOfModel (by rw [Fintype.card_fin, hn]) ω₂ g₂)) := by
  rw [thomClassOfModel_prod, eulerClass_thomPairCup]

omit [Module.Projective K R₁] [Module.Projective K R₂] [Module.Projective K R₃] in
/-- **The normalized product class of an oriented direct sum is a Thom class**, for
`R₁, R₂, M₁, M₂ ≃ₗ[K] K`, isomorphism pairings `u` and `μ`, and generators `g₁` and `g₂` over
`K`. -/
theorem isThomClass_thomClassOfModel_prod_of_linearEquiv_of_isIso
    (o₁ : VectorBundleOrientation F₁ E₁ (Fin m))
    (o₂ : VectorBundleOrientation F₂ E₂ (Fin n)) (hm : finrank ℝ F₁ = m) (hn : finrank ℝ F₂ = n)
    (ω₁ : Orientation ℝ F₁ (Fin m)) (ω₂ : Orientation ℝ F₂ (Fin n))
    (eR₁ : R₁ ≃ₗ[K] K) (eR₂ : R₂ ≃ₗ[K] K) (eM₁ : M₁ ≃ₗ[K] K) (eM₂ : M₂ ≃ₗ[K] K)
    {u : R₃ ⟶ R₁ ⊗ R₂} [IsIso u] {μ : M₁ ⊗ M₂ ⟶ M₃} [IsIso μ]
    {g₁ : (TopPair.ofSubset (X := TopCat.of F₁) ({0}ᶜ : Set F₁)).singularCohomology
      R₁ K M₁ (finrank ℝ F₁)}
    {g₂ : (TopPair.ofSubset (X := TopCat.of F₂) ({0}ᶜ : Set F₂)).singularCohomology
      R₂ K M₂ (finrank ℝ F₂)}
    (hg₁ : Submodule.span K {g₁} = ⊤) (hg₂ : Submodule.span K {g₂} = ⊤) :
    haveI : Module.Projective K R₃ :=
      .of_equiv ((asIso u).toLinearEquiv ≪≫ₗ TensorProduct.congr eR₁ eR₂ ≪≫ₗ
        TensorProduct.lid K K).symm
    IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂)
      ((o₁.prod o₂ hm hn).thomClassOfModel
        (by rw [Fintype.card_fin, Module.finrank_prod, hm, hn]) (ω₁.prod ω₂ hm hn)
        (complSingletonPairCross K (0 : F₁) (0 : F₂) u μ _ _ _ Module.finrank_prod.symm
          isOpen_compl_singleton isOpen_compl_singleton g₁ g₂)) := by
  let : Module.Projective K R₃ :=
    .of_equiv ((asIso u).toLinearEquiv ≪≫ₗ TensorProduct.congr eR₁ eR₂ ≪≫ₗ
      TensorProduct.lid K K).symm
  exact (o₁.prod o₂ hm hn).isThomClass_thomClassOfModel _ (ω₁.prod ω₂ hm hn)
    ((span_singleton_complSingletonPairCross_eq_top_iff_of_linearEquiv_of_isIso eR₁ eR₂ eM₁ eM₂
      Module.finrank_prod.symm g₁ g₂).2 ⟨hg₁, hg₂⟩)

/-- **The normalized product class of an oriented direct sum is a Thom class** over any commutative
ring `K`, with scalar coefficients `ModuleCat.of K K` and standard left-unitor pairings
`(λ_ (ModuleCat.of K K)).inv` and `(λ_ (ModuleCat.of K K)).hom`, when `g₁` and `g₂` generate the
local cohomology of the model fibres. -/
theorem isThomClass_thomClassOfModel_prod (o₁ : VectorBundleOrientation F₁ E₁ (Fin m))
    (o₂ : VectorBundleOrientation F₂ E₂ (Fin n)) (hm : finrank ℝ F₁ = m) (hn : finrank ℝ F₂ = n)
    (ω₁ : Orientation ℝ F₁ (Fin m)) (ω₂ : Orientation ℝ F₂ (Fin n))
    {g₁ : (TopPair.ofSubset (X := TopCat.of F₁) ({0}ᶜ : Set F₁)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F₁)}
    {g₂ : (TopPair.ofSubset (X := TopCat.of F₂) ({0}ᶜ : Set F₂)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F₂)}
    (hg₁ : Submodule.span K {g₁} = ⊤) (hg₂ : Submodule.span K {g₂} = ⊤) :
    IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂)
      ((o₁.prod o₂ hm hn).thomClassOfModel
        (by rw [Fintype.card_fin, Module.finrank_prod, hm, hn]) (ω₁.prod ω₂ hm hn)
        (complSingletonPairCross K (0 : F₁) (0 : F₂) (λ_ (ModuleCat.of K K)).inv
          (λ_ (ModuleCat.of K K)).hom _ _ _ Module.finrank_prod.symm
          isOpen_compl_singleton isOpen_compl_singleton g₁ g₂)) :=
  isThomClass_thomClassOfModel_prod_of_linearEquiv_of_isIso o₁ o₂ hm hn ω₁ ω₂
    (.refl K K) (.refl K K) (.refl K K) (.refl K K) hg₁ hg₂

end Whitney

end VectorBundleOrientation

end TauCeti
