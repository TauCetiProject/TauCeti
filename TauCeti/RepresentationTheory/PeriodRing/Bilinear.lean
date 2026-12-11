/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Bilinear

/-!
# Bilinear maps, tensor products, and quotients of period-admissible representations

For representations `ρ₁`, `ρ₂`, `ρ₃` of a monoid `G` over a field `F`, a commutative `F`-algebra
`B` with a `G`-action by `F`-algebra endomorphisms, and a subring `E` of `G`-invariant scalars, a
`G`-equivariant `F`-bilinear map `Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` extends by scalars to a `B`-bilinear
map on `B ⊗[F] Vᵢ` commuting with `periodAction B`, inducing an `E`-bilinear map on Fontaine's
period invariants `D_B(V₁) × D_B(V₂) → D_B(V₃)`. When `TensorProduct.lift Φ` is surjective,
surjectivity of `periodComparison B E` passes from `ρ₁` and `ρ₂` to `ρ₃`; in particular,
admissibility is closed under tensor products and quotients.

## Main definitions and results

* `Representation.periodAction_liftBaseChange`: `periodAction B`-equivariance of the
  `B`-bilinear scalar extension of a `G`-equivariant bilinear map.
* `Representation.periodInvariants.bilinearMap`, `Representation.periodInvariants.coe_bilinearMap`:
  the induced `E`-bilinear map on `D_B` and its coercion to `B ⊗[F] V₃`.
* `Representation.periodComparison_surjective_of_bilinear`: closure under surjective bilinear maps.
* `Representation.periodComparison_surjective_tprod`: closure under tensor products.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Ch. 5.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicHodge/Crystalline/Basic.lean` (`New.Lift.baseChangePairing`,
`New.Lift.baseChangePairing_map`) and `src/Lib/PadicHodge/Crystalline/Regularity.lean`
(`New.Period.baseChangePairing_mem_fixedPeriods`, `New.Period.IsAdmissible.of_bilinear`),
in the `Representation.periodInvariants` and `Representation.periodComparison` framework.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B E : Type*) {V₁ V₂ V₃ : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [AddCommGroup V₃] [Module F V₃]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- A `G`-equivariant `F`-bilinear map `Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` induces an `E`-bilinear map
`D_B(V₁) →ₗ[E] D_B(V₂) →ₗ[E] D_B(V₃)` on Fontaine's period invariants via scalar extension. -/
noncomputable def periodInvariants.bilinearMap {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃} (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃)
    (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂)) :
    ρ₁.periodInvariants B E →ₗ[E] ρ₂.periodInvariants B E →ₗ[E] ρ₃.periodInvariants B E :=
  LinearMap.restrictScalarsRange₂
    (ρ₁.periodInvariants B E).subtype (ρ₂.periodInvariants B E).subtype
    (ρ₃.periodInvariants B E).subtype Subtype.val_injective
    ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B) fun x y ↦
    ⟨⟨(LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x.val y.val,
      ρ₃.mem_periodInvariants_iff.mpr fun g ↦ by
        rw [← periodAction_liftBaseChange Φ hΦ, ρ₁.mem_periodInvariants_iff.mp x.property g,
          ρ₂.mem_periodInvariants_iff.mp y.property g]⟩, rfl⟩

variable {B E} in
/-- Evaluating `periodInvariants.bilinearMap` agrees with the `B`-bilinear extension of `Φ`. -/
@[simp]
theorem periodInvariants.coe_bilinearMap {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃} (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃)
    (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (x : ρ₁.periodInvariants B E) (y : ρ₂.periodInvariants B E) :
    ((periodInvariants.bilinearMap B E Φ hΦ x y : ρ₃.periodInvariants B E) : B ⊗[F] V₃) =
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x.val y.val :=
  LinearMap.restrictScalarsRange₂_apply
    (ρ₁.periodInvariants B E).subtype (ρ₂.periodInvariants B E).subtype
    (ρ₃.periodInvariants B E).subtype Subtype.val_injective _ _ x y

/-- If `ρ₁` and `ρ₂` have surjective period comparison maps `periodComparison B E`, and
`Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` is a `G`-equivariant bilinear map with `TensorProduct.lift Φ`
surjective, then `ρ₃` has surjective period comparison map. -/
theorem periodComparison_surjective_of_bilinear {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃} (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃)
    (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (hsurj : Function.Surjective (TensorProduct.lift Φ))
    (h₁ : Function.Surjective (ρ₁.periodComparison B E))
    (h₂ : Function.Surjective (ρ₂.periodComparison B E)) :
    Function.Surjective (ρ₃.periodComparison B E) :=
  ρ₃.periodComparisonFilter_surjective_top_iff.mp <|
    periodComparisonFilter_surjective_of_bilinear B E ⊤ Φ hΦ hsurj
      (ρ₁.periodComparisonFilter_surjective_top_iff.mpr h₁)
      (ρ₂.periodComparisonFilter_surjective_top_iff.mpr h₂)

/-- Tensor products preserve surjectivity of `periodComparison B E`. -/
theorem periodComparison_surjective_tprod {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (h₁ : Function.Surjective (ρ₁.periodComparison B E))
    (h₂ : Function.Surjective (ρ₂.periodComparison B E)) :
    Function.Surjective ((ρ₁.tprod ρ₂).periodComparison B E) :=
  (ρ₁.tprod ρ₂).periodComparisonFilter_surjective_top_iff.mp <|
    periodComparisonFilter_surjective_tprod B E ⊤
      (ρ₁.periodComparisonFilter_surjective_top_iff.mpr h₁)
      (ρ₂.periodComparisonFilter_surjective_top_iff.mpr h₂)

end Representation
