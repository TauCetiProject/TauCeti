/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Bilinear

/-!
# Bilinear maps and tensor products of period-admissible representations

Global (`l = ⊤`) specializations of the filter-based bilinear-map and tensor-product admissibility
theorems in `TauCeti.RepresentationTheory.PeriodRing.Filter.Bilinear`: when
`Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` is a `G`-equivariant `F`-bilinear map with `TensorProduct.lift Φ`
surjective, surjectivity of `periodComparison B E` passes from `ρ₁` and `ρ₂` to `ρ₃`; in
particular, surjectivity of `periodComparison B E` is closed under tensor products.

## Main results

* `Representation.periodComparison_surjective_of_bilinear`: closure under surjective bilinear maps
  (the `l = ⊤` case of `Representation.periodComparisonFilter_surjective_of_bilinear`).
* `Representation.periodComparison_surjective_tprod`: closure under tensor products (the `l = ⊤`
  case of `Representation.periodComparisonFilter_surjective_tprod`).

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Ch. 5.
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
