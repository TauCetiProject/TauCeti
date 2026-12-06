/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic

/-!
# Transport of linear-extension operator sums along equivalences

Given a `G`-equivariant `F`-linear equivalence `eV : V₁ ≃ₗ[F] V₂` between representations `ρ₁` and
`ρ₂` of a monoid `G`, a linear equivalence `eW : W₁ ≃ₗ[F] W₂`, and finite families of maps
`u₁ i : V₁ →ₗ[F] W₁`, `u₂ i : V₂ →ₗ[F] W₂` and operators `f₁ i`, `f₂ i` intertwined by `eV` and
`eW`, this file transports vanishing of the finite operator sum
`∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i` across `eV` and `eW`.

## Main results

* `Representation.sum_baseChange_comp_periodLinearExt_eq_zero_iff_of_equiv`: vanishing of
  `∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i` on `B ⊗[F] V₁` is equivalent to vanishing of
  `∑ i ∈ s, (u₂ i).baseChange B ∘ₗ β₂ i` on `B ⊗[F] V₂`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B E : Type*) {V₁ V₂ W₁ W₂ α : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂] [Monoid G]
  [MulSemiringAction G B] [SMulCommClass G F B] [CommSemiring E] [Algebra E B]
  [SMulCommClass F E B] [SMulCommClass G E B]

/-- Transporting a vanishing relation for a finite sum `∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i` of
linear extensions along a `G`-equivariant linear equivalence `eV : V₁ ≃ₗ[F] V₂` and a linear
equivalence `eW : W₁ ≃ₗ[F] W₂` intertwining `u₁ i` with `u₂ i` and `f₁ i` with `f₂ i`. -/
theorem sum_baseChange_comp_periodLinearExt_eq_zero_iff_of_equiv
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (eV : V₁ ≃ₗ[F] V₂) (heV : ∀ (g : G) (v : V₁), ρ₂ g (eV v) = eV (ρ₁ g v))
    (eW : W₁ ≃ₗ[F] W₂)
    (hbij₁ : Function.Bijective (ρ₁.periodComparison B E))
    (hbij₂ : Function.Bijective (ρ₂.periodComparison B E))
    (s : Finset α) (u₁ : α → V₁ →ₗ[F] W₁) (u₂ : α → V₂ →ₗ[F] W₂)
    (hu : ∀ i ∈ s, ∀ v : V₁, eW (u₁ i v) = u₂ i (eV v))
    (φ : α → B →ₐ[F] B) (f₁ : α → Module.End F V₁) (f₂ : α → Module.End F V₂)
    (hf : ∀ i ∈ s, ∀ v : V₁, eV (f₁ i v) = f₂ i (eV v))
    (hφE : ∀ i, ∀ e : E, φ i (algebraMap E B e) = algebraMap E B e)
    (hmem₁ : ∀ i, ∀ x ∈ ρ₁.periodInvariants B E,
      TensorProduct.map (φ i).toLinearMap (f₁ i) x ∈ ρ₁.periodInvariants B E)
    (hmem₂ : ∀ i, ∀ y ∈ ρ₂.periodInvariants B E,
      TensorProduct.map (φ i).toLinearMap (f₂ i) y ∈ ρ₂.periodInvariants B E) :
    (∑ i ∈ s, (u₁ i).baseChange B ∘ₗ
        ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E (φ i) (f₁ i) (hφE i) (hmem₁ i))) =
        0 ↔
      (∑ i ∈ s, (u₂ i).baseChange B ∘ₗ
        ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E (φ i) (f₂ i) (hφE i) (hmem₂ i))) =
        0 := by
  let p : ρ₁.IntertwiningMap ρ₂ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρ₁ ρ₂ eV.toLinearMap
      (fun g x ↦ (heV g x).symm)
  let β₁ (i : α) := ρ₁.periodLinearExt B E hbij₁
    (ρ₁.periodInvariantsEnd B E (φ i) (f₁ i) (hφE i) (hmem₁ i))
  let β₂ (i : α) := ρ₂.periodLinearExt B E hbij₂
    (ρ₂.periodInvariantsEnd B E (φ i) (f₂ i) (hφE i) (hmem₂ i))
  have hcomm : eW.toLinearMap.baseChange B ∘ₗ (∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i) =
      (∑ i ∈ s, (u₂ i).baseChange B ∘ₗ β₂ i) ∘ₗ eV.toLinearMap.baseChange B := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hu_bc : eW.toLinearMap.baseChange B ∘ₗ (u₁ i).baseChange B =
        (u₂ i).baseChange B ∘ₗ eV.toLinearMap.baseChange B := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
      congr 1; exact LinearMap.ext (hu i hi)
    have hβ : eV.toLinearMap.baseChange B ∘ₗ β₁ i = β₂ i ∘ₗ eV.toLinearMap.baseChange B :=
      ρ₁.baseChange_comp_periodLinearExt p hbij₁ hbij₂ (φ i) (f₁ i) (f₂ i)
        (hf i hi) (hφE i) (hmem₁ i) (hmem₂ i)
    have hstep : eW.toLinearMap.baseChange B ∘ₗ ((u₁ i).baseChange B ∘ₗ β₁ i) =
        ((u₂ i).baseChange B ∘ₗ β₂ i) ∘ₗ eV.toLinearMap.baseChange B := by
      rw [← LinearMap.comp_assoc, hu_bc, LinearMap.comp_assoc, hβ, ← LinearMap.comp_assoc]
    exact LinearMap.congr_fun hstep x
  constructor
  · intro h1
    rw [h1, LinearMap.comp_zero] at hcomm
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (eV.baseChange F B V₁ V₂).surjective y
    have hxy := LinearMap.congr_fun hcomm x
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, ← LinearEquiv.coe_baseChange,
      LinearEquiv.coe_toLinearMap] using hxy.symm
  · intro h2
    rw [h2, LinearMap.zero_comp] at hcomm
    refine LinearMap.ext fun x ↦ (eW.baseChange F B W₁ W₂).injective ?_
    have hx := LinearMap.congr_fun hcomm x
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
      ← LinearEquiv.coe_baseChange, LinearEquiv.coe_toLinearMap] using hx

end Representation
