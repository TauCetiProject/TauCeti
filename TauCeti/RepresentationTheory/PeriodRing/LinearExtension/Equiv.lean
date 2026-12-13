/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic

/-!
# Transport of linear-extension operator sums along intertwining maps and equivalences

Given an intertwining map `p : ρ₁.IntertwiningMap ρ₂`, a linear map `q : W₁ →ₗ[F] W₂`, and finite
families of maps `u₁ i : V₁ →ₗ[F] W₁`, `u₂ i : V₂ →ₗ[F] W₂` and operators `f₁ i`, `f₂ i`
intertwined by `p` and `q`, this file proves the intertwining identity for finite operator sums
`∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i` and deduces equivalence of vanishing when `p` and `q` come
from equivalences `eV : ρ₁.Equiv ρ₂` and `eW : W₁ ≃ₗ[F] W₂`.

## Main results

* `Representation.baseChange_comp_sum_periodLinearExt`: `q.baseChange B` and
  `p.toLinearMap.baseChange B` intertwine `∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i` and
  `∑ i ∈ s, (u₂ i).baseChange B ∘ₗ β₂ i`.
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

/-- Base changes of an intertwining map `p : ρ₁.IntertwiningMap ρ₂` and a linear map
`q : W₁ →ₗ[F] W₂` intertwine finite operator sums `∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i` and
`∑ i ∈ s, (u₂ i).baseChange B ∘ₗ β₂ i` whenever `p` and `q` intertwine `u₁ i` with `u₂ i` and
`f₁ i` with `f₂ i`. -/
theorem baseChange_comp_sum_periodLinearExt
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (p : ρ₁.IntertwiningMap ρ₂) (q : W₁ →ₗ[F] W₂)
    (hbij₁ : Function.Bijective (ρ₁.periodComparison B E))
    (hbij₂ : Function.Bijective (ρ₂.periodComparison B E))
    (s : Finset α) (u₁ : α → V₁ →ₗ[F] W₁) (u₂ : α → V₂ →ₗ[F] W₂)
    (hu : ∀ i ∈ s, ∀ v : V₁, q (u₁ i v) = u₂ i (p v))
    (φ : α → B →ₐ[F] B) (f₁ : α → Module.End F V₁) (f₂ : α → Module.End F V₂)
    (hf : ∀ i ∈ s, ∀ v : V₁, p (f₁ i v) = f₂ i (p v))
    (hφE : ∀ i, ∀ e : E, φ i (algebraMap E B e) = algebraMap E B e)
    (hmem₁ : ∀ i, ∀ x ∈ ρ₁.periodInvariants B E,
      TensorProduct.map (φ i).toLinearMap (f₁ i) x ∈ ρ₁.periodInvariants B E)
    (hmem₂ : ∀ i, ∀ y ∈ ρ₂.periodInvariants B E,
      TensorProduct.map (φ i).toLinearMap (f₂ i) y ∈ ρ₂.periodInvariants B E) :
    q.baseChange B ∘ₗ
        (∑ i ∈ s, (u₁ i).baseChange B ∘ₗ
          ρ₁.periodLinearExt B E hbij₁
            (ρ₁.periodInvariantsEnd B E (φ i) (f₁ i) (hφE i) (hmem₁ i))) =
      (∑ i ∈ s, (u₂ i).baseChange B ∘ₗ
          ρ₂.periodLinearExt B E hbij₂
            (ρ₂.periodInvariantsEnd B E (φ i) (f₂ i) (hφE i) (hmem₂ i))) ∘ₗ
        p.toLinearMap.baseChange B := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hu_bc : q.baseChange B ∘ₗ (u₁ i).baseChange B =
      (u₂ i).baseChange B ∘ₗ p.toLinearMap.baseChange B := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    congr 1; exact LinearMap.ext (hu i hi)
  have hβ := ρ₁.baseChange_comp_periodLinearExt p hbij₁ hbij₂ (φ i) (f₁ i) (f₂ i)
    (hf i hi) (hφE i) (hmem₁ i) (hmem₂ i)
  calc
    q.baseChange B ((u₁ i).baseChange B
        (ρ₁.periodLinearExt B E hbij₁
          (ρ₁.periodInvariantsEnd B E (φ i) (f₁ i) (hφE i) (hmem₁ i)) x))
      = (q.baseChange B ∘ₗ (u₁ i).baseChange B)
          (ρ₁.periodLinearExt B E hbij₁
            (ρ₁.periodInvariantsEnd B E (φ i) (f₁ i) (hφE i) (hmem₁ i)) x) := rfl
    _ = (u₂ i).baseChange B
          ((p.toLinearMap.baseChange B ∘ₗ ρ₁.periodLinearExt B E hbij₁
            (ρ₁.periodInvariantsEnd B E (φ i) (f₁ i) (hφE i) (hmem₁ i))) x) := by
          rw [hu_bc]; rfl
    _ = (u₂ i).baseChange B
          (ρ₂.periodLinearExt B E hbij₂
            (ρ₂.periodInvariantsEnd B E (φ i) (f₂ i) (hφE i) (hmem₂ i))
            (p.toLinearMap.baseChange B x)) := by
          rw [hβ]; rfl

/-- Transporting a vanishing relation for a finite sum `∑ i ∈ s, (u₁ i).baseChange B ∘ₗ β₁ i` of
linear extensions along a representation equivalence `eV : ρ₁.Equiv ρ₂` and a linear equivalence
`eW : W₁ ≃ₗ[F] W₂` intertwining `u₁ i` with `u₂ i` and `f₁ i` with `f₂ i`. -/
theorem sum_baseChange_comp_periodLinearExt_eq_zero_iff_of_equiv
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (eV : ρ₁.Equiv ρ₂) (eW : W₁ ≃ₗ[F] W₂)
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
  let bV := eV.toLinearEquiv.baseChange F B V₁ V₂
  let bW := eW.baseChange F B W₁ W₂
  have hcomm : bW.toLinearMap ∘ₗ
      (∑ i ∈ s, (u₁ i).baseChange B ∘ₗ
        ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E (φ i) (f₁ i) (hφE i) (hmem₁ i))) =
      (∑ i ∈ s, (u₂ i).baseChange B ∘ₗ
        ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E (φ i) (f₂ i) (hφE i) (hmem₂ i))) ∘ₗ
      bV.toLinearMap := by
    simpa only [bV, bW, LinearEquiv.coe_baseChange] using
      baseChange_comp_sum_periodLinearExt B E eV.toIntertwiningMap eW.toLinearMap
        hbij₁ hbij₂ s u₁ u₂ hu φ f₁ f₂ hf hφE hmem₁ hmem₂
  rw [← bW.comp_toLinearMap_eq_iff _ 0, LinearMap.comp_zero, hcomm,
    ← LinearMap.zero_comp bV.toLinearMap, bV.eq_comp_toLinearMap_iff]

end Representation
