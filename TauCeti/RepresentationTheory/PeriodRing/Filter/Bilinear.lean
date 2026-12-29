/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic

import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Filter-based bilinear maps and tensor products of period-admissible representations

For representations `ρ₁`, `ρ₂`, `ρ₃` of a monoid `G` over a commutative semiring `F`, a commutative
`F`-algebra `B` with a `G`-action by `F`-algebra endomorphisms, a semiring `E` of `G`-invariant
scalars, and a filter `l : Filter G`, a `G`-equivariant `F`-bilinear map
`Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` extends by scalars to a `B`-bilinear map on `B ⊗[F] Vᵢ` commuting with
`periodAction B`, inducing an `E`-bilinear map on `periodInvariantsFilter B E l`. When
`TensorProduct.lift Φ` is surjective, admissibility along `l` passes from `ρ₁` and `ρ₂` to `ρ₃`; in
particular, admissibility along `l` is closed under tensor products. Moreover, the `B`-bilinear
extension of `Φ` intertwines any `B`-linear endomorphisms agreeing with `φ ⊗ fᵢ` on
`periodInvariantsFilter B E l`.

## Main definitions and results

* `Representation.liftBaseChange_mem_periodInvariantsFilter`: the `B`-bilinear scalar extension of
  `Φ` preserves `periodInvariantsFilter B E l`.
* `Representation.periodInvariantsFilter.bilinearMap` and `coe_bilinearMap`: the induced
  `E`-bilinear map on `periodInvariantsFilter B E l` and its coercion to `B ⊗[F] V₃`.
* `Representation.periodComparisonFilter_surjective_of_bilinear` and
  `Representation.periodComparisonFilter_surjective_tprod`: closure of admissibility along `l`
  under surjective `G`-equivariant bilinear maps and tensor products.
* `Representation.liftBaseChange_compl₁₂_eq_compr₂_of_periodComparisonFilter_surjective`:
  intertwining of `B`-linear extensions agreeing with `φ ⊗ fᵢ` on `periodInvariantsFilter B E l`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Ch. 5.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicHodge/Crystalline/Basic.lean` (`New.Lift.baseChangePairing`) and
`src/Lib/PadicHodge/Crystalline/Regularity.lean`
(`New.Period.baseChangePairing_mem_fixedPeriods`, `New.Period.IsAdmissible.of_bilinear`,
`New.Period.linearFrob_baseChangePairing`),
in the `Representation.periodInvariantsFilter` and `Representation.periodComparisonFilter`
framework.
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B E : Type*) {V₁ V₂ V₃ : Type*} [CommSemiring F] [Monoid G]
  [CommSemiring B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommMonoid V₁] [Module F V₁] [AddCommMonoid V₂] [Module F V₂]
  [AddCommMonoid V₃] [Module F V₃]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- The `B`-bilinear scalar extension of a `G`-equivariant `F`-bilinear map `Φ` preserves
filter-based period invariants `periodInvariantsFilter B E l`. -/
theorem liftBaseChange_mem_periodInvariantsFilter (l : Filter G)
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    {x : B ⊗[F] V₁} {y : B ⊗[F] V₂}
    (hx : x ∈ ρ₁.periodInvariantsFilter B E l) (hy : y ∈ ρ₂.periodInvariantsFilter B E l) :
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x y ∈
      ρ₃.periodInvariantsFilter B E l :=
  (ρ₃.mem_periodInvariantsFilter_iff l).mpr <|
    (((ρ₁.mem_periodInvariantsFilter_iff l).mp hx).and
      ((ρ₂.mem_periodInvariantsFilter_iff l).mp hy)).mono fun g ⟨hgx, hgy⟩ ↦ by
      rw [← periodAction_liftBaseChange Φ hΦ g, hgx, hgy]

/-- A `G`-equivariant `F`-bilinear map `Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` induces an `E`-bilinear map on
filter-based period invariants `periodInvariantsFilter B E l`. -/
noncomputable def periodInvariantsFilter.bilinearMap (l : Filter G)
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂)) :
    ρ₁.periodInvariantsFilter B E l →ₗ[E]
      ρ₂.periodInvariantsFilter B E l →ₗ[E] ρ₃.periodInvariantsFilter B E l :=
  LinearMap.restrictScalarsRange₂
    (ρ₁.periodInvariantsFilter B E l).subtype (ρ₂.periodInvariantsFilter B E l).subtype
    (ρ₃.periodInvariantsFilter B E l).subtype Subtype.val_injective
    ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B) fun x y ↦
    ⟨⟨_, liftBaseChange_mem_periodInvariantsFilter B E l Φ hΦ x.property y.property⟩, rfl⟩

variable {B E} in
/-- Evaluating `periodInvariantsFilter.bilinearMap` agrees with the `B`-bilinear extension of
`Φ`. -/
@[simp]
theorem periodInvariantsFilter.coe_bilinearMap (l : Filter G)
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (x : ρ₁.periodInvariantsFilter B E l) (y : ρ₂.periodInvariantsFilter B E l) :
    ((periodInvariantsFilter.bilinearMap B E l Φ hΦ x y :
        ρ₃.periodInvariantsFilter B E l) : B ⊗[F] V₃) =
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x.val y.val :=
  LinearMap.restrictScalarsRange₂_apply
    (ρ₁.periodInvariantsFilter B E l).subtype (ρ₂.periodInvariantsFilter B E l).subtype
    (ρ₃.periodInvariantsFilter B E l).subtype Subtype.val_injective _ _ x y

/-- If `ρ₁` and `ρ₂` have surjective `periodComparisonFilter B E l` and `Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃`
is a `G`-equivariant bilinear map with `TensorProduct.lift Φ` surjective, then `ρ₃` has surjective
`periodComparisonFilter B E l`. -/
theorem periodComparisonFilter_surjective_of_bilinear (l : Filter G)
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (hsurj : Function.Surjective (TensorProduct.lift Φ))
    (h₁ : Function.Surjective (ρ₁.periodComparisonFilter B E l))
    (h₂ : Function.Surjective (ρ₂.periodComparisonFilter B E l)) :
    Function.Surjective (ρ₃.periodComparisonFilter B E l) := by
  let ΦB := (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
  have hrange : Submodule.map₂ ΦB ⊤ ⊤ ≤ LinearMap.range (ρ₃.periodComparisonFilter B E l) := by
    rw [← (ρ₁.periodComparisonFilter_surjective_iff_span_eq_top l).mp h₁,
      ← (ρ₂.periodComparisonFilter_surjective_iff_span_eq_top l).mp h₂,
      range_periodComparisonFilter, Submodule.map₂_span_span, Submodule.span_le]
    exact Set.image2_subset_iff.mpr fun x₁ hx₁ x₂ hx₂ ↦
      Submodule.subset_span (liftBaseChange_mem_periodInvariantsFilter B E l Φ hΦ hx₁ hx₂)
  let S : Submodule F V₃ :=
    ((LinearMap.range (ρ₃.periodComparisonFilter B E l)).restrictScalars F).comap
      (TensorProduct.mk F B V₃ 1)
  have hmap₂_le : Submodule.map₂ Φ ⊤ ⊤ ≤ S :=
    Submodule.map₂_le.mpr fun v₁ _ v₂ _ ↦ by
      simpa only [S, Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
        ΦB, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearMap.baseChangeHom_apply,
        one_smul, LinearMap.baseChange_tmul] using
        hrange (Submodule.apply_mem_map₂ ΦB
          (Submodule.mem_top (x := (1 : B) ⊗ₜ[F] v₁))
          (Submodule.mem_top (x := (1 : B) ⊗ₜ[F] v₂)))
  have htop : Submodule.map₂ Φ (⊤ : Submodule F V₁) (⊤ : Submodule F V₂) = ⊤ := by
    rw [TensorProduct.map₂_eq_range_lift_comp_mapIncl, LinearMap.range_eq_top]
    exact hsurj.comp (TensorProduct.map_surjective
      (fun v ↦ ⟨⟨v, Submodule.mem_top⟩, rfl⟩) (fun v ↦ ⟨⟨v, Submodule.mem_top⟩, rfl⟩))
  exact LinearMap.surjective_of_one_tmul_mem_range (ρ₃.periodComparisonFilter B E l) fun v₃ ↦
    hmap₂_le (htop ▸ Submodule.mem_top)

/-- Tensor products preserve surjectivity of `periodComparisonFilter B E l`. -/
theorem periodComparisonFilter_surjective_tprod (l : Filter G)
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (h₁ : Function.Surjective (ρ₁.periodComparisonFilter B E l))
    (h₂ : Function.Surjective (ρ₂.periodComparisonFilter B E l)) :
    Function.Surjective ((ρ₁.tprod ρ₂).periodComparisonFilter B E l) :=
  periodComparisonFilter_surjective_of_bilinear B E l (TensorProduct.mk F V₁ V₂) (fun _ _ _ ↦ rfl)
    (fun x ↦ ⟨x, by simp only [TensorProduct.lift_mk, LinearMap.id_coe, id_eq]⟩) h₁ h₂

/-- The `B`-bilinear extension of a `G`-equivariant `F`-bilinear map `Φ` intertwining `f₁, f₂, f₃`
intertwines any `B`-linear endomorphisms `β₁, β₂, β₃` agreeing with `φ ⊗ fᵢ` on
`periodInvariantsFilter B E l`, provided `ρ₁` and `ρ₂` are admissible along `l`. -/
theorem liftBaseChange_compl₁₂_eq_compr₂_of_periodComparisonFilter_surjective (l : Filter G)
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (hsurj₁ : Function.Surjective (ρ₁.periodComparisonFilter B E l))
    (hsurj₂ : Function.Surjective (ρ₂.periodComparisonFilter B E l))
    (φ : B →ₐ[F] B) (f₁ : Module.End F V₁) (f₂ : Module.End F V₂) (f₃ : Module.End F V₃)
    (hf : ∀ v₁ v₂, Φ (f₁ v₁) (f₂ v₂) = f₃ (Φ v₁ v₂))
    {β₁ : Module.End B (B ⊗[F] V₁)} {β₂ : Module.End B (B ⊗[F] V₂)}
    {β₃ : Module.End B (B ⊗[F] V₃)}
    (hβ₁ : ∀ x ∈ ρ₁.periodInvariantsFilter B E l,
      β₁ x = TensorProduct.map φ.toLinearMap f₁ x)
    (hβ₂ : ∀ x ∈ ρ₂.periodInvariantsFilter B E l,
      β₂ x = TensorProduct.map φ.toLinearMap f₂ x)
    (hβ₃ : ∀ x ∈ ρ₃.periodInvariantsFilter B E l,
      β₃ x = TensorProduct.map φ.toLinearMap f₃ x) :
    ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B).compl₁₂ β₁ β₂ =
      ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B).compr₂ β₃ := by
  refine LinearMap.ext_on ((ρ₁.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj₁)
    fun x₁ hx₁ ↦ ?_
  refine LinearMap.ext_on ((ρ₂.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj₂)
    fun x₂ hx₂ ↦ ?_
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, hβ₁ x₁ hx₁, hβ₂ x₂ hx₂]
  rw [hβ₃ _ (liftBaseChange_mem_periodInvariantsFilter B E l Φ hΦ hx₁ hx₂)]
  exact Φ.liftBaseChange_tensorMap φ f₁ f₂ f₃ hf x₁ x₂

end Representation
