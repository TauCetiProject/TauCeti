/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible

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
* `Representation.periodComparison_surjective_trivial`: surjectivity of `periodComparison B E`
  for the trivial representation.
* `Representation.periodComparison_surjective_of_bilinear`: closure under surjective bilinear maps.
* `Representation.periodComparison_surjective_tprod`: closure under tensor products.
* `Representation.periodComparison_surjective_of_surjective`: closure under equivariant quotients.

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

variable {B} in
/-- The `B`-bilinear scalar extension of a `G`-equivariant `F`-bilinear map `Φ` is equivariant
for the diagonal action `periodAction B`. -/
theorem periodAction_liftBaseChange {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃} (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃)
    (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (g : G) (x : B ⊗[F] V₁) (y : B ⊗[F] V₂) :
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
        (ρ₁.periodAction B g x) (ρ₂.periodAction B g y) =
      ρ₃.periodAction B g ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x y) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul b₁ v₁ =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | tmul b₂ v₂ =>
      simp only [periodAction_tmul, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
        LinearMap.baseChangeHom_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
        smul_tmul', smul_eq_mul, smul_mul', hΦ]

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

/-- The trivial representation has surjective period comparison map `periodComparison B E`. -/
theorem periodComparison_surjective_trivial {V : Type*} [AddCommGroup V] [Module F V] :
    Function.Surjective ((Representation.trivial F G V).periodComparison B E) := by
  refine fun z ↦ TensorProduct.inductionOn (motive := fun z ↦
    z ∈ LinearMap.range ((Representation.trivial F G V).periodComparison B E)) z
    (fun b v ↦ ?_) (fun _ _ ha hb ↦ add_mem ha hb)
  have hv : (1 : B) ⊗ₜ[F] v ∈ (Representation.trivial F G V).periodInvariants B E :=
    (Representation.trivial F G V).mem_periodInvariants_iff.mpr fun g ↦ by simp
  exact ⟨b ⊗ₜ ⟨(1 : B) ⊗ₜ v, hv⟩, by simp [smul_tmul']⟩

/-- If `ρ₁` and `ρ₂` have surjective period comparison maps `periodComparison B E`, and
`Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` is a `G`-equivariant bilinear map with `TensorProduct.lift Φ`
surjective, then `ρ₃` has surjective period comparison map. -/
theorem periodComparison_surjective_of_bilinear {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃} (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃)
    (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (hsurj : Function.Surjective (TensorProduct.lift Φ))
    (h₁ : Function.Surjective (ρ₁.periodComparison B E))
    (h₂ : Function.Surjective (ρ₂.periodComparison B E)) :
    Function.Surjective (ρ₃.periodComparison B E) := by
  let ΦB := (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
  have hrange (x₁ : B ⊗[E] ρ₁.periodInvariants B E) (x₂ : B ⊗[E] ρ₂.periodInvariants B E) :
      ΦB (ρ₁.periodComparison B E x₁) (ρ₂.periodComparison B E x₂) ∈
        LinearMap.range (ρ₃.periodComparison B E) := by
    induction x₁ using TensorProduct.inductionOn with
    | add _ _ ha hb => simpa only [map_add, LinearMap.add_apply] using add_mem ha hb
    | tmul b₁ d₁ =>
      induction x₂ using TensorProduct.inductionOn with
      | add _ _ ha hb => simpa only [map_add] using add_mem ha hb
      | tmul b₂ d₂ =>
        refine ⟨(b₁ * b₂) ⊗ₜ periodInvariants.bilinearMap B E Φ hΦ d₁ d₂, ?_⟩
        simp only [periodComparison_tmul, periodInvariants.coe_bilinearMap, map_smul,
          LinearMap.smul_apply, ← mul_smul, mul_comm b₁ b₂, ΦB]
  have hpure (v₁ : V₁) (v₂ : V₂) :
      (1 : B) ⊗ₜ[F] Φ v₁ v₂ ∈ LinearMap.range (ρ₃.periodComparison B E) := by
    obtain ⟨x₁, hx₁⟩ := h₁ ((1 : B) ⊗ₜ v₁)
    obtain ⟨x₂, hx₂⟩ := h₂ ((1 : B) ⊗ₜ v₂)
    simpa only [hx₁, hx₂, ΦB, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
      LinearMap.baseChangeHom_apply, one_smul, LinearMap.baseChange_tmul] using hrange x₁ x₂
  have hone (v₃ : V₃) : (1 : B) ⊗ₜ[F] v₃ ∈ LinearMap.range (ρ₃.periodComparison B E) := by
    obtain ⟨t, rfl⟩ := hsurj v₃
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simpa only [map_add, tmul_add] using add_mem ha hb
    | tmul v₁ v₂ => simpa only [TensorProduct.lift.tmul] using hpure v₁ v₂
  exact fun z ↦ TensorProduct.inductionOn (motive := fun z ↦
      z ∈ LinearMap.range (ρ₃.periodComparison B E)) z
    (fun b v₃ ↦ by
      simpa only [smul_tmul', smul_eq_mul, mul_one] using Submodule.smul_mem _ b (hone v₃))
    (fun _ _ ha hb ↦ add_mem ha hb)

/-- Tensor products preserve surjectivity of `periodComparison B E`. -/
theorem periodComparison_surjective_tprod {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    (h₁ : Function.Surjective (ρ₁.periodComparison B E))
    (h₂ : Function.Surjective (ρ₂.periodComparison B E)) :
    Function.Surjective ((ρ₁.tprod ρ₂).periodComparison B E) :=
  periodComparison_surjective_of_bilinear B E (TensorProduct.mk F V₁ V₂) (fun _ _ _ ↦ rfl)
    (fun x ↦ ⟨x, by simp only [TensorProduct.lift_mk, LinearMap.id_coe, id_eq]⟩) h₁ h₂

/-- Equivariant quotients preserve surjectivity of `periodComparison B E`. -/
theorem periodComparison_surjective_of_surjective {ρ₁ : Representation F G V₁}
    {ρ₃ : Representation F G V₃} (f : V₁ →ₗ[F] V₃) (hf : ∀ g v, f (ρ₁ g v) = ρ₃ g (f v))
    (hsurj : Function.Surjective f) (h₁ : Function.Surjective (ρ₁.periodComparison B E)) :
    Function.Surjective (ρ₃.periodComparison B E) :=
  periodComparison_surjective_of_bilinear B E (ρ₁ := Representation.trivial F G F)
    (ρ₂ := ρ₁) ((LinearMap.lsmul F V₃).compl₂ f) (fun g c v ↦ by simp [hf])
    (fun v₃ ↦ let ⟨v₁, hv₁⟩ := hsurj v₃; ⟨(1 : F) ⊗ₜ v₁, by simp [hv₁]⟩)
    (periodComparison_surjective_trivial B E) h₁

end Representation
