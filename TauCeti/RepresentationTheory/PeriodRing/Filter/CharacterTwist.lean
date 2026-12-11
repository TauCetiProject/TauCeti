/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.RepresentationTheory.PeriodRing.Bilinear
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic

import TauCeti.Algebra.Polynomial.Eval.Degree
import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.RepresentationTheory.Character.Twist

/-!
# Filter-based bilinear maps and character twists of period-admissible representations

Extending `TauCeti.RepresentationTheory.PeriodRing.Bilinear` and
`TauCeti.RepresentationTheory.PeriodRing.CharacterTwist` to period invariants along an arbitrary
filter `l : Filter G` (in particular the neighbourhood filter `𝓝 1` for potentially crystalline
representations), we prove:

* `Representation.periodInvariantsFilter.bilinearMap` and `coe_bilinearMap`: a `G`-equivariant
  `F`-bilinear map `Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` induces an `E`-bilinear map on
  `periodInvariantsFilter B E l`.
* `Representation.periodComparisonFilter_surjective_of_bilinear` and
  `Representation.periodComparisonFilter_surjective_tprod`: admissibility along `l` passes through
  surjective `G`-equivariant bilinear maps and tensor products.
* `Representation.periodComparisonFilter_surjective_of_smul_twist`: twisting an `R`-linear
  representation `ρ` by a scalar character `ρ_μ` preserves admissibility along `l`.
* `Representation.liftBaseChange_comp_of_periodComparisonFilter_surjective`,
  `Representation.mul_lsmul_baseChange_eq_of_smul_twist_filter`,
  `Representation.eq_lsmul_baseChange_mul_of_smul_twist_filter`, and
  `Representation.eval₂_eq_zero_of_smul_twist_filter`: for `B`-linear extensions `β_μ`, `β`, `β'`
  of `φ ⊗ f_μ`, `φ ⊗ f`, `φ ⊗ f'` on `periodInvariantsFilter B E l`, if `X - C c` annihilates
  `β_μ` and `Q (c X)` annihilates `β`, then `β' = c • β` and `Q` annihilates `β'`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Ch. 5.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Characters.lean` (`New.GaloisRep.isAdmissible_twist`,
`New.GaloisRep.PolyKillsAt.twist`).
-/

public section

open Filter Module Polynomial TensorProduct
open scoped Polynomial TensorProduct

namespace Representation

section FilterBilinear

variable {F G : Type*} (B E : Type*) {V₁ V₂ V₃ : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [AddCommGroup V₃] [Module F V₃]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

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
    ⟨⟨(LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x.val y.val,
      (ρ₃.mem_periodInvariantsFilter_iff l).mpr <|
        (((ρ₁.mem_periodInvariantsFilter_iff l).mp x.property).and
          ((ρ₂.mem_periodInvariantsFilter_iff l).mp y.property)).mono fun g ⟨hx, hy⟩ ↦ by
          rw [← periodAction_liftBaseChange Φ hΦ g, hx, hy]⟩, rfl⟩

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
  have hrange (x₁ : B ⊗[E] ρ₁.periodInvariantsFilter B E l)
      (x₂ : B ⊗[E] ρ₂.periodInvariantsFilter B E l) :
      ΦB (ρ₁.periodComparisonFilter B E l x₁) (ρ₂.periodComparisonFilter B E l x₂) ∈
        LinearMap.range (ρ₃.periodComparisonFilter B E l) := by
    induction x₁ using TensorProduct.inductionOn with
    | add _ _ ha hb => simpa only [map_add, LinearMap.add_apply] using add_mem ha hb
    | tmul b₁ d₁ =>
      induction x₂ using TensorProduct.inductionOn with
      | add _ _ ha hb => simpa only [map_add] using add_mem ha hb
      | tmul b₂ d₂ =>
        refine ⟨(b₁ * b₂) ⊗ₜ periodInvariantsFilter.bilinearMap B E l Φ hΦ d₁ d₂, ?_⟩
        simp only [periodComparisonFilter_tmul, periodInvariantsFilter.coe_bilinearMap, map_smul,
          LinearMap.smul_apply, ← mul_smul, mul_comm b₁ b₂, ΦB]
  have hpure (v₁ : V₁) (v₂ : V₂) :
      (1 : B) ⊗ₜ[F] Φ v₁ v₂ ∈ LinearMap.range (ρ₃.periodComparisonFilter B E l) := by
    obtain ⟨x₁, hx₁⟩ := h₁ ((1 : B) ⊗ₜ v₁)
    obtain ⟨x₂, hx₂⟩ := h₂ ((1 : B) ⊗ₜ v₂)
    simpa only [hx₁, hx₂, ΦB, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
      LinearMap.baseChangeHom_apply, one_smul, LinearMap.baseChange_tmul] using hrange x₁ x₂
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
  intro w
  induction w using TensorProduct.inductionOn with
  | add _ _ ha hb => exact add_mem ha hb
  | tmul b v₃ =>
    have h1 : (1 : B) ⊗ₜ[F] v₃ ∈ LinearMap.range (ρ₃.periodComparisonFilter B E l) := by
      obtain ⟨t, rfl⟩ := hsurj v₃
      induction t using TensorProduct.inductionOn with
      | add _ _ ha hb => simpa only [map_add, tmul_add] using add_mem ha hb
      | tmul v₁ v₂ => simpa only [TensorProduct.lift.tmul] using hpure v₁ v₂
    simpa only [smul_tmul', smul_eq_mul, mul_one] using Submodule.smul_mem _ b h1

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
theorem liftBaseChange_comp_of_periodComparisonFilter_surjective (l : Filter G)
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
  have hmem : (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x₁ x₂ ∈
      ρ₃.periodInvariantsFilter B E l :=
    periodInvariantsFilter.coe_bilinearMap l Φ hΦ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ▸
      (periodInvariantsFilter.bilinearMap B E l Φ hΦ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).property
  rw [hβ₃ _ hmem]
  exact Φ.liftBaseChange_tensorMap φ f₁ f₂ f₃ hf x₁ x₂

end FilterBilinear

section FilterCharacterTwist

variable {F G : Type*} (B E : Type*) {R V : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [AddCommGroup V] [Module F V] [CommRing R] [Algebra F R] [Module R V] [IsScalarTower F R V]
  {ρ_μ : Representation F G R} {ρ ρ' : Representation F G V} {μ : G → R}

/-- Admissibility along a filter `l` (`Function.Surjective (periodComparisonFilter B E l)`) passes
from `ρ` and the scalar character `ρ_μ` (`ρ_μ g a = μ g * a`) to the twist
`ρ'` (`ρ' g v = μ g • ρ g v`). -/
theorem periodComparisonFilter_surjective_of_smul_twist (l : Filter G)
    (hμ : ∀ g a, ρ_μ g a = μ g * a) (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v)
    (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparisonFilter B E l))
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Function.Surjective (ρ'.periodComparisonFilter B E l) :=
  periodComparisonFilter_surjective_of_bilinear B E l (Algebra.lsmul F F V).toLinearMap
    (lsmul_equivariant_of_smul_twist hμ hρR hρ') (fun v ↦ ⟨(1 : R) ⊗ₜ[F] v, by simp⟩)
    hsurj_μ hsurj

/-- On `ρ' = μ • ρ` admissible along `l`, if `B`-linear extensions `β_μ, β, β'` agree with
`φ ⊗ f_μ`, `φ ⊗ f`, `φ ⊗ f'` on `periodInvariantsFilter B E l` and `β_μ (1 ⊗ a) = 1 ⊗ b`, then
`β' * (Algebra.lsmul F F V a).baseChange B = (Algebra.lsmul F F V b).baseChange B * β`. -/
theorem mul_lsmul_baseChange_eq_of_smul_twist_filter (l : Filter G)
    (hμ : ∀ g a, ρ_μ g a = μ g * a) (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v)
    (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparisonFilter B E l))
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    {β_μ : Module.End B (B ⊗[F] R)} {β β' : Module.End B (B ⊗[F] V)}
    (hβ_μ : ∀ x ∈ ρ_μ.periodInvariantsFilter B E l,
      β_μ x = TensorProduct.map φ.toLinearMap f_μ x)
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l,
      β x = TensorProduct.map φ.toLinearMap f x)
    (hβ' : ∀ x ∈ ρ'.periodInvariantsFilter B E l,
      β' x = TensorProduct.map φ.toLinearMap f' x) {a b : R}
    (hab : β_μ ((1 : B) ⊗ₜ[F] a) = (1 : B) ⊗ₜ[F] b) :
    β' * (Algebra.lsmul F F V a).baseChange B = (Algebra.lsmul F F V b).baseChange B * β := by
  have hcomp := liftBaseChange_comp_of_periodComparisonFilter_surjective B E l
    (Algebra.lsmul F F V).toLinearMap (lsmul_equivariant_of_smul_twist hμ hρR hρ')
    hsurj_μ hsurj φ f_μ f f' hf hβ_μ hβ hβ'
  refine LinearMap.ext fun x ↦ ?_
  have hx := (LinearMap.congr_fun₂ hcomp ((1 : B) ⊗ₜ[F] a) x).symm
  simpa [hab, mul_apply_eq_comp] using hx

/-- On `ρ' = μ • ρ` admissible along `l`, if `β_μ (1 ⊗ 1) = 1 ⊗ c`, then
`β' = (Algebra.lsmul F F V c).baseChange B * β`. -/
theorem eq_lsmul_baseChange_mul_of_smul_twist_filter (l : Filter G)
    (hμ : ∀ g a, ρ_μ g a = μ g * a) (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v)
    (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparisonFilter B E l))
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    {β_μ : Module.End B (B ⊗[F] R)} {β β' : Module.End B (B ⊗[F] V)}
    (hβ_μ : ∀ x ∈ ρ_μ.periodInvariantsFilter B E l,
      β_μ x = TensorProduct.map φ.toLinearMap f_μ x)
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l,
      β x = TensorProduct.map φ.toLinearMap f x)
    (hβ' : ∀ x ∈ ρ'.periodInvariantsFilter B E l,
      β' x = TensorProduct.map φ.toLinearMap f' x) {c : R}
    (hc : β_μ ((1 : B) ⊗ₜ[F] (1 : R)) = (1 : B) ⊗ₜ[F] c) :
    β' = (Algebra.lsmul F F V c).baseChange B * β := by
  simpa [LinearMap.baseChange_one] using
    mul_lsmul_baseChange_eq_of_smul_twist_filter B E l hμ hρR hρ' hsurj_μ hsurj
      φ f_μ f f' hf hβ_μ hβ hβ' hc

/-- If `X - C c` annihilates `β_μ` on the character `ρ_μ` and `Q.comp (C c * X)` annihilates `β`
on `ρ`, then `Q` annihilates `β'` on the twist `ρ' = μ • ρ` along `l`. -/
theorem eval₂_eq_zero_of_smul_twist_filter (l : Filter G)
    (hμ : ∀ g a, ρ_μ g a = μ g * a) (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v)
    (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparisonFilter B E l))
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    {β_μ : Module.End B (B ⊗[F] R)} {β β' : Module.End B (B ⊗[F] V)}
    (hβ_μ : ∀ x ∈ ρ_μ.periodInvariantsFilter B E l,
      β_μ x = TensorProduct.map φ.toLinearMap f_μ x)
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l,
      β x = TensorProduct.map φ.toLinearMap f x)
    (hβ' : ∀ x ∈ ρ'.periodInvariantsFilter B E l,
      β' x = TensorProduct.map φ.toLinearMap f' x) {c : R} {Q : R[X]}
    (hkill_μ : (X - C c).eval₂
      ((Module.End.baseChangeHom F B R).comp (Algebra.lsmul F F R)).toRingHom β_μ = 0)
    (hkill : (Q.comp (C c * X)).eval₂
      ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom β = 0) :
    Q.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom β' = 0 := by
  have hβ_μ_eq : β_μ = (Algebra.lsmul F F R c).baseChange B := by
    rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hkill_μ
    exact hkill_μ.trans (LinearMap.baseChangeHom_apply F B R R _)
  have hpow (n : ℕ) : β' ^ n = (Algebra.lsmul F F V (c ^ n)).baseChange B * β ^ n := by
    induction n with
    | zero => simp [LinearMap.baseChange_one]
    | succ n ih =>
      have hstep := mul_lsmul_baseChange_eq_of_smul_twist_filter B E l hμ hρR hρ' hsurj_μ hsurj
        φ f_μ f f' hf hβ_μ hβ hβ' (a := c ^ n) (b := c * c ^ n) (by simp [hβ_μ_eq])
      rw [pow_succ', ih, ← mul_assoc, hstep, mul_assoc, ← pow_succ', ← pow_succ']
  rw [← eval₂_comp_C_mul_X_of_pow_eq (c := c) (fun n ↦
    (hpow n).trans (congrArg (· * _) (LinearMap.baseChangeHom_apply F B V V _).symm)) Q, hkill]

end FilterCharacterTwist

end Representation
