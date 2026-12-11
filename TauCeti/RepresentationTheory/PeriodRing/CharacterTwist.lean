/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Ops
import TauCeti.RepresentationTheory.PeriodRing.Filter.CharacterTwist

/-!
# Character twists of period-admissible representations and linear extensions

Twisting an `R`-linear representation `ρ : Representation F G V` by a scalar character `μ : G → R`
(`ρ' g v = μ g • ρ g v`) via the surjective `G`-equivariant pairing `(a, v) ↦ a • v` gives:

* `Representation.periodComparison_surjective_of_smul_twist`: admissibility passes from `ρ` and
  `ρ_μ` to `ρ'`.
* `Representation.periodLinearExt_mul_lsmul_baseChange_of_smul_twist`: intertwining of
  `periodLinearExt ρ'` and `periodLinearExt ρ` with `(Algebra.lsmul F F V _).baseChange B` when
  `periodLinearExt ρ_μ (1 ⊗ a) = 1 ⊗ b`.
* `Representation.periodLinearExt_of_smul_twist`: `periodLinearExt ρ' =
  (Algebra.lsmul F F V c).baseChange B * periodLinearExt ρ` when
  `periodLinearExt ρ_μ (1 ⊗ 1) = 1 ⊗ c`.
* `Representation.eval₂_periodLinearExt_eq_zero_of_smul_twist`: if `X - C c` kills
  `periodLinearExt ρ_μ` and `Q (c X)` kills `periodLinearExt ρ`, then `Q` kills
  `periodLinearExt ρ'`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Ch. 5.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Characters.lean` (`New.GaloisRep.isAdmissible_twist`,
`New.GaloisRep.PolyKillsAt.twist`).
-/

public section

open Module TensorProduct Polynomial
open scoped TensorProduct Polynomial

namespace Representation

section CharacterTwist

variable {F G : Type*} (B E : Type*) {R V : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [AddCommGroup V] [Module F V] [CommRing R] [Algebra F R] [Module R V] [IsScalarTower F R V]
  {ρ_μ : Representation F G R} {ρ ρ' : Representation F G V} {μ : G → R}

/-- Admissibility (`Function.Surjective (periodComparison B E)`) passes from `ρ` and the scalar
character `ρ_μ` (`ρ_μ g a = μ g * a`) to the twist `ρ'` (`ρ' g v = μ g • ρ g v`). -/
theorem periodComparison_surjective_of_smul_twist (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hsurj_μ : Function.Surjective (ρ_μ.periodComparison B E))
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (ρ'.periodComparison B E) :=
  ρ'.periodComparisonFilter_surjective_top_iff.mp <|
    periodComparisonFilter_surjective_of_smul_twist B E ⊤ hμ hρR hρ'
      (ρ_μ.periodComparisonFilter_surjective_top_iff.mpr hsurj_μ)
      (ρ.periodComparisonFilter_surjective_top_iff.mpr hsurj)

/-- On `ρ' = μ • ρ`, if `periodLinearExt` on `ρ_μ` sends `1 ⊗ a` to `1 ⊗ b`, then
`periodLinearExt ρ' * (Algebra.lsmul F F V a).baseChange B =
  (Algebra.lsmul F F V b).baseChange B * periodLinearExt ρ`. -/
theorem periodLinearExt_mul_lsmul_baseChange_of_smul_twist (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hbij_μ : Function.Bijective (ρ_μ.periodComparison B E))
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (ρ'.periodComparison B E))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    (hmem_μ : ∀ x ∈ ρ_μ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f_μ x ∈ ρ_μ.periodInvariants B E)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hmem' : ∀ x ∈ ρ'.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f' x ∈ ρ'.periodInvariants B E) {a b : R}
    (hab : ρ_μ.periodLinearExt B E hbij_μ (ρ_μ.periodInvariantsEnd B E φ f_μ hφE hmem_μ)
      ((1 : B) ⊗ₜ[F] a) = (1 : B) ⊗ₜ[F] b) :
    ρ'.periodLinearExt B E hbij' (ρ'.periodInvariantsEnd B E φ f' hφE hmem') *
        (Algebra.lsmul F F V a).baseChange B =
      (Algebra.lsmul F F V b).baseChange B *
        ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) :=
  mul_lsmul_baseChange_eq_of_smul_twist_of_periodComparisonFilter_surjective B E ⊤ hμ hρR hρ'
    (ρ_μ.periodComparisonFilter_surjective_top_iff.mpr hbij_μ.surjective)
    (ρ.periodComparisonFilter_surjective_top_iff.mpr hbij.surjective) φ f_μ f f' hf
    (fun x hx ↦ by
      rw [periodInvariantsFilter_top] at hx
      rw [ρ_μ.periodLinearExt_apply_coe hbij_μ _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe])
    (fun x hx ↦ by
      rw [periodInvariantsFilter_top] at hx
      rw [ρ.periodLinearExt_apply_coe hbij _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe])
    (fun x hx ↦ by
      rw [periodInvariantsFilter_top] at hx
      rw [ρ'.periodLinearExt_apply_coe hbij' _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe])
    hab

/-- On `ρ' = μ • ρ`, if `periodLinearExt` on `ρ_μ` sends `1 ⊗ 1` to `1 ⊗ c`, then
`periodLinearExt` on `ρ'` equals `(Algebra.lsmul F F V c).baseChange B * periodLinearExt ρ`. -/
theorem periodLinearExt_of_smul_twist (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hbij_μ : Function.Bijective (ρ_μ.periodComparison B E))
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (ρ'.periodComparison B E))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    (hmem_μ : ∀ x ∈ ρ_μ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f_μ x ∈ ρ_μ.periodInvariants B E)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hmem' : ∀ x ∈ ρ'.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f' x ∈ ρ'.periodInvariants B E) {c : R}
    (hc : ρ_μ.periodLinearExt B E hbij_μ (ρ_μ.periodInvariantsEnd B E φ f_μ hφE hmem_μ)
      ((1 : B) ⊗ₜ[F] (1 : R)) = (1 : B) ⊗ₜ[F] c) :
    ρ'.periodLinearExt B E hbij' (ρ'.periodInvariantsEnd B E φ f' hφE hmem') =
      (Algebra.lsmul F F V c).baseChange B *
        ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) :=
  eq_lsmul_baseChange_mul_of_smul_twist_of_periodComparisonFilter_surjective B E ⊤ hμ hρR hρ'
    (ρ_μ.periodComparisonFilter_surjective_top_iff.mpr hbij_μ.surjective)
    (ρ.periodComparisonFilter_surjective_top_iff.mpr hbij.surjective) φ f_μ f f' hf
    (fun x hx ↦ by
      rw [periodInvariantsFilter_top] at hx
      rw [ρ_μ.periodLinearExt_apply_coe hbij_μ _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe])
    (fun x hx ↦ by
      rw [periodInvariantsFilter_top] at hx
      rw [ρ.periodLinearExt_apply_coe hbij _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe])
    (fun x hx ↦ by
      rw [periodInvariantsFilter_top] at hx
      rw [ρ'.periodLinearExt_apply_coe hbij' _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe])
    hc

/-- If `X - C c` annihilates `periodLinearExt` on the character `ρ_μ` and `Q.comp (C c * X)`
annihilates `periodLinearExt` on `ρ`, then `Q` annihilates `periodLinearExt` on `ρ' = μ • ρ`. -/
theorem eval₂_periodLinearExt_eq_zero_of_smul_twist (hμ : ∀ g a, ρ_μ g a = μ g * a)
    (hρR : ∀ g (a : R) (v : V), ρ g (a • v) = a • ρ g v) (hρ' : ∀ g v, ρ' g v = μ g • ρ g v)
    (hbij_μ : Function.Bijective (ρ_μ.periodComparison B E))
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij' : Function.Bijective (ρ'.periodComparison B E))
    (φ : B →ₐ[F] B) (f_μ : Module.End F R) (f f' : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hf : ∀ (a : R) (v : V), f_μ a • f v = f' (a • v))
    (hmem_μ : ∀ x ∈ ρ_μ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f_μ x ∈ ρ_μ.periodInvariants B E)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hmem' : ∀ x ∈ ρ'.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f' x ∈ ρ'.periodInvariants B E) {c : R} {Q : R[X]}
    (hkill_μ : (X - C c).eval₂
      ((Module.End.baseChangeHom F B R).comp (Algebra.lsmul F F R)).toRingHom
      (ρ_μ.periodLinearExt B E hbij_μ (ρ_μ.periodInvariantsEnd B E φ f_μ hφE hmem_μ)) = 0)
    (hkill : (Q.comp (C c * X)).eval₂
      ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
      (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) = 0) :
    Q.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
      (ρ'.periodLinearExt B E hbij' (ρ'.periodInvariantsEnd B E φ f' hφE hmem')) = 0 :=
  eval₂_eq_zero_of_smul_twist_of_periodComparisonFilter_surjective B E ⊤ hμ hρR hρ'
    (ρ_μ.periodComparisonFilter_surjective_top_iff.mpr hbij_μ.surjective)
    (ρ.periodComparisonFilter_surjective_top_iff.mpr hbij.surjective) φ f_μ f f' hf
    (fun x hx ↦ by
      rw [periodInvariantsFilter_top] at hx
      rw [ρ_μ.periodLinearExt_apply_coe hbij_μ _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe])
    (fun x hx ↦ by
      rw [periodInvariantsFilter_top] at hx
      rw [ρ.periodLinearExt_apply_coe hbij _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe])
    (fun x hx ↦ by
      rw [periodInvariantsFilter_top] at hx
      rw [ρ'.periodLinearExt_apply_coe hbij' _ ⟨x, hx⟩, periodInvariantsEnd_apply_coe])
    hkill_μ hkill

end CharacterTwist

end Representation
