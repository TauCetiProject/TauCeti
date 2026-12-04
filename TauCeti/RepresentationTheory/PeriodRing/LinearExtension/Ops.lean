/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Bilinear
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Twist
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Compatibility of linear extensions on Fontaine's period invariants

Building on `TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic`, we prove compatibility
properties of `ρ.periodLinearExt B E hbij` applied to `ρ.periodInvariantsEnd B E φ f`:

* `Representation.periodInvariantsEnd_comp` and
  `Representation.periodLinearExt_periodInvariantsEnd_comp`: composition of invariant-preserving
  operators `φ ⊗ f` corresponds to multiplication of their `B`-linear extensions.
* `Representation.periodLinearExt_twist`: under a character twist witnessed by a period unit
  `u : Bˣ` with `φ (u⁻¹ : Bˣ) = c * (u⁻¹ : Bˣ)`, the `B`-linear extension scales by `c`.
* `Representation.commute_baseChange_periodLinearExt` and
  `Representation.commute_baseChange_lsmul_periodLinearExt`: the base change of a `G`-equivariant
  endomorphism (in particular, left scalar multiplication `Algebra.lsmul F F V a`) commuting with
  `f` commutes with the `B`-linear extension of `φ ⊗ f`.
* `LinearMap.liftBaseChange_comp_periodLinearExt`: the `B`-bilinear scalar extension of a
  `G`-equivariant bilinear map intertwining `f₁, f₂, f₃` intertwines their `B`-linear extensions.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.linearFrob_mul`,
  `New.Period.commute_coeffEnd_linearFrob`, `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.linearFrob_baseChangePairing`).
-/

public section

open Module TensorProduct
open scoped TensorProduct

variable {F G B E V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

namespace Representation

/-- Composing two semilinear operators `φ₁ ⊗ f₁` and `φ₂ ⊗ f₂` that preserve `D_B(V)` gives the
composition of their restrictions `periodInvariantsEnd`. -/
theorem periodInvariantsEnd_comp (ρ : Representation F G V) (φ₁ φ₂ : B →ₐ[F] B)
    (f₁ f₂ : Module.End F V)
    (hφ₁E : ∀ e : E, φ₁ (algebraMap E B e) = algebraMap E B e)
    (hφ₂E : ∀ e : E, φ₂ (algebraMap E B e) = algebraMap E B e)
    (hmem₁ : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ₁.toLinearMap f₁ x ∈ ρ.periodInvariants B E)
    (hmem₂ : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ₂.toLinearMap f₂ x ∈ ρ.periodInvariants B E) :
    ρ.periodInvariantsEnd B E (φ₁.comp φ₂) (f₁ ∘ₗ f₂)
        (fun e ↦ by rw [AlgHom.comp_apply, hφ₂E, hφ₁E])
        (fun x hx ↦ by
          rw [AlgHom.comp_toLinearMap, TensorProduct.map_comp, LinearMap.comp_apply]
          exact hmem₁ _ (hmem₂ x hx)) =
      (ρ.periodInvariantsEnd B E φ₁ f₁ hφ₁E hmem₁).comp
        (ρ.periodInvariantsEnd B E φ₂ f₂ hφ₂E hmem₂) := by
  ext x
  simp only [LinearMap.comp_apply, periodInvariantsEnd_apply_coe, AlgHom.comp_toLinearMap,
    TensorProduct.map_comp]

/-- The `B`-linear extension of a composite operator `(φ₁ ∘ φ₂) ⊗ (f₁ ∘ f₂)` is the product of
the `B`-linear extensions of `φ₁ ⊗ f₁` and `φ₂ ⊗ f₂`. -/
theorem periodLinearExt_periodInvariantsEnd_comp (ρ : Representation F G V)
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (φ₁ φ₂ : B →ₐ[F] B) (f₁ f₂ : Module.End F V)
    (hφ₁E : ∀ e : E, φ₁ (algebraMap E B e) = algebraMap E B e)
    (hφ₂E : ∀ e : E, φ₂ (algebraMap E B e) = algebraMap E B e)
    (hmem₁ : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ₁.toLinearMap f₁ x ∈ ρ.periodInvariants B E)
    (hmem₂ : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ₂.toLinearMap f₂ x ∈ ρ.periodInvariants B E) :
    ρ.periodLinearExt B E hbij
        (ρ.periodInvariantsEnd B E (φ₁.comp φ₂) (f₁ ∘ₗ f₂)
          (fun e ↦ by rw [AlgHom.comp_apply, hφ₂E, hφ₁E])
          (fun x hx ↦ by
            rw [AlgHom.comp_toLinearMap, TensorProduct.map_comp, LinearMap.comp_apply]
            exact hmem₁ _ (hmem₂ x hx))) =
      ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ₁ f₁ hφ₁E hmem₁) *
        ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ₂ f₂ hφ₂E hmem₂) := by
  rw [periodInvariantsEnd_comp, ← Module.End.mul_eq_comp, map_mul]

/-- Under a character twist `σ g v = χ g • ρ g v` witnessed by a unit `u : Bˣ` with
`g • u = χ g * u`, if `φ : B →ₐ[F] B` scales `u⁻¹` by `c : B`, then the `B`-linear extension
of `φ ⊗ f` on `σ` equals `c` times its `B`-linear extension on `ρ`. -/
theorem periodLinearExt_twist (ρ σ : Representation F G V) {χ : G → F} {u : Bˣ}
    (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
    (hσ : ∀ (g : G) (v : V), σ g v = χ g • ρ g v)
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij_σ : Function.Bijective (σ.periodComparison B E))
    (φ : B →ₐ[F] B) (f : Module.End F V) {c : B}
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hφu : φ (u⁻¹ : Bˣ) = c * (u⁻¹ : Bˣ))
    (hmem_ρ : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hmem_σ : ∀ x ∈ σ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ σ.periodInvariants B E) :
    σ.periodLinearExt B E hbij_σ (σ.periodInvariantsEnd B E φ f hφE hmem_σ) =
      c • ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem_ρ) := by
  refine ρ.ext_of_periodComparison_surjective hbij.surjective fun x ↦ ?_
  let y : σ.periodInvariants B E := periodInvariantsTwist B E ρ σ hu hσ x
  have hβ := σ.periodLinearExt_apply_coe hbij_σ (σ.periodInvariantsEnd B E φ f hφE hmem_σ) y
  simp only [y, coe_periodInvariantsTwist, periodInvariantsEnd_apply_coe, Units.smul_def,
    map_smul, φ.tensorProduct_map_smul, hφu] at hβ
  have hmul := congrArg ((u : B) • ·) hβ
  simp only [smul_smul, Units.mul_inv, one_smul, mul_left_comm (u : B) c, mul_one] at hmul
  rw [hmul, LinearMap.smul_apply, ρ.periodLinearExt_apply_coe, periodInvariantsEnd_apply_coe]

/-- The base change of a `G`-equivariant endomorphism `g : ρ.IntertwiningMap ρ` that commutes with
`f` commutes with the `B`-linear extension of `φ ⊗ f`. -/
theorem commute_baseChange_periodLinearExt (ρ : Representation F G V)
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (φ : B →ₐ[F] B) (f : Module.End F V) (g : ρ.IntertwiningMap ρ)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (hcomm : Commute g.toLinearMap f) :
    Commute (g.toLinearMap.baseChange B)
      (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  refine ρ.comp_periodLinearExt_eq hbij hbij
    (fun x ↦ periodInvariants.coe_map g x ▸ (periodInvariants.map B E g x).property) fun x ↦ ?_
  simp only [periodInvariantsEnd_apply_coe]
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_map, LinearMap.map_lTensor,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hcomm.eq]

/-- If `ρ` and `f` commute with left multiplication by `a : R`, then
`(Algebra.lsmul F F V a).baseChange B` commutes with the `B`-linear extension of `φ ⊗ f`. -/
theorem commute_baseChange_lsmul_periodLinearExt {R : Type*} [CommSemiring R] [Algebra F R]
    [Module R V] [IsScalarTower F R V] (ρ : Representation F G V)
    (hbij : Function.Bijective (ρ.periodComparison B E)) (φ : B →ₐ[F] B) (f : Module.End F V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f x ∈ ρ.periodInvariants B E)
    (a : R) (hρa : ∀ g (v : V), ρ g (a • v) = a • ρ g v) (hfa : ∀ (v : V), f (a • v) = a • f v) :
    Commute ((Algebra.lsmul F F V a).baseChange B)
      (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) := by
  let g : ρ.IntertwiningMap ρ :=
    { toLinearMap := Algebra.lsmul F F V a
      isIntertwining' := fun x ↦ LinearMap.ext fun v ↦ (hρa x v).symm }
  exact commute_baseChange_periodLinearExt (B := B) (E := E) ρ hbij φ f g hφE hmem
    (LinearMap.ext fun v ↦ (hfa v).symm)

end Representation

namespace LinearMap

open Representation

/-- The `B`-bilinear scalar extension of a `G`-equivariant `F`-bilinear map `Φ` intertwining
`f₁, f₂, f₃` intertwines the `B`-linear extensions of `φ ⊗ f₁`, `φ ⊗ f₂`, and `φ ⊗ f₃`. -/
theorem liftBaseChange_comp_periodLinearExt {V₁ V₂ V₃ : Type*}
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    [AddCommGroup V₃] [Module F V₃]
    {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (hbij₁ : Function.Bijective (ρ₁.periodComparison B E))
    (hbij₂ : Function.Bijective (ρ₂.periodComparison B E))
    (hbij₃ : Function.Bijective (ρ₃.periodComparison B E))
    (φ : B →ₐ[F] B) (f₁ : Module.End F V₁) (f₂ : Module.End F V₂) (f₃ : Module.End F V₃)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hf : ∀ v₁ v₂, Φ (f₁ v₁) (f₂ v₂) = f₃ (Φ v₁ v₂))
    (hmem₁ : ∀ x ∈ ρ₁.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f₁ x ∈ ρ₁.periodInvariants B E)
    (hmem₂ : ∀ x ∈ ρ₂.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f₂ x ∈ ρ₂.periodInvariants B E)
    (hmem₃ : ∀ x ∈ ρ₃.periodInvariants B E,
      TensorProduct.map φ.toLinearMap f₃ x ∈ ρ₃.periodInvariants B E) :
    ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B).compl₁₂
        (ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ f₁ hφE hmem₁))
        (ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E φ f₂ hφE hmem₂)) =
      ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B).compr₂
        (ρ₃.periodLinearExt B E hbij₃ (ρ₃.periodInvariantsEnd B E φ f₃ hφE hmem₃)) := by
  refine ρ₁.ext_of_periodComparison_surjective hbij₁.surjective fun x₁ ↦ ?_
  refine ρ₂.ext_of_periodComparison_surjective hbij₂.surjective fun x₂ ↦ ?_
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    periodLinearExt_apply_coe, periodInvariantsEnd_apply_coe]
  rw [← periodInvariants.coe_bilinearMap Φ hΦ x₁ x₂, periodLinearExt_apply_coe,
    periodInvariantsEnd_apply_coe, periodInvariants.coe_bilinearMap]
  induction (x₁ : B ⊗[F] V₁) using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul b₁ v₁ =>
    induction (x₂ : B ⊗[F] V₂) using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b₂ v₂ =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.liftBaseChange_tmul,
        LinearMap.comp_apply, LinearMap.baseChangeHom_apply, LinearMap.smul_apply,
        LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul, map_mul, hf]

end LinearMap
