/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Ops
import TauCeti.LinearAlgebra.BilinearMap.Adjoint
import TauCeti.LinearAlgebra.BilinearMap.BaseChange

/-!
# Adjointness and annihilating polynomials of linear extensions under pairings

Building on `TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Ops`, we prove adjointness of
`B`-linear extensions `Representation.periodLinearExt` across equivariant pairings when the target
operator is trivial, and transfer of annihilating polynomials (`Polynomial.eval₂`) across such
pairings — including the normal-subgroup specialization `s ↦ s⁻¹` for Weil–Deligne inertia
operators on twisted duals.

## Main results

* `LinearMap.liftBaseChange_periodLinearExt_adjoint`: adjointness of `B`-linear extensions of
  `(φ', f₁')` and `(φ, f₂)` under a `G`-equivariant pairing intertwining `(f₁, f₂, f₃)` when
  `(φ', f₁')` is a right inverse to `(φ, f₁)` and the target extension on `B ⊗[F] V₃` is `1`.
* `LinearMap.eval₂_periodLinearExt_eq_zero_of_pairing`: annihilating-polynomial transfer across a
  left-nondegenerate `G`-equivariant pairing intertwining `(f₁, f₂, f₃)` when `(φ', f₁')` is a
  right inverse to `(φ, f₁)`, the target extension on `B ⊗[F] V₃` is `1`, and `Q` acts through
  adjoint coefficient maps `c₁`/`c₂`.
* `LinearMap.eval₂_periodLinearExt_inv_eq_zero_of_pairing`: normal-subgroup specialization for
  `H ⊴ Γ` and `s : Γ`, transferring an annihilating polynomial from `s` on `ρ₂|_H` to `s⁻¹` on
  `ρ₁|_H` when the target extension of `s` on `ρ₃|_H` is `1`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.IsAdmissible.of_pairing`,
  `New.Period.isKilledBy_inv_of_pairing`).
-/

public section

open Module TensorProduct Representation
open scoped TensorProduct

namespace LinearMap

variable {F B V₁ V₂ V₃ : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [AddCommGroup V₃] [Module F V₃]
  {E : Type*} [CommSemiring E] [Algebra E B] [SMulCommClass F E B]

section Monoid

variable {G : Type*} [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]
  {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
  (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
  (hbij₁ : Function.Bijective (ρ₁.periodComparison B E))
  (hbij₂ : Function.Bijective (ρ₂.periodComparison B E))
  (hbij₃ : Function.Bijective (ρ₃.periodComparison B E))
  (φ φ' : B →ₐ[F] B) (f₁ f₁' : Module.End F V₁) (f₂ : Module.End F V₂) (f₃ : Module.End F V₃)
  (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
  (hφ'E : ∀ e : E, φ' (algebraMap E B e) = algebraMap E B e)
  (hf : ∀ v₁ v₂, Φ (f₁ v₁) (f₂ v₂) = f₃ (Φ v₁ v₂))
  (hφ_comp : φ.comp φ' = AlgHom.id F B) (hf₁_comp : f₁ ∘ₗ f₁' = LinearMap.id)
  (hmem₁' : ∀ x ∈ ρ₁.periodInvariants B E,
    TensorProduct.map φ'.toLinearMap f₁' x ∈ ρ₁.periodInvariants B E)
  (hmem₂ : ∀ x ∈ ρ₂.periodInvariants B E,
    TensorProduct.map φ.toLinearMap f₂ x ∈ ρ₂.periodInvariants B E)
  (hmem₃ : ∀ x ∈ ρ₃.periodInvariants B E,
    TensorProduct.map φ.toLinearMap f₃ x ∈ ρ₃.periodInvariants B E)
  (hβ₃ : ρ₃.periodLinearExt B E hbij₃ (ρ₃.periodInvariantsEnd B E φ f₃ hφE hmem₃) = 1)

include hΦ hf hφ_comp hf₁_comp hβ₃ in
/-- If a `G`-equivariant pairing `Φ` intertwines `(f₁, f₂, f₃)`, `(φ', f₁')` is a right inverse to
`(φ, f₁)`, and the `B`-linear extension of `(φ, f₃)` on `B ⊗[F] V₃` is `1`, then the `B`-linear
extensions of `(φ', f₁')` and `(φ, f₂)` are adjoint under the scalar extension of `Φ`. -/
theorem liftBaseChange_periodLinearExt_adjoint (x : B ⊗[F] V₁) (y : B ⊗[F] V₂) :
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
        (ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ' f₁' hφ'E hmem₁') x) y =
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x
        (ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E φ f₂ hφE hmem₂) y) := by
  suffices h :
      ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B).compl₁₂
          (ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ' f₁' hφ'E hmem₁'))
          LinearMap.id =
        ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B).compl₁₂ LinearMap.id
          (ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E φ f₂ hφE hmem₂)) from
    congrArg (fun M ↦ M x y) h
  -- We cannot apply `liftBaseChange_comp_periodLinearExt` directly because `(φ, f₁)` is not
  -- assumed to preserve `ρ₁.periodInvariants B E`; instead we reduce on period invariants using
  -- `hβ₃` and the shared `liftBaseChange_tensorMap` identity.
  refine ρ₁.ext_of_periodComparison_surjective hbij₁.surjective fun x₁ ↦ ?_
  refine ρ₂.ext_of_periodComparison_surjective hbij₂.surjective fun x₂ ↦ ?_
  simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, periodLinearExt_apply_coe]
  let u : ρ₁.periodInvariants B E := ρ₁.periodInvariantsEnd B E φ' f₁' hφ'E hmem₁' x₁
  -- Since `Ψ(u, x₂)` lies in `ρ₃.periodInvariants B E`, `hβ₃` says `φ ⊗ f₃` fixes `Ψ(u, x₂)`.
  have hfix : (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B (u : B ⊗[F] V₁) x₂ =
      TensorProduct.map φ.toLinearMap f₃
        ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B (u : B ⊗[F] V₁) x₂) := by
    have hmem : (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B (u : B ⊗[F] V₁) x₂ ∈
        ρ₃.periodInvariantsFilter B E ⊤ :=
      liftBaseChange_mem_periodInvariantsFilter B E ⊤ Φ hΦ
        (by rw [periodInvariantsFilter_top]; exact u.property)
        (by rw [periodInvariantsFilter_top]; exact x₂.property)
    have h3 := congrArg (fun M ↦ M ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
      (u : B ⊗[F] V₁) x₂)) hβ₃
    rw [ρ₃.periodLinearExt_periodInvariantsEnd_apply_of_mem_top hbij₃ φ f₃ hφE hmem₃ hmem,
      one_apply_eq_self] at h3
    exact h3.symm
  have hinv : TensorProduct.map φ.toLinearMap f₁ (u : B ⊗[F] V₁) = x₁ := by
    dsimp only [u]
    rw [periodInvariantsEnd_apply_coe, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← AlgHom.comp_toLinearMap, hφ_comp, hf₁_comp, AlgHom.toLinearMap_id,
      TensorProduct.map_id, LinearMap.id_apply]
  calc
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B (u : B ⊗[F] V₁) x₂
      = TensorProduct.map φ.toLinearMap f₃
          ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B (u : B ⊗[F] V₁) x₂) := hfix
    _ = (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
          (TensorProduct.map φ.toLinearMap f₁ (u : B ⊗[F] V₁))
          (TensorProduct.map φ.toLinearMap f₂ x₂) :=
      (Φ.liftBaseChange_tensorMap φ f₁ f₂ f₃ hf u x₂).symm
    _ = (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x₁
          (ρ₂.periodInvariantsEnd B E φ f₂ hφE hmem₂ x₂) := by
      rw [hinv, periodInvariantsEnd_apply_coe]

include hΦ hf hφ_comp hf₁_comp hβ₃ in
/-- Annihilating-polynomial transfer across a left-nondegenerate `G`-equivariant pairing `Φ` that
intertwines `(f₁, f₂, f₃)`: when `(φ', f₁')` is a right inverse to `(φ, f₁)` and the `B`-linear
extension of `(φ, f₃)` on `B ⊗[F] V₃` is `1`, any polynomial `Q : Polynomial R` (acting via adjoint
coefficient maps `c₁`/`c₂`) that annihilates the `B`-linear extension of `(φ, f₂)` on `B ⊗[F] V₂`
also annihilates that of `(φ', f₁')` on `B ⊗[F] V₁`. -/
theorem eval₂_periodLinearExt_eq_zero_of_pairing {R : Type*} [Semiring R]
    (hnd : ∀ v₁, (∀ v₂, Φ v₁ v₂ = 0) → v₁ = 0)
    (c₁ : R →+* Module.End F V₁) (c₂ : R →+* Module.End F V₂)
    (hcΦ : ∀ r v₁ v₂, Φ (c₁ r v₁) v₂ = Φ v₁ (c₂ r v₂))
    (hc₂G : ∀ r g v₂, c₂ r (ρ₂ g v₂) = ρ₂ g (c₂ r v₂)) (hc₂f₂ : ∀ r, Commute (c₂ r) f₂)
    {Q : Polynomial R}
    (hQ : Polynomial.eval₂ ((Module.End.baseChangeHom F B V₂).toRingHom.comp c₂)
      (ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E φ f₂ hφE hmem₂)) Q = 0) :
    Polynomial.eval₂ ((Module.End.baseChangeHom F B V₁).toRingHom.comp c₁)
      (ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ' f₁' hφ'E hmem₁')) Q = 0 := by
  refine LinearMap.ext fun x ↦ Φ.eq_zero_of_forall_liftBaseChange_one_tmul_eq_zero hnd fun v₂ ↦ ?_
  have hc_adj : ∀ (r : R) (u : B ⊗[F] V₁) (v : B ⊗[F] V₂),
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
        (((Module.End.baseChangeHom F B V₁).toRingHom.comp c₁) r u) v =
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B u
        (((Module.End.baseChangeHom F B V₂).toRingHom.comp c₂) r v) := fun r u v ↦ by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Module.End.baseChangeHom_apply_apply]
    exact Φ.liftBaseChange_baseChange_adjoint (c₁ r) (c₂ r) (hcΦ r) u v
  have hcomm : ∀ r : R, Commute (((Module.End.baseChangeHom F B V₂).toRingHom.comp c₂) r)
      (ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E φ f₂ hφE hmem₂)) := fun r ↦
    ρ₂.commute_baseChange_periodLinearExt hbij₂ φ f₂
      ⟨c₂ r, fun g ↦ LinearMap.ext (hc₂G r g)⟩ hφE hmem₂ (hc₂f₂ r)
  rw [eval₂_adjoint_of_pairing _ _ _ _ _ hc_adj
    (Φ.liftBaseChange_periodLinearExt_adjoint hΦ hbij₁ hbij₂ hbij₃
      φ φ' f₁ f₁' f₂ f₃ hφE hφ'E hf hφ_comp hf₁_comp hmem₁' hmem₂ hmem₃ hβ₃)
    hcomm Q x (1 ⊗ₜ[F] v₂), hQ, LinearMap.zero_apply, map_zero]

end Monoid

/-- Normal-subgroup specialization of `eval₂_periodLinearExt_eq_zero_of_pairing`: for `H ⊴ Γ`, a
left-nondegenerate `Γ`-equivariant pairing `Φ`, and `s : Γ` whose `B`-linear extension on
`ρ₃.comp H.subtype` is `1`, any polynomial `Q : Polynomial R` (acting via adjoint coefficient maps
`c₁`/`c₂`) that annihilates the `B`-linear extension of `s` on `ρ₂.comp H.subtype` also annihilates
that of `s⁻¹` on `ρ₁.comp H.subtype`. -/
theorem eval₂_periodLinearExt_inv_eq_zero_of_pairing {Γ R : Type*} [Group Γ] [MulSemiringAction Γ B]
    [SMulCommClass Γ F B] [SMulCommClass Γ E B] [Semiring R]
    {ρ₁ : Representation F Γ V₁} {ρ₂ : Representation F Γ V₂} {ρ₃ : Representation F Γ V₃}
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (H : Subgroup Γ) [H.Normal]
    (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (hnd : ∀ v₁, (∀ v₂, Φ v₁ v₂ = 0) → v₁ = 0)
    (hbij₁ : Function.Bijective (Representation.periodComparison B (ρ₁.comp H.subtype) E))
    (hbij₂ : Function.Bijective (Representation.periodComparison B (ρ₂.comp H.subtype) E))
    (hbij₃ : Function.Bijective (Representation.periodComparison B (ρ₃.comp H.subtype) E))
    (c₁ : R →+* Module.End F V₁) (c₂ : R →+* Module.End F V₂)
    (hcΦ : ∀ r v₁ v₂, Φ (c₁ r v₁) v₂ = Φ v₁ (c₂ r v₂))
    (hc₂Γ : ∀ r g v₂, c₂ r (ρ₂ g v₂) = ρ₂ g (c₂ r v₂)) (s : Γ)
    (hsE : ∀ e : E, MulSemiringAction.toAlgHom F B s (algebraMap E B e) = algebraMap E B e)
    (hβ₃ : Representation.periodLinearExt B E (ρ₃.comp H.subtype) hbij₃
      (Representation.periodInvariantsEnd B E (ρ₃.comp H.subtype)
        (MulSemiringAction.toAlgHom F B s) (ρ₃ s) hsE
        fun _ hx ↦ ρ₃.tensorMap_mem_periodInvariants_of_normal H s hx) = 1)
    {Q : Polynomial R}
    (hQ : Polynomial.eval₂ ((Module.End.baseChangeHom F B V₂).toRingHom.comp c₂)
      (Representation.periodLinearExt B E (ρ₂.comp H.subtype) hbij₂
        (Representation.periodInvariantsEnd B E (ρ₂.comp H.subtype)
          (MulSemiringAction.toAlgHom F B s) (ρ₂ s) hsE
          fun _ hx ↦ ρ₂.tensorMap_mem_periodInvariants_of_normal H s hx)) Q = 0) :
    Polynomial.eval₂ ((Module.End.baseChangeHom F B V₁).toRingHom.comp c₁)
      (Representation.periodLinearExt B E (ρ₁.comp H.subtype) hbij₁
        (Representation.periodInvariantsEnd B E (ρ₁.comp H.subtype)
          (MulSemiringAction.toAlgHom F B s⁻¹) (ρ₁ s⁻¹)
          (fun e ↦ inv_smul_eq_iff.mpr (hsE e).symm)
          fun _ hx ↦ ρ₁.tensorMap_mem_periodInvariants_of_normal H s⁻¹ hx)) Q = 0 :=
  Φ.eval₂_periodLinearExt_eq_zero_of_pairing
    (ρ₁ := ρ₁.comp H.subtype) (ρ₂ := ρ₂.comp H.subtype) (ρ₃ := ρ₃.comp H.subtype)
    (fun h ↦ hΦ h.val) hbij₁ hbij₂ hbij₃
    (MulSemiringAction.toAlgHom F B s) (MulSemiringAction.toAlgHom F B s⁻¹)
    (ρ₁ s) (ρ₁ s⁻¹) (ρ₂ s) (ρ₃ s) hsE
    _
    (hΦ s) (by ext b; simp)
    (by ext v; simp [← mul_apply_eq_comp, ← map_mul])
    (fun _ hx ↦ ρ₁.tensorMap_mem_periodInvariants_of_normal H s⁻¹ hx)
    (fun _ hx ↦ ρ₂.tensorMap_mem_periodInvariants_of_normal H s hx)
    (fun _ hx ↦ ρ₃.tensorMap_mem_periodInvariants_of_normal H s hx) hβ₃
    hnd c₁ c₂ hcΦ (fun r h ↦ hc₂Γ r h.val) (fun r ↦ LinearMap.ext (hc₂Γ r s)) hQ

end LinearMap
