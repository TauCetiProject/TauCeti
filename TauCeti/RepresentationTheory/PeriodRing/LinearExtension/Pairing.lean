/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Ops
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Adjointness and annihilating polynomials of linear extensions under pairings

Building on `TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Ops`, we prove
left-nondegeneracy of scalar-extended pairings over a field, adjointness of `B`-linear extensions
`Representation.periodLinearExt` across equivariant pairings when the target operator is trivial,
and transfer of annihilating polynomials (`Polynomial.eval₂`) across such pairings — including the
normal-subgroup specialization `s ↦ s⁻¹` for Weil–Deligne inertia operators on twisted duals.

## Main results

* `TauCeti.PeriodRing.eval₂_adjoint_of_pairing`: adjointness of `Polynomial.eval₂` across a
  `B`-bilinear pairing intertwining coefficient actions and endomorphisms.
* `TauCeti.PeriodRing.liftBaseChange_eq_zero_of_forall_one_tmul`: over a field `F`, the
  `B`-bilinear scalar extension of a left-nondegenerate `F`-bilinear pairing is
  left-nondegenerate on `B ⊗[F] V₁`.
* `TauCeti.PeriodRing.liftBaseChange_periodLinearExt_adjoint`: adjointness of `B`-linear
  extensions of `(φ', f₁')` and `(φ, f₂)` under an equivariant pairing when `(φ', f₁')` is a right
  inverse to `(φ, f₁)` and the target extension on `B ⊗[F] V₃` is `1`.
* `TauCeti.PeriodRing.eval₂_periodLinearExt_eq_zero_of_pairing`: annihilating-polynomial transfer
  across a left-nondegenerate equivariant pairing.
* `TauCeti.PeriodRing.tensorMap_mem_periodInvariants_of_normal` and
  `TauCeti.PeriodRing.eval₂_periodLinearExt_inv_eq_zero_of_pairing`: normal-subgroup specialization
  for `H ⊴ Γ` and `s : Γ`, transferring an annihilating polynomial from `s` on `ρ₂|_H` to `s⁻¹` on
  `ρ₁|_H`.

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

namespace TauCeti.PeriodRing

/-- If a `B`-bilinear pairing `Ψ` satisfies `Ψ (c₁ r x) y = Ψ x (c₂ r y)` and
`Ψ (α₁ x) y = Ψ x (α₂ y)` with `c₂ r` commuting with `α₂`, then `Polynomial.eval₂ c₁ α₁ Q` and
`Polynomial.eval₂ c₂ α₂ Q` are adjoint under `Ψ` for every `Q : Polynomial R`. -/
theorem eval₂_adjoint_of_pairing {B R M₁ M₂ M₃ : Type*} [CommSemiring B] [Semiring R]
    [AddCommMonoid M₁] [Module B M₁] [AddCommMonoid M₂] [Module B M₂]
    [AddCommMonoid M₃] [Module B M₃] (Ψ : M₁ →ₗ[B] M₂ →ₗ[B] M₃)
    (c₁ : R →+* Module.End B M₁) (c₂ : R →+* Module.End B M₂)
    (α₁ : Module.End B M₁) (α₂ : Module.End B M₂)
    (hc : ∀ r x y, Ψ (c₁ r x) y = Ψ x (c₂ r y)) (hα : ∀ x y, Ψ (α₁ x) y = Ψ x (α₂ y))
    (hcomm : ∀ r, Commute (c₂ r) α₂) (Q : Polynomial R) (x : M₁) (y : M₂) :
    Ψ (Polynomial.eval₂ c₁ α₁ Q x) y = Ψ x (Polynomial.eval₂ c₂ α₂ Q y) := by
  have hpow : ∀ (n : ℕ) (u : M₁) (v : M₂), Ψ ((α₁ ^ n) u) v = Ψ u ((α₂ ^ n) v) := fun n ↦ by
    induction n with
    | zero => intro u v; simp
    | succ n ih =>
      intro u v; rw [pow_succ', mul_apply_eq_comp, hα, ih, ← mul_apply_eq_comp, ← pow_succ]
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, LinearMap.sum_apply, map_sum,
    mul_apply_eq_comp]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hc, hpow, ← mul_apply_eq_comp, ((hcomm _).pow_right n).symm.eq, mul_apply_eq_comp]

section BaseChange

variable {F B V₁ V₂ V₃ : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [AddCommGroup V₃] [Module F V₃]

/-- Over a field `F`, the `B`-bilinear scalar extension of a left-nondegenerate `F`-bilinear
pairing `Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` is left-nondegenerate on `B ⊗[F] V₁`, even when tested only
against elements of the form `1 ⊗ₜ[F] v₂`. -/
theorem liftBaseChange_eq_zero_of_forall_one_tmul
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ v₁, (∀ v₂, Φ v₁ v₂ = 0) → v₁ = 0) {x : B ⊗[F] V₁}
    (hx : ∀ v₂ : V₂, (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x (1 ⊗ₜ[F] v₂) = 0) :
    x = 0 := by
  classical
  let b := Module.Free.chooseBasis F B
  let e₁ := (b.repr.rTensor V₁).trans (TensorProduct.finsuppLeft F F F V₁ _)
  let e₃ := (b.repr.rTensor V₃).trans (TensorProduct.finsuppLeft F F F V₃ _)
  have hmap : ∀ (z : B ⊗[F] V₁) (v₂ : V₂) (i : _),
      TensorProduct.lid F V₃
        (e₃ ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B z (1 ⊗ₜ[F] v₂)) i) =
      Φ (TensorProduct.lid F V₁ (e₁ z i)) v₂ := fun z v₂ i ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a v₁ => simp [e₁, e₃, LinearMap.liftBaseChange_tmul, LinearMap.baseChangeHom_apply,
        LinearMap.baseChange_tmul, smul_tmul', map_smul]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  apply e₁.injective; ext i; apply (TensorProduct.lid F V₁).injective
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine hΦ (TensorProduct.lid F V₁ (e₁ x i)) fun v₂ ↦ ?_
  rw [← hmap x v₂ i, hx v₂, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero]

variable {E : Type*} [CommSemiring E] [Algebra E B] [SMulCommClass F E B]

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
  (hmem₁ : ∀ x ∈ ρ₁.periodInvariants B E,
    TensorProduct.map φ.toLinearMap f₁ x ∈ ρ₁.periodInvariants B E)
  (hmem₁' : ∀ x ∈ ρ₁.periodInvariants B E,
    TensorProduct.map φ'.toLinearMap f₁' x ∈ ρ₁.periodInvariants B E)
  (hmem₂ : ∀ x ∈ ρ₂.periodInvariants B E,
    TensorProduct.map φ.toLinearMap f₂ x ∈ ρ₂.periodInvariants B E)
  (hmem₃ : ∀ x ∈ ρ₃.periodInvariants B E,
    TensorProduct.map φ.toLinearMap f₃ x ∈ ρ₃.periodInvariants B E)
  (hβ₃ : ρ₃.periodLinearExt B E hbij₃ (ρ₃.periodInvariantsEnd B E φ f₃ hφE hmem₃) = 1)

include hΦ hf hφ_comp hf₁_comp hmem₁ hβ₃ in
/-- If a `G`-equivariant pairing `Φ` intertwines `(f₁, f₂, f₃)`, `(φ', f₁')` is a right inverse to
`(φ, f₁)`, and the `B`-linear extension of `(φ, f₃)` on `B ⊗[F] V₃` is `1`, then the `B`-linear
extensions of `(φ', f₁')` and `(φ, f₂)` are adjoint under the scalar extension of `Φ`. -/
theorem liftBaseChange_periodLinearExt_adjoint (x : B ⊗[F] V₁) (y : B ⊗[F] V₂) :
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
        (ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ' f₁' hφ'E hmem₁') x) y =
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x
        (ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E φ f₂ hφE hmem₂) y) := by
  have hcomp := LinearMap.liftBaseChange_comp_periodLinearExt Φ hΦ hbij₁ hbij₂ hbij₃
    φ f₁ f₂ f₃ hφE hf hmem₁ hmem₂ hmem₃
  have hinv : ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ f₁ hφE hmem₁) *
      ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ' f₁' hφ'E hmem₁') = 1 := by
    rw [← ρ₁.periodLinearExt_periodInvariantsEnd_comp hbij₁ φ φ' f₁ f₁' hφE hφ'E hmem₁ hmem₁']
    refine ((ρ₁.eq_periodLinearExt_iff hbij₁ _ 1).mpr fun z ↦ ?_).symm
    simp only [periodInvariantsEnd_apply_coe, hφ_comp, hf₁_comp, one_apply_eq_self,
      AlgHom.toLinearMap_id, TensorProduct.map_id, LinearMap.id_apply]
  have happly := congrArg (fun M ↦
    M (ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ' f₁' hφ'E hmem₁') x) y) hcomp
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, hβ₃, one_apply_eq_self] at happly
  have hcancel : ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ f₁ hφE hmem₁)
      (ρ₁.periodLinearExt B E hbij₁ (ρ₁.periodInvariantsEnd B E φ' f₁' hφ'E hmem₁') x) = x := by
    rw [← mul_apply_eq_comp, hinv, one_apply_eq_self]
  rw [hcancel] at happly; exact happly.symm

include hΦ hf hφ_comp hf₁_comp hmem₁ hβ₃ in
/-- Annihilating-polynomial transfer across a left-nondegenerate `G`-equivariant pairing: if
`Q : Polynomial R` annihilates the `B`-linear extension of `(φ, f₂)` on `B ⊗[F] V₂`, then `Q` also
annihilates the `B`-linear extension of the right-inverse operator `(φ', f₁')` on `B ⊗[F] V₁`. -/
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
  refine LinearMap.ext fun x ↦ liftBaseChange_eq_zero_of_forall_one_tmul Φ hnd fun v₂ ↦ ?_
  have hc_adj : ∀ (r : R) (u : B ⊗[F] V₁) (v : B ⊗[F] V₂),
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
        (((Module.End.baseChangeHom F B V₁).toRingHom.comp c₁) r u) v =
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B u
        (((Module.End.baseChangeHom F B V₂).toRingHom.comp c₂) r v) := fun r u v ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul b₁ v₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul b₂ w₂ =>
        have h1 : ((Module.End.baseChangeHom F B V₁).toRingHom.comp c₁) r (b₁ ⊗ₜ[F] v₁) =
            b₁ ⊗ₜ[F] c₁ r v₁ := LinearMap.baseChange_tmul (c₁ r) b₁ v₁
        have h2 : ((Module.End.baseChangeHom F B V₂).toRingHom.comp c₂) r (b₂ ⊗ₜ[F] w₂) =
            b₂ ⊗ₜ[F] c₂ r w₂ := LinearMap.baseChange_tmul (c₂ r) b₂ w₂
        rw [h1, h2]
        simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
          LinearMap.baseChangeHom_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          smul_tmul', hcΦ]
      | add _ _ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    | add _ _ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
  have hcomm : ∀ r : R, Commute (((Module.End.baseChangeHom F B V₂).toRingHom.comp c₂) r)
      (ρ₂.periodLinearExt B E hbij₂ (ρ₂.periodInvariantsEnd B E φ f₂ hφE hmem₂)) := fun r ↦
    ρ₂.commute_baseChange_periodLinearExt hbij₂ φ f₂
      ⟨c₂ r, fun g ↦ LinearMap.ext (hc₂G r g)⟩ hφE hmem₂ (hc₂f₂ r)
  rw [eval₂_adjoint_of_pairing _ _ _ _ _ hc_adj
    (liftBaseChange_periodLinearExt_adjoint Φ hΦ hbij₁ hbij₂ hbij₃
      φ φ' f₁ f₁' f₂ f₃ hφE hφ'E hf hφ_comp hf₁_comp hmem₁ hmem₁' hmem₂ hmem₃ hβ₃)
    hcomm Q x (1 ⊗ₜ[F] v₂), hQ, LinearMap.zero_apply, map_zero]

end Monoid

/-- For a normal subgroup `H ⊴ Γ` and `s : Γ`, the diagonal operator `s ⊗ ρ s` preserves the
`H`-period invariants `D_B(ρ|_H)`. -/
theorem tensorMap_mem_periodInvariants_of_normal {Γ : Type*} [Group Γ] [MulSemiringAction Γ B]
    [SMulCommClass Γ F B] [SMulCommClass Γ E B] (H : Subgroup Γ) [H.Normal]
    (ρ : Representation F Γ V₁) (s : Γ) {x : B ⊗[F] V₁}
    (hx : x ∈ Representation.periodInvariants B (ρ.comp H.subtype) E) :
    TensorProduct.map (MulSemiringAction.toAlgHom F B s).toLinearMap (ρ s) x ∈
      Representation.periodInvariants B (ρ.comp H.subtype) E := by
  refine Representation.tensorMap_mem_periodInvariants (ρ := ρ.comp H.subtype)
    (MulSemiringAction.toAlgHom F B s) (ρ s) (fun h ↦ ?_) hx
  refine ⟨⟨s⁻¹ * h.val * s, Subgroup.Normal.conj_mem' ‹H.Normal› h.val h.prop s⟩,
    fun b ↦ by simp [Subgroup.smul_def, mul_smul], fun v ↦ by
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul,
        mul_assoc, mul_inv_cancel_left]⟩

/-- Normal-subgroup specialization of `eval₂_periodLinearExt_eq_zero_of_pairing`: for `H ⊴ Γ`, a
left-nondegenerate `Γ`-equivariant pairing `Φ`, and `s : Γ` whose `B`-linear extension on
`ρ₃.comp H.subtype` is `1`, any polynomial `Q : Polynomial R` annihilating the `B`-linear extension
of `s` on `ρ₂.comp H.subtype` also annihilates that of `s⁻¹` on `ρ₁.comp H.subtype`. -/
theorem eval₂_periodLinearExt_inv_eq_zero_of_pairing {Γ R : Type*} [Group Γ] [MulSemiringAction Γ B]
    [SMulCommClass Γ F B] [SMulCommClass Γ E B] [Semiring R] (H : Subgroup Γ) [H.Normal]
    {ρ₁ : Representation F Γ V₁} {ρ₂ : Representation F Γ V₂} {ρ₃ : Representation F Γ V₃}
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ g v₁ v₂, Φ (ρ₁ g v₁) (ρ₂ g v₂) = ρ₃ g (Φ v₁ v₂))
    (hnd : ∀ v₁, (∀ v₂, Φ v₁ v₂ = 0) → v₁ = 0)
    (hbij₁ : Function.Bijective (Representation.periodComparison B (ρ₁.comp H.subtype) E))
    (hbij₂ : Function.Bijective (Representation.periodComparison B (ρ₂.comp H.subtype) E))
    (hbij₃ : Function.Bijective (Representation.periodComparison B (ρ₃.comp H.subtype) E))
    (c₁ : R →+* Module.End F V₁) (c₂ : R →+* Module.End F V₂)
    (hcΦ : ∀ r v₁ v₂, Φ (c₁ r v₁) v₂ = Φ v₁ (c₂ r v₂))
    (hc₂Γ : ∀ r g v₂, c₂ r (ρ₂ g v₂) = ρ₂ g (c₂ r v₂)) (s : Γ)
    (hsE : ∀ e : E, MulSemiringAction.toAlgHom F B s (algebraMap E B e) = algebraMap E B e)
    (hs'E : ∀ e : E, MulSemiringAction.toAlgHom F B s⁻¹ (algebraMap E B e) = algebraMap E B e)
    (hβ₃ : Representation.periodLinearExt B E (ρ₃.comp H.subtype) hbij₃
      (Representation.periodInvariantsEnd B E (ρ₃.comp H.subtype)
        (MulSemiringAction.toAlgHom F B s) (ρ₃ s) hsE
        fun _ hx ↦ tensorMap_mem_periodInvariants_of_normal H ρ₃ s hx) = 1)
    {Q : Polynomial R}
    (hQ : Polynomial.eval₂ ((Module.End.baseChangeHom F B V₂).toRingHom.comp c₂)
      (Representation.periodLinearExt B E (ρ₂.comp H.subtype) hbij₂
        (Representation.periodInvariantsEnd B E (ρ₂.comp H.subtype)
          (MulSemiringAction.toAlgHom F B s) (ρ₂ s) hsE
          fun _ hx ↦ tensorMap_mem_periodInvariants_of_normal H ρ₂ s hx)) Q = 0) :
    Polynomial.eval₂ ((Module.End.baseChangeHom F B V₁).toRingHom.comp c₁)
      (Representation.periodLinearExt B E (ρ₁.comp H.subtype) hbij₁
        (Representation.periodInvariantsEnd B E (ρ₁.comp H.subtype)
          (MulSemiringAction.toAlgHom F B s⁻¹) (ρ₁ s⁻¹) hs'E
          fun _ hx ↦ tensorMap_mem_periodInvariants_of_normal H ρ₁ s⁻¹ hx)) Q = 0 :=
  eval₂_periodLinearExt_eq_zero_of_pairing
    (ρ₁ := ρ₁.comp H.subtype) (ρ₂ := ρ₂.comp H.subtype) (ρ₃ := ρ₃.comp H.subtype)
    Φ (fun h ↦ hΦ h.val) hbij₁ hbij₂ hbij₃
    (MulSemiringAction.toAlgHom F B s) (MulSemiringAction.toAlgHom F B s⁻¹)
    (ρ₁ s) (ρ₁ s⁻¹) (ρ₂ s) (ρ₃ s) hsE hs'E (hΦ s) (by ext b; simp)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (fun _ hx ↦ tensorMap_mem_periodInvariants_of_normal H ρ₁ s hx)
    (fun _ hx ↦ tensorMap_mem_periodInvariants_of_normal H ρ₁ s⁻¹ hx)
    (fun _ hx ↦ tensorMap_mem_periodInvariants_of_normal H ρ₂ s hx)
    (fun _ hx ↦ tensorMap_mem_periodInvariants_of_normal H ρ₃ s hx) hβ₃
    hnd c₁ c₂ hcΦ (fun r h ↦ hc₂Γ r h.val) (fun r ↦ LinearMap.ext (hc₂Γ r s)) hQ

end BaseChange

end TauCeti.PeriodRing
