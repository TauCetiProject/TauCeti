/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Retraction
import TauCeti.GroupTheory.Coset.Basic

/-!
# Commuting Hecke operators and function realization under retractions

This file complements `TauCeti.RepresentationTheory.HeckeOperator.Retraction` with the
commutativity and function-realization steps used to build commuting families of local and
spherical Hecke operators on level spaces.

## Main results

* `Representation.commute_heckeOperator_comp`: Hecke operators pulled back along homomorphisms
  whose images commute on the supports of the test functions commute.
* `Representation.heckeOperator_funLeft_indicator_of_retraction`: under a group retraction
  `r ∘ a = id` with `L = L₀.comap r ⊓ M` and `∀ h, a h ∈ M`, applying the left-translation Hecke
  operator of a right `L₀`-invariant `F` along `a` to `1_L` gives `(F ∘ r) * 1_M`.
* `Representation.isHeckeOperatorOf_heckeOperator_comp_of_retraction`: the restriction of
  `Representation.heckeOperator (ρ.comp a) L₀ F` to `W^L` is realized by `(F ∘ r) * 1_M`.
* `Representation.heckeOperator_funLeft_mul_left_inv`: left-invariant factors commute past the
  left-translation Hecke operator.
* `Representation.IsHeckeOperatorOf.heckeOperator_mul_of_left_inv`: left-composing a realized
  Hecke operator of `ψ * φ` with a Hecke operator whose support leaves `ψ` invariant realizes
  `ψ` times the left-translated Hecke sum of `φ`.

## Provenance

Adapted and generalized from `New.isCommutingHeckeFamily_of_isLocalRetraction` and
`New.exists_isHeckeFunctionRelation` in `src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean`
of `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Function Set

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]

/-- If `a : H₁ →* G` and `b : H₂ →* G` have commuting images on the supports of `F₁ : H₁ → A` and
`F₂ : H₂ → A`, both with finite coset support, then `Representation.heckeOperator (ρ.comp a) L₁ F₁`
and `Representation.heckeOperator (ρ.comp b) L₂ F₂` commute. -/
theorem commute_heckeOperator_comp {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    {ρ : Representation A G W} {a : H₁ →* G} {b : H₂ →* G}
    {L₁ : Subgroup H₁} {L₂ : Subgroup H₂} {F₁ : H₁ → A} {F₂ : H₂ → A}
    (hF₁ : (support fun q : H₁ ⧸ L₁ ↦ F₁ q.out).Finite)
    (hF₂ : (support fun q : H₂ ⧸ L₂ ↦ F₂ q.out).Finite)
    (hcomm : ∀ h₁ : H₁, F₁ h₁ ≠ 0 → ∀ h₂ : H₂, F₂ h₂ ≠ 0 → Commute (a h₁) (b h₂)) :
    Commute (heckeOperator (ρ.comp a) L₁ F₁) (heckeOperator (ρ.comp b) L₂ F₂) := by
  rw [heckeOperator_eq_sum hF₁, heckeOperator_eq_sum hF₂]
  refine Commute.sum_left _ _ _ fun q₁ hq₁ ↦ Commute.sum_right _ _ _ fun q₂ hq₂ ↦ ?_
  have h₁ : F₁ q₁.out ≠ 0 := mem_support.mp (hF₁.mem_toFinset.mp hq₁)
  have h₂ : F₂ q₂.out ≠ 0 := mem_support.mp (hF₂.mem_toFinset.mp hq₂)
  exact ((hcomm q₁.out h₁ q₂.out h₂).map ρ).smul_left (F₁ q₁.out) |>.smul_right (F₂ q₂.out)

/-- Under a group retraction `r ∘ a = id` with `L = L₀.comap r ⊓ M` and `∀ h, a h ∈ M`, for any
right `L₀`-invariant `F : H → A` with finite coset support, applying the left-translation Hecke
operator of `F` along `a` to the indicator of `L` yields `(F ∘ r) * 1_M`. -/
theorem heckeOperator_funLeft_indicator_of_retraction {H : Type*} [Group H]
    {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h)
    {L M : Subgroup G} {L₀ : Subgroup H}
    (hL : L = L₀.comap r ⊓ M) (haM : ∀ h : H, a h ∈ M)
    {F : H → A} (hF_right : ∀ h, ∀ k ∈ L₀, F (h * k) = F h)
    (hF_fin : (support fun q : H ⧸ L₀ ↦ F q.out).Finite) :
    heckeOperator ((funLeft (trivial A G A) G).comp a) L₀ F ((L : Set G).indicator 1) =
      (F ∘ r) * (M : Set G).indicator 1 := by
  classical
  ext g
  rw [heckeOperator_eq_sum hF_fin, LinearMap.sum_apply, Finset.sum_apply]
  have h_mem (q : H ⧸ L₀) : (a q.out)⁻¹ * g ∈ L ↔ q = (r g : H ⧸ L₀) ∧ g ∈ M := by
    rw [hL, Subgroup.mem_inf, Subgroup.mem_comap, map_mul, map_inv, hr,
      ← QuotientGroup.eq, QuotientGroup.out_eq', M.mul_mem_cancel_left (M.inv_mem (haM q.out))]
  by_cases hg : g ∈ M
  · simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply,
      funLeft_apply, trivial_apply, Set.indicator_apply, SetLike.mem_coe, h_mem, hg, and_true,
      Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    by_cases hq : (r g : H ⧸ L₀) ∈ hF_fin.toFinset
    · simp [hq, hg, QuotientGroup.apply_out_mk hF_right (r g)]
    · have hzero : F (r g) = 0 := by
        rw [← QuotientGroup.apply_out_mk hF_right (r g)]
        simpa [Set.Finite.mem_toFinset, mem_support] using hq
      simp [hq, hg, hzero]
  · simp [funLeft_apply, h_mem, hg]

/-- Under a group retraction `r ∘ a = id` with `L = L₀.comap r ⊓ M` and `∀ h, a h ∈ M`, if
`F : H → A` is right `L₀`-invariant with finite coset support and
`Representation.heckeOperator (ρ.comp a) L₀ F` preserves `W^L`, then its restriction to `W^L`
is realized as the Hecke operator of `(F ∘ r) * 1_M`. -/
theorem isHeckeOperatorOf_heckeOperator_comp_of_retraction {H : Type*} [Group H]
    {ρ : Representation A G W} {a : H →* G} {r : G →* H} (hr : ∀ h, r (a h) = h)
    {L M : Subgroup G} {L₀ : Subgroup H}
    (hL : L = L₀.comap r ⊓ M) (haM : ∀ h : H, a h ∈ M)
    {F : H → A} (hF_right : ∀ h, ∀ k ∈ L₀, F (h * k) = F h)
    (hF_fin : (support fun q : H ⧸ L₀ ↦ F q.out).Finite)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      heckeOperator (ρ.comp a) L₀ F v ∈ weightSpace (ρ.comp L.subtype) 1) :
    IsHeckeOperatorOf ρ L ((heckeOperator (ρ.comp a) L₀ F).restrict h_mem)
      ((F ∘ r) * (M : Set G).indicator 1) := by
  have h := (isHeckeOperatorOf_one ρ L).heckeOperator_mul hF_fin h_mem
  rwa [mul_one, heckeOperator_funLeft_indicator_of_retraction hr hL haM hF_right hF_fin] at h

/-- If `ψ : G → A` is left-invariant under `(a h)⁻¹` for every `h : H` with `F h ≠ 0`, then
pointwise multiplication by `ψ` commutes with the left-translation Hecke operator of `F` along
`a`. -/
theorem heckeOperator_funLeft_mul_left_inv {H : Type*} [Group H]
    {a : H →* G} {J : Subgroup H} {F : H → A}
    (hF_fin : (support fun q : H ⧸ J ↦ F q.out).Finite)
    {ψ : G → A} (hψ : ∀ h : H, F h ≠ 0 → ∀ g : G, ψ ((a h)⁻¹ * g) = ψ g) (φ : G → A) :
    heckeOperator ((funLeft (trivial A G A) G).comp a) J F (ψ * φ) =
      ψ * heckeOperator ((funLeft (trivial A G A) G).comp a) J F φ := by
  ext g
  rw [Pi.mul_apply, heckeOperator_eq_sum hF_fin, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hFq : F q.out ≠ 0 := mem_support.mp (hF_fin.mem_toFinset.mp hq)
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply,
    funLeft_apply, trivial_apply, Pi.mul_apply, hψ q.out hFq g]
  rw [mul_left_comm]

/-- If `T` is the Hecke operator of `ψ * φ` on `W^K` and `ψ : G → A` is left-invariant under
`(a h)⁻¹` for every `h` with `F h ≠ 0`, then left-composing `T` with
`Representation.heckeOperator (ρ.comp a) J F` realizes `ψ` times the left-translated Hecke sum
of `φ`. -/
theorem IsHeckeOperatorOf.heckeOperator_mul_of_left_inv {H : Type*} [Group H]
    {ρ : Representation A G W} {K : Subgroup G}
    {T : Module.End A (weightSpace (ρ.comp K.subtype) 1)} {ψ φ : G → A}
    (hT : IsHeckeOperatorOf ρ K T (ψ * φ)) {a : H →* G} {J : Subgroup H} {F : H → A}
    (hF_fin : (support fun q : H ⧸ J ↦ F q.out).Finite)
    (hψ : ∀ h : H, F h ≠ 0 → ∀ g : G, ψ ((a h)⁻¹ * g) = ψ g)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp K.subtype) 1,
      heckeOperator (ρ.comp a) J F v ∈ weightSpace (ρ.comp K.subtype) 1) :
    IsHeckeOperatorOf ρ K ((heckeOperator (ρ.comp a) J F).restrict h_mem * T)
      (ψ * heckeOperator ((funLeft (trivial A G A) G).comp a) J F φ) := by
  simpa only [heckeOperator_funLeft_mul_left_inv hF_fin hψ φ] using
    hT.heckeOperator_mul hF_fin h_mem

end Representation
