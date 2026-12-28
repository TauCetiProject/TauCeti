/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Basic
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Sl2Triple

/-!
# Lifting Arthur homomorphisms through isogenies

Let `f : G₂ → G₁` be an isogeny of affine groups of finite type over a field of characteristic zero,
let `ψ` be an Arthur homomorphism with values in `G₁`, and let `χ : W → kˣ` be a character. A lift
of `ψ` to `G₂` gives a lift of the Langlands homomorphism `w ↦ ψ(w, diag(χ w, (χ w)⁻¹))`. This file
proves the converse: every homomorphism `φ : W → G₂(k)` that lifts the Langlands homomorphism of `ψ`
is the Langlands homomorphism of a unique lift of `ψ`
(`TauCeti.Langlands.ArthurHom.existsUnique_map_eq_of_isIsogeny`).

The restriction of `ψ` to `SL₂` lifts to a unique homomorphism `s : SL₂ → G₂`. If `μ` is the
cocharacter `u ↦ s(diag(u, u⁻¹))`, then `φ(w) μ(χ(w))⁻¹` is a lift of `ψ(w)`. It centralizes `s`
because `s` is the only lift of its image, so `w ↦ φ(w) μ(χ(w))⁻¹` is the restriction to `W` of an
Arthur homomorphism.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, proof of Theorem 5.4.
-/

public section

open CategoryTheory TauCeti.Cocharacter TauCeti.CommHopfAlgCat WithConv

namespace TauCeti.Langlands.ArthurHom

universe u

variable {W : Type*} [Monoid W] {k : Type u} [Field k] [CharZero k]
  {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} {f : H₁ ⟶ H₂}

/-- **Lifting an Arthur homomorphism through an isogeny.** Let `f : G₂ → G₁` be an isogeny of affine
groups of finite type over a field of characteristic zero, `ψ` an Arthur homomorphism with values in
`G₁` and `χ : W → kˣ` a character. Every lift `φ : W → G₂(k)` of the Langlands homomorphism of `ψ`
is the Langlands homomorphism of a unique lift of `ψ`. -/
theorem existsUnique_map_eq_of_isIsogeny [Algebra.FiniteType k H₁] (hf : IsIsogeny f)
    (ψ : ArthurHom W H₁) (χ : W →* kˣ) (φ : W →* WithConv (H₂ →ₐ[k] k))
    (hφ : (BialgHom.mapDomain f.hom).comp φ = ψ.langlandsHom χ) :
    ∃! ψ' : ArthurHom W H₂, ψ'.map f = ψ ∧ ψ'.langlandsHom χ = φ := by
  obtain ⟨s, hs, hsu⟩ := hf.existsUnique_comp_eq_specialLinear ψ.sl2
  -- `S` is the tautological Arthur homomorphism of the centralizer of the lift `s`, and `μ` is the
  -- cocharacter of `s`.
  let S : ArthurHom (MulAction.stabilizer (WithConv (H₂ →ₐ[k] k)) s) H₂ :=
    ⟨Subgroup.subtype _, s, fun g ↦ g.property⟩
  -- The two components of `S`, by definition of the structure.
  have hSw (g) : S.weil g = g := rfl
  have hSs : S.sl2 = s := rfl
  let μ : kˣ →* WithConv (H₂ →ₐ[k] k) := pointsHom k S.cocharacter
  have hμ (u : kˣ) : BialgHom.mapDomain f.hom (μ u) = pointsHom k ψ.cocharacter u := by
    rw [cocharacter_def ψ, ← hs, CommHopfAlgCat.hom_comp, ← BialgHom.comp_assoc, ← hSs,
      ← cocharacter_def S]
    simp [μ, pointsHom_apply, AlgHom.comp_assoc]
  -- The elements `φ(w) μ(χ(w))⁻¹` centralize `s`, because their images `ψ(w)` centralize `ψ`.
  have hw (w : W) : BialgHom.mapDomain f.hom (φ w * (μ (χ w))⁻¹) = ψ.weil w := by
    rw [map_mul, map_inv, hμ, ← MonoidHom.comp_apply, hφ, langlandsHom_apply, mul_inv_cancel_right]
  have hc (w : W) : (φ w * (μ (χ w))⁻¹) • s = s := hsu _ <| by
    beta_reduce
    rw [CommHopfAlgCat.Hom.comp_smul, hs, hw, ψ.weil_smul_sl2]
  have hcomm (w : W) (u : kˣ) : Commute (φ w) (μ u) := by
    have h := (S.commute_weil_pointsHom_cocharacter ⟨_, hc w⟩ u).mul_left
      ((Commute.all (χ w) u).map μ)
    rwa [hSw, inv_mul_cancel_right] at h
  let φ₀ : W →* WithConv (H₂ →ₐ[k] k) :=
    (φ.noncommCoprod μ hcomm).comp ((MonoidHom.id W).prod χ⁻¹)
  have hφ₀ (w : W) : φ₀ w = φ w * (μ (χ w))⁻¹ := by
    simp [φ₀, MonoidHom.noncommCoprod_apply]
  let ψ₀ : ArthurHom W H₂ := ⟨φ₀, s, fun w ↦ by rw [hφ₀, hc]⟩
  -- The two components of `ψ₀`, by definition of the structure.
  have hψ₀ (w : W) : ψ₀.weil w = φ w * (μ (χ w))⁻¹ := hφ₀ w
  have hψ₀s : ψ₀.sl2 = s := rfl
  have hμ' {ψ' : ArthurHom W H₂} (h : ψ'.sl2 = s) (w : W) :
      ψ'.langlandsHom χ w = ψ'.weil w * μ (χ w) := by
    rw [langlandsHom_apply, cocharacter_def, h, ← hSs, ← cocharacter_def]
  refine ⟨ψ₀, ⟨ArthurHom.ext (MonoidHom.ext fun w ↦ ?_) (by rw [sl2_map, hψ₀s, hs]),
    MonoidHom.ext fun w ↦ ?_⟩, ?_⟩
  · rw [weil_map, MonoidHom.comp_apply, hψ₀, hw]
  · rw [hμ' hψ₀s, hψ₀, inv_mul_cancel_right]
  · rintro ψ' ⟨rfl, rfl⟩
    have hs' : ψ'.sl2 = s := hsu _ (sl2_map f ψ').symm
    refine ArthurHom.ext (MonoidHom.ext fun w ↦ ?_) (hs'.trans hψ₀s.symm)
    rw [hψ₀, hμ' hs', mul_inv_cancel_right]

end TauCeti.Langlands.ArthurHom
