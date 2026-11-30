/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Intertwining
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.RepresentationTheory.Determinant

/-!
# Split rank-two representations

When a representation `ρ` over a field `k` is equivalent to a product `ρ₁.prod ρ₂` of two
one-dimensional representations, each `g` acts in those coordinates by scalar multiplication by
`det (ρ₁ g)` and `det (ρ₂ g)` (`Representation.Equiv.apply_eq_prod_det_smul_of_finrank_eq_one`).
Consequently, `ρ g` cannot have `μ` as an eigenvalue unless one of the two determinants equals `μ`
(`Representation.Equiv.not_hasEigenvalue_of_prod_finrank_eq_one_of_det_ne`). When `G` is nontrivial
and `ρ` is faithful with determinant `1`, `G` is abelian and any nontrivial element has no
eigenvalue `1` (`Representation.Equiv.exists_central_not_hasEigenvalue_one_of_prod_finrank_eq_one`).

## Main results

* `Representation.Equiv.apply_eq_prod_det_smul_of_finrank_eq_one`: coordinate action by factor
  determinants for a representation equivalent to a product of two lines.
* `Representation.Equiv.not_hasEigenvalue_of_prod_finrank_eq_one_of_det_ne`: eigenvalue exclusion
  when neither factor has determinant `μ`.
* `Representation.Equiv.exists_central_not_hasEigenvalue_one_of_prod_finrank_eq_one`: existence of a
  central element without eigenvalue `1` for a faithful split rank-two representation of
  determinant `1`.
-/

public section

namespace Representation

private theorem eigenspace_eq_bot_of_finrank_eq_one_of_det_ne {k W : Type*} [Field k]
    [AddCommGroup W] [Module k W] (hW : Module.finrank k W = 1) {f : Module.End k W} {μ : k}
    (hc : LinearMap.det f ≠ μ) : Module.End.eigenspace f μ = ⊥ := by
  have : FiniteDimensional k W := Module.finite_of_finrank_pos (by omega)
  exact (Submodule.eq_bot_iff _).mpr fun x hx ↦ by_contra fun hx0 ↦ hc <|
    smul_left_injective k hx0 <| by
      simpa [LinearMap.apply_eq_det_smul_of_finrank_eq_one hW] using
        Module.End.mem_eigenspace_iff.mp hx

/-- If a representation over a field `k` is equivalent to a product of two one-dimensional
representations `ρ₁` and `ρ₂`, then the equivalence transports `ρ g` to scalar multiplication by
`det (ρ₁ g)` and `det (ρ₂ g)` on the two factors. -/
theorem Equiv.apply_eq_prod_det_smul_of_finrank_eq_one
    {k G W₀ W₁ W₂ : Type*} [Field k] [Monoid G] [AddCommGroup W₀] [Module k W₀]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {ρ : Representation k G W₀} {ρ₁ : Representation k G W₁} {ρ₂ : Representation k G W₂}
    (e : ρ.Equiv (ρ₁.prod ρ₂))
    (hW₁ : Module.finrank k W₁ = 1) (hW₂ : Module.finrank k W₂ = 1)
    (g : G) (v : W₀) :
    e (ρ g v) = (LinearMap.det (ρ₁ g) • (e v).1, LinearMap.det (ρ₂ g) • (e v).2) := by
  have : FiniteDimensional k W₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k W₂ := Module.finite_of_finrank_pos (by omega)
  have h := LinearMap.congr_fun (e.isIntertwining' g) v
  exact Prod.ext
    (by simpa [LinearMap.apply_eq_det_smul_of_finrank_eq_one hW₁] using congrArg Prod.fst h)
    (by simpa [LinearMap.apply_eq_det_smul_of_finrank_eq_one hW₂] using congrArg Prod.snd h)

/-- If a representation over a field `k` is equivalent to a product of two one-dimensional
representations `ρ₁` and `ρ₂`, and neither `det (ρ₁ g)` nor `det (ρ₂ g)` equals `μ`, then `ρ g`
does not have `μ` as an eigenvalue. -/
theorem Equiv.not_hasEigenvalue_of_prod_finrank_eq_one_of_det_ne
    {k G W₀ W₁ W₂ : Type*} [Field k] [Monoid G] [AddCommGroup W₀] [Module k W₀]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {ρ : Representation k G W₀} {ρ₁ : Representation k G W₁} {ρ₂ : Representation k G W₂}
    (e : ρ.Equiv (ρ₁.prod ρ₂))
    (hW₁ : Module.finrank k W₁ = 1) (hW₂ : Module.finrank k W₂ = 1)
    {g : G} {μ : k} (hc₁ : LinearMap.det (ρ₁ g) ≠ μ) (hc₂ : LinearMap.det (ρ₂ g) ≠ μ) :
    ¬ Module.End.HasEigenvalue (ρ g) μ := by
  have heig : Module.End.eigenspace (ρ g) μ = ⊥ := by
    have hinter : ∀ x : W₀, e (ρ g x) = ((ρ₁ g).prodMap (ρ₂ g)) (e x) := fun x ↦
      LinearMap.congr_fun (e.isIntertwining' g) x
    rw [TauCeti.eigenspace_eq_comap_of_intertwine (e := e.toLinearEquiv) hinter μ,
      Module.End.eigenspace_prodMap,
      eigenspace_eq_bot_of_finrank_eq_one_of_det_ne hW₁ hc₁,
      eigenspace_eq_bot_of_finrank_eq_one_of_det_ne hW₂ hc₂,
      Submodule.prod_bot, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr e.injective]
  exact fun hev ↦ hev heig

/-- A faithful representation over a field `k` that splits as a product of two one-dimensional
representations and has determinant `1` admits a central element without eigenvalue `1` whenever
`G` is nontrivial. -/
theorem Equiv.exists_central_not_hasEigenvalue_one_of_prod_finrank_eq_one
    {k G W₀ W₁ W₂ : Type*} [Field k] [Monoid G] [Nontrivial G]
    [AddCommGroup W₀] [Module k W₀] [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup W₂] [Module k W₂]
    {ρ : Representation k G W₀} {ρ₁ : Representation k G W₁} {ρ₂ : Representation k G W₂}
    (e : ρ.Equiv (ρ₁.prod ρ₂))
    (hW₁ : Module.finrank k W₁ = 1) (hW₂ : Module.finrank k W₂ = 1)
    (hfaithful : Function.Injective ρ) (hdet : ∀ g : G, LinearMap.det (ρ g) = 1) :
    ∃ g₀ : G, (∀ h : G, g₀ * h = h * g₀) ∧ ¬ Module.End.HasEigenvalue (ρ g₀) 1 := by
  have he_apply (g : G) (v : W₀) := e.apply_eq_prod_det_smul_of_finrank_eq_one hW₁ hW₂ g v
  have hdet_prod (g : G) : LinearMap.det (ρ₁ g) * LinearMap.det (ρ₂ g) = 1 :=
    have : FiniteDimensional k W₁ := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional k W₂ := Module.finite_of_finrank_pos (by omega)
    ((e.det_apply_eq g).trans (LinearMap.det_prodMap _ _)).symm.trans (hdet g)
  have hcomm (g h : G) : g * h = h * g := hfaithful <| LinearMap.ext fun v ↦ e.injective <| by
    simp [map_mul, mul_apply_eq_comp, he_apply, smul_smul, mul_comm]
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hne_one : ¬ (LinearMap.det (ρ₁ g₀) = 1 ∧ LinearMap.det (ρ₂ g₀) = 1) := fun ⟨h1, h2⟩ ↦
    hg₀ <| hfaithful <| (map_one ρ).symm ▸ LinearMap.ext fun v ↦ e.injective
      (by simp [he_apply, h1, h2])
  have hc₁_ne : LinearMap.det (ρ₁ g₀) ≠ 1 := fun h1 ↦
    hne_one ⟨h1, by simpa [h1] using hdet_prod g₀⟩
  have hc₂_ne : LinearMap.det (ρ₂ g₀) ≠ 1 := fun h2 ↦
    hne_one ⟨by simpa [h2] using hdet_prod g₀, h2⟩
  exact ⟨g₀, hcomm g₀, e.not_hasEigenvalue_of_prod_finrank_eq_one_of_det_ne hW₁ hW₂ hc₁_ne hc₂_ne⟩

end Representation
