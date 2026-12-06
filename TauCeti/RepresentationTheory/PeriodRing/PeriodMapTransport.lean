/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Transporting period maps along linear equivalences

Given a commutative `k`-algebra `K`, a `K`-linear period map `J : K ⊗[k] V₁ →ₗ[K] H`, and a
`k`-linear equivalence `e : V₁ ≃ₗ[k] V₂`, precomposing `J` with `1 ⊗ e⁻¹` produces the transported
period map `TauCeti.PeriodMap.transport J e : K ⊗[k] V₂ →ₗ[K] H`. This construction is functorial
in `e` (`transport_refl`, `transport_trans`), preserves bijectivity (`bijective_transport_iff`),
preserves naturality along compatible linear maps (`transport_comp_baseChange`), and preserves
`(σ, g)`-equivariance (`transport_tmul_equivariant`, `transport_equivariant_representation`) as
well as Fontaine's diagonal action (`transport_periodAction`).

## Provenance

* Inspired by the period-map transport architecture in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct

namespace TauCeti.PeriodMap

section Transport

variable {k K V₁ V₂ V₃ H : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  [AddCommMonoid V₃] [Module k V₃] [AddCommMonoid H] [Module K H]

/-- Transport a `K`-linear period map `J : K ⊗[k] V₁ →ₗ[K] H` along a `k`-linear equivalence
`e : V₁ ≃ₗ[k] V₂` by precomposing with `1 ⊗ e⁻¹`. -/
def transport (J : K ⊗[k] V₁ →ₗ[K] H) (e : V₁ ≃ₗ[k] V₂) : K ⊗[k] V₂ →ₗ[K] H :=
  J.comp (e.symm.baseChange k K V₂ V₁).toLinearMap

/-- Pointwise evaluation of a transported period map. -/
theorem transport_apply (J : K ⊗[k] V₁ →ₗ[K] H) (e : V₁ ≃ₗ[k] V₂) (t : K ⊗[k] V₂) :
    transport J e t = J (e.symm.toLinearMap.baseChange K t) :=
  (rfl)

@[simp]
theorem transport_tmul (J : K ⊗[k] V₁ →ₗ[K] H) (e : V₁ ≃ₗ[k] V₂) (a : K) (y : V₂) :
    transport J e (a ⊗ₜ[k] y) = J (a ⊗ₜ[k] e.symm y) := by
  simp [transport]

@[simp]
theorem transport_refl (J : K ⊗[k] V₁ →ₗ[K] H) :
    transport J (LinearEquiv.refl k V₁) = J := by
  let _ : Module k H := Module.compHom H (algebraMap k K)
  have _ : IsScalarTower k K H := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp

@[simp]
theorem transport_trans (J : K ⊗[k] V₁ →ₗ[K] H) (e₁ : V₁ ≃ₗ[k] V₂) (e₂ : V₂ ≃ₗ[k] V₃) :
    transport (transport J e₁) e₂ = transport J (e₁.trans e₂) := by
  let _ : Module k H := Module.compHom H (algebraMap k K)
  have _ : IsScalarTower k K H := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp

/-- Transporting a period map along a linear equivalence preserves bijectivity. -/
@[simp]
theorem bijective_transport_iff (J : K ⊗[k] V₁ →ₗ[K] H) (e : V₁ ≃ₗ[k] V₂) :
    Function.Bijective (transport J e) ↔ Function.Bijective J :=
  (e.symm.baseChange k K V₂ V₁).toEquiv.bijective_comp J

/-- Naturality of transported period maps: if `e₁, e₂` intertwine `fV : V₁ →ₗ[k] V₁'` with
`fW : V₂ →ₗ[k] V₂'` and `J₁, J₂` intertwine `1 ⊗ fV` with `fH : H →ₗ[K] H'`, then the transported
period maps intertwine `1 ⊗ fW` with `fH`. -/
theorem transport_comp_baseChange {V₁' V₂' H' : Type*}
    [AddCommMonoid V₁'] [Module k V₁'] [AddCommMonoid V₂'] [Module k V₂']
    [AddCommMonoid H'] [Module K H']
    (J₁ : K ⊗[k] V₁ →ₗ[K] H) (J₂ : K ⊗[k] V₁' →ₗ[K] H')
    (e₁ : V₁ ≃ₗ[k] V₂) (e₂ : V₁' ≃ₗ[k] V₂')
    (fV : V₁ →ₗ[k] V₁') (fW : V₂ →ₗ[k] V₂') (fH : H →ₗ[K] H')
    (he : ∀ x : V₁, e₂ (fV x) = fW (e₁ x))
    (hJ : J₂.comp (fV.baseChange K) = fH.comp J₁) :
    (transport J₂ e₂).comp (fW.baseChange K) = fH.comp (transport J₁ e₁) := by
  let _ : Module k H' := Module.compHom H' (algebraMap k K)
  have _ : IsScalarTower k K H' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact TensorProduct.AlgebraTensorModule.ext fun a y ↦ by
    have hsymm : e₂.symm (fW y) = fV (e₁.symm y) :=
      e₂.injective (by simp [he])
    have hJ' := LinearMap.congr_fun hJ (a ⊗ₜ[k] e₁.symm y)
    simpa [hsymm] using hJ'

/-- Equivariance of a transported period map under a pure-tensor action `(a, y) ↦ σ a ⊗ gW y` and
a target map `β : H → H`. -/
theorem transport_tmul_equivariant (J : K ⊗[k] V₁ →ₗ[K] H) (e : V₁ ≃ₗ[k] V₂)
    (σ : K → K) (gV : V₁ → V₁) (gW : V₂ → V₂) (β : H → H)
    (he : ∀ x : V₁, e (gV x) = gW (e x))
    (hJ : ∀ (a : K) (x : V₁), J (σ a ⊗ₜ[k] gV x) = β (J (a ⊗ₜ[k] x)))
    (a : K) (y : V₂) :
    transport J e (σ a ⊗ₜ[k] gW y) = β (transport J e (a ⊗ₜ[k] y)) := by
  have hsymm : e.symm (gW y) = gV (e.symm y) :=
    e.injective (by simp [he])
  simp [hsymm, hJ]

/-- Specialization of `transport_tmul_equivariant` to an equivariant linear equivalence
`e : Representation.Equiv ρ₁ ρ₂` of representations of a monoid `G`. -/
theorem transport_equivariant_representation {G : Type*} [Monoid G]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (J : K ⊗[k] V₁ →ₗ[K] H) (e : Representation.Equiv ρ₁ ρ₂)
    (g : G) (σ : K → K) (β : H → H)
    (hJ : ∀ (a : K) (x : V₁), J (σ a ⊗ₜ[k] ρ₁ g x) = β (J (a ⊗ₜ[k] x)))
    (a : K) (y : V₂) :
    transport J e.toLinearEquiv (σ a ⊗ₜ[k] ρ₂ g y) =
      β (transport J e.toLinearEquiv (a ⊗ₜ[k] y)) :=
  transport_tmul_equivariant J e.toLinearEquiv σ (ρ₁ g) (ρ₂ g) β
    (fun x ↦ by
      simpa using Representation.IntertwiningMap.isIntertwining ρ₁ ρ₂ e.toIntertwiningMap g x)
    hJ a y

/-- If a period map `J : K ⊗[k] V₁ →ₗ[K] H` intertwines Fontaine's diagonal action
`ρ₁.periodAction K g` with `β : H → H`, then its transport along `e : Representation.Equiv ρ₁ ρ₂`
intertwines `ρ₂.periodAction K g` with `β`. -/
theorem transport_periodAction {G : Type*} [Monoid G]
    [MulSemiringAction G K] [SMulCommClass G k K]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (J : K ⊗[k] V₁ →ₗ[K] H) (e : Representation.Equiv ρ₁ ρ₂)
    (g : G) (β : H → H)
    (hJ : ∀ t : K ⊗[k] V₁, J (ρ₁.periodAction K g t) = β (J t))
    (t : K ⊗[k] V₂) :
    transport J e.toLinearEquiv (ρ₂.periodAction K g t) =
      β (transport J e.toLinearEquiv t) := by
  rw [transport_apply, transport_apply]
  have h := Representation.periodAction_baseChange e.symm.toIntertwiningMap g t
  have hcoe : e.toLinearEquiv.symm.toLinearMap = e.symm.toIntertwiningMap.toLinearMap := by
    ext y
    rfl
  rw [hcoe, ← h, hJ]

end Transport

end TauCeti.PeriodMap
