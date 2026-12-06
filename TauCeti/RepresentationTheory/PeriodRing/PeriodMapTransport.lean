/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Topology.Defs.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Transporting continuous linear actions and period maps along equivalences

Given an equivariant linear equivalence `e : Representation.Equiv ρ₁ ρ₂` between representations of
a topological monoid `G` on `k`-modules `V₁` and `V₂`, weak continuity against `k`-linear maps into
a topological `k`-module `E` transfers across `e`
(`Representation.Equiv.continuous_linearMap_apply_iff`).

Given a commutative `k`-algebra `K`, a `K`-linear period map `J : K ⊗[k] V₁ →ₗ[K] H`, and a
`k`-linear equivalence `e : V₁ ≃ₗ[k] V₂`, precomposing `J` with `1 ⊗ e⁻¹` produces the transported
period map `TauCeti.PeriodMap.transport J e : K ⊗[k] V₂ →ₗ[K] H`. This construction is functorial
in `e` (`transport_refl`, `transport_trans`), preserves bijectivity (`bijective_transport_iff`),
preserves naturality along compatible linear maps (`transport_comp_baseChange`), and preserves
`(σ, g)`-equivariance (`transport_tmul_equivariant`, `transport_equivariant_representation`) as
well as Fontaine's diagonal action (`transport_periodAction`).

## Provenance

* Inspired by the period-map and Galois-action transport architecture in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct

section ContinuousAction

variable {k G V₁ V₂ E : Type*} [Semiring k] [Monoid G] [TopologicalSpace G]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  [AddCommMonoid E] [Module k E] [TopologicalSpace E]
  {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}

/-- If `g ↦ (l ∘ e) (ρ₁ g (e⁻¹ y))` is continuous for an equivariant linear equivalence
`e : Representation.Equiv ρ₁ ρ₂`, then `g ↦ l (ρ₂ g y)` is continuous. -/
theorem Representation.Equiv.continuous_linearMap_apply (e : Representation.Equiv ρ₁ ρ₂)
    {y : V₂} {l : V₂ →ₗ[k] E}
    (h : Continuous fun g : G ↦ (l.comp e.toLinearMap) (ρ₁ g (e.symm y))) :
    Continuous fun g : G ↦ l (ρ₂ g y) := by
  have heq : (fun g : G ↦ l (ρ₂ g y)) = fun g : G ↦ (l.comp e.toLinearMap) (ρ₁ g (e.symm y)) := by
    funext g
    have hρ := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) (e.symm y)
    simpa using congrArg l hρ.symm
  rwa [heq]

/-- Weak continuity of a representation against `k`-linear maps into a topological `k`-module `E` is
invariant under equivariant linear equivalences. -/
theorem Representation.Equiv.continuous_linearMap_apply_iff (e : Representation.Equiv ρ₁ ρ₂) :
    (∀ (x : V₁) (l : V₁ →ₗ[k] E), Continuous fun g : G ↦ l (ρ₁ g x)) ↔
      (∀ (y : V₂) (l : V₂ →ₗ[k] E), Continuous fun g : G ↦ l (ρ₂ g y)) :=
  ⟨fun h y l ↦ e.continuous_linearMap_apply (h (e.symm y) (l.comp e.toLinearMap)),
   fun h x l ↦ e.symm.continuous_linearMap_apply (h (e x) (l.comp e.symm.toLinearMap))⟩

end ContinuousAction

namespace TauCeti.PeriodMap

section Transport

variable {k K V₁ V₂ V₃ H : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  [AddCommMonoid V₃] [Module k V₃] [AddCommMonoid H] [Module K H]

/-- Transport a `K`-linear period map `J : K ⊗[k] V₁ →ₗ[K] H` along a `k`-linear equivalence
`e : V₁ ≃ₗ[k] V₂` by precomposing with `1 ⊗ e⁻¹`. -/
def transport (J : K ⊗[k] V₁ →ₗ[K] H) (e : V₁ ≃ₗ[k] V₂) : K ⊗[k] V₂ →ₗ[K] H :=
  J.comp (e.symm.baseChange k K V₂ V₁).toLinearMap

@[simp]
theorem transport_tmul (J : K ⊗[k] V₁ →ₗ[K] H) (e : V₁ ≃ₗ[k] V₂) (a : K) (y : V₂) :
    transport J e (a ⊗ₜ[k] y) = J (a ⊗ₜ[k] e.symm y) := by
  simp [transport]

@[simp]
theorem transport_refl (J : K ⊗[k] V₁ →ₗ[K] H) :
    transport J (LinearEquiv.refl k V₁) = J := by
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

theorem transport_trans (J : K ⊗[k] V₁ →ₗ[K] H) (e₁ : V₁ ≃ₗ[k] V₂) (e₂ : V₂ ≃ₗ[k] V₃) :
    transport (transport J e₁) e₂ = transport J (e₁.trans e₂) := by
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- Transporting a period map along a linear equivalence preserves bijectivity. -/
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
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    have hsymm : e₂.symm (fW y) = fV (e₁.symm y) :=
      e₂.injective (by simp [he])
    have hJ' := LinearMap.congr_fun hJ (a ⊗ₜ[k] e₁.symm y)
    simpa [hsymm] using hJ'
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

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
    (fun x ↦ LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x) hJ a y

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
  have h := Representation.periodAction_baseChange e.symm.toIntertwiningMap g t
  exact (congrArg J h.symm).trans (hJ _)

end Transport

end TauCeti.PeriodMap
