/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Transport
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Transporting period maps along representation equivalences

If a `K`-linear period map `J : K ⊗[k] V₁ →ₗ[K] H` intertwines Fontaine's diagonal action
`ρ₁.periodAction K g` with `β : H → H`, then its transport
`(e.toLinearEquiv.baseChange k K V₁ V₂).congrLeft H K J` along `e : Representation.Equiv ρ₁ ρ₂`
intertwines `ρ₂.periodAction K g` with `β`.

## Provenance

* Inspired by the period-map transport architecture in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct

namespace Representation.Equiv

/-- If a period map `J : K ⊗[k] V₁ →ₗ[K] H` intertwines Fontaine's diagonal action
`ρ₁.periodAction K g` with `β : H → H`, then its transport
`(e.toLinearEquiv.baseChange k K V₁ V₂).congrLeft H K J` along `e : Representation.Equiv ρ₁ ρ₂`
intertwines `ρ₂.periodAction K g` with `β`. -/
theorem congrLeft_baseChange_periodAction {k K G V₁ V₂ H : Type*}
    [CommSemiring k] [CommSemiring K] [Algebra k K] [Monoid G]
    [MulSemiringAction G K] [SMulCommClass G k K]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid H] [Module K H]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (e : Representation.Equiv ρ₁ ρ₂) (J : K ⊗[k] V₁ →ₗ[K] H)
    (g : G) (β : H → H)
    (hJ : ∀ t : K ⊗[k] V₁, J (ρ₁.periodAction K g t) = β (J t))
    (t : K ⊗[k] V₂) :
    (e.toLinearEquiv.baseChange k K V₁ V₂).congrLeft H K J (ρ₂.periodAction K g t) =
      β ((e.toLinearEquiv.baseChange k K V₁ V₂).congrLeft H K J t) := by
  have hcoe : e.symm.toIntertwiningMap.toLinearMap = e.toLinearEquiv.symm.toLinearMap := by
    ext y
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.Equiv.coe_toIntertwiningMap, ← Representation.Equiv.toLinearMap_symm,
      Representation.Equiv.coe_toLinearMap]
  have h : ρ₁.periodAction K g (e.toLinearEquiv.symm.baseChange k K V₂ V₁ t) =
      e.toLinearEquiv.symm.baseChange k K V₂ V₁ (ρ₂.periodAction K g t) := by
    simpa only [hcoe, ← LinearEquiv.coe_baseChange, LinearEquiv.coe_toLinearMap] using
      Representation.periodAction_baseChange e.symm.toIntertwiningMap g t
  rw [LinearEquiv.congrLeft_baseChange_apply, LinearEquiv.congrLeft_baseChange_apply, ← h, hJ]

end Representation.Equiv
