/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Intertwining.Transport

/-! # Products, basis transport and cyclic contragredient representations -/

public section

namespace Representation

variable {k G X V : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V]

section Equivariant

variable [MulAction G X] {W : Type*} [AddCommGroup W] [Module k W]

/-- A product of equivariant functions is equivariant for the product representation. -/
theorem prod_equivariant (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    (hH : ∀ g x, H (g • x) = sigma g (H x)) :
    ∀ g x, (F (g • x), H (g • x)) = (rho.prod sigma) g (F x, H x) := by
  intro g x
  ext <;> simp [hF, hH]

/-- Equivariance of a vector-valued function is preserved by a constant basis transport. -/
theorem transport_apply_equivariant (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x)) :
    ∀ g x, e (F (g • x)) = (rho.transport e) g (e (F x)) := by
  intro g x
  rw [hF]
  simpa only [Representation.Equiv.coe_toIntertwiningMap, Representation.transportEquiv_apply]
    using Representation.IntertwiningMap.isIntertwining rho (rho.transport e)
      (rho.transportEquiv e).toIntertwiningMap g (F x)

end Equivariant

section Dual

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The contragredient orbit of a sum of coordinate functionals for a product representation is
the sum of the two contragredient coordinate orbits. -/
theorem dual_prod_apply_coprod (rho : Representation k G V)
    (sigma : Representation k G W) (g : G)
    (a : Module.Dual k V) (b : Module.Dual k W) :
    (rho.prod sigma).dual g ((a.coprod b)) =
      ((rho.dual g a).coprod (sigma.dual g b)) := by
  apply LinearMap.ext
  rintro ⟨v, w⟩
  -- The product representation and the coprod dual map evaluate coordinatewise.
  change a (rho g⁻¹ v) + b (sigma g⁻¹ w) =
    a (rho g⁻¹ v) + b (sigma g⁻¹ w)
  rfl

end Dual

variable {W : Type*} [AddCommGroup W] [Module k W]

-- Match the underlying linear maps without unfolding the bundled dual equivalence.
private theorem dualTransport_intertwines (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (g : G) (a : Module.Dual k V) :
    e.symm.dualMap (rho.dual g a) = (rho.transport e).dual g (e.symm.dualMap a) := by
  have he (b : Module.Dual k V) : (rho.transportEquiv e).dual b = e.symm.dualMap b :=
    LinearMap.ext fun w ↦ by
      simp [Representation.Equiv.dual_apply_apply, LinearEquiv.dualMap_apply]
  simpa only [Representation.Equiv.coe_toIntertwiningMap, he] using
    Representation.IntertwiningMap.isIntertwining _ _
      (rho.transportEquiv e).dual.toIntertwiningMap g a

/-- Constant basis transport carries the entire cyclic dual space onto the cyclic dual space for
the conjugated representation. -/
theorem map_dualMap_cyclicSubrepresentation (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (ell : Module.Dual k V) :
    Submodule.map e.symm.dualMap.toLinearMap ((rho.dual.cyclicSubrepresentation ell)).toSubmodule =
      ((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact rho.dual.mem_of_mem_cyclicSubrepresentation
      (p := ((rho.transport e).dual.cyclicSubrepresentation
        (e.symm.dualMap ell)).toSubmodule.comap e.symm.dualMap.toLinearMap)
      (fun g ↦ by
        -- Membership in the comap means membership after applying the dual transport.
        change e.symm.dualMap (rho.dual g ell) ∈
          ((rho.transport e).dual.cyclicSubrepresentation (e.symm.dualMap ell)).toSubmodule
        rw [dualTransport_intertwines e rho]
        exact ((rho.transport e).dual.cyclicSubrepresentation
          (e.symm.dualMap ell)).apply_mem_toSubmodule g
          ((rho.transport e).dual.mem_cyclicSubrepresentation_self _)) ha
  · rw [Representation.toSubmodule_cyclicSubrepresentation]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    -- The spanning generator is the dual translate by this same group element.
    change ((rho.transport e)).dual g (e.symm.dualMap ell) ∈
      Submodule.map e.symm.dualMap.toLinearMap ((rho.dual.cyclicSubrepresentation ell)).toSubmodule
    rw [← dualTransport_intertwines e rho]
    exact ⟨rho.dual g ell, (rho.dual.cyclicSubrepresentation ell).apply_mem_toSubmodule g
      (rho.dual.mem_cyclicSubrepresentation_self ell), rfl⟩

/-- Membership in the cyclic dual is unchanged by simultaneous constant basis transport. -/
theorem dualMap_mem_cyclicSubrepresentation_iff (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) (a : Module.Dual k V) :
    e.symm.dualMap a ∈ (((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell)) ↔
      a ∈ (rho.dual.cyclicSubrepresentation ell) := by
  -- Subrepresentation membership is membership in its underlying submodule.
  change e.symm.dualMap a ∈
    ((rho.transport e).dual.cyclicSubrepresentation (e.symm.dualMap ell)).toSubmodule ↔
      a ∈ (rho.dual.cyclicSubrepresentation ell).toSubmodule
  rw [← map_dualMap_cyclicSubrepresentation, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

/-- Constant basis transport gives an equivalence of the inherited cyclic dual actions. -/
noncomputable def cyclicSubrepresentationDualTransportEquiv (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) :
    (rho.dual.cyclicSubrepresentation ell).toRepresentation.Equiv
      ((rho.transport e).dual.cyclicSubrepresentation (e.symm.dualMap ell)).toRepresentation :=
  .mk ((e.symm.dualMap.submoduleMap (rho.dual.cyclicSubrepresentation ell).toSubmodule).trans
    (LinearEquiv.ofEq _ _ (map_dualMap_cyclicSubrepresentation e rho ell))) fun g ↦ by
      ext a : 1
      apply Subtype.ext
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.submoduleMap_apply,
        Subrepresentation.coe_toRepresentation_apply] using dualTransport_intertwines e rho g a

/-- Cyclic dual transport sends a functional to its precomposition with the inverse basis map. -/
@[simp]
theorem cyclicSubrepresentationDualTransportEquiv_apply (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V)
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    (cyclicSubrepresentationDualTransportEquiv e rho ell a : Module.Dual k W) =
      e.symm.dualMap a := by
  simp [cyclicSubrepresentationDualTransportEquiv]

end Representation
