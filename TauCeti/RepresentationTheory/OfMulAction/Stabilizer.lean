/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Extending a stabilizer-fixed vector along a basis orbit

If a group permutes a basis, an equivariant map supported on one orbit can send a chosen
basis vector to any vector fixed by its stabilizer. The extension takes the corresponding
translates on that orbit and vanishes elsewhere. This avoids averaging over the stabilizer,
so it also works in modular characteristic.
-/

public section

namespace Representation

open MulAction

variable {R G X V W : Type*} [CommSemiring R] [Group G] [MulAction G X]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Extend a stabilizer-fixed vector to an equivariant function supported on one orbit. -/
theorem exists_equivariant_of_stabilizer (τ : Representation R G W) (x : X) (w : W)
    (hw : ∀ g ∈ stabilizer G x, τ g w = w) :
    ∃ f : X → W, f x = w ∧ (∀ g y, f (g • y) = τ g (f y)) ∧
      ∀ y ∉ orbit G x, f y = 0 := by
  classical
  let f (y : X) := if h : y ∈ orbit G x then τ h.choose w else 0
  have act (g : G) : f (g • x) = τ g w := by
    have h := mem_orbit x g
    have hs : h.choose • x = g • x := h.choose_spec
    simp only [f, dite_eq_left h]
    have hfix : g⁻¹ * h.choose ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, hs, inv_smul_smul]
    have he := congrArg (τ g) (hw _ hfix)
    simpa only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] using he
  have off (y : X) (hy : y ∉ orbit G x) : f y = 0 := dite_eq_right hy
  refine ⟨f, by simpa using act 1, ?_, off⟩
  intro g y
  by_cases hy : y ∈ orbit G x
  · obtain ⟨a, rfl⟩ := hy
    rw [← mul_smul, act, act, map_mul, mul_apply_eq_comp]
  · have hgy : g • y ∉ orbit G x := fun h ↦
      hy (by simpa using mem_orbit_of_mem_orbit g⁻¹ h)
    rw [off _ hgy, off _ hy, map_zero]

/-- Extend a stabilizer-fixed vector to an intertwiner from a representation with a
permuted basis, taking zero on the other basis orbits. -/
theorem exists_intertwiner_of_stabilizer (ρ : Representation R G V) (τ : Representation R G W)
    (b : Module.Basis X R V) (hb : ∀ g x, ρ g (b x) = b (g • x)) (x : X) (w : W)
    (hw : ∀ g ∈ stabilizer G x, τ g w = w) :
    ∃ F : V →ₗ[R] W, F (b x) = w ∧ (∀ g, F.comp (ρ g) = (τ g).comp F) ∧
      ∀ y ∉ orbit G x, F (b y) = 0 := by
  obtain ⟨f, hx, hf, hzero⟩ := τ.exists_equivariant_of_stabilizer x w hw
  refine ⟨b.constr R f, by rw [Module.Basis.constr_basis, hx], ?_, ?_⟩
  · intro g
    apply b.ext
    intro y
    simp only [LinearMap.comp_apply, hb, Module.Basis.constr_basis, hf]
  · intro y hy
    rw [Module.Basis.constr_basis, hzero y hy]

end Representation
