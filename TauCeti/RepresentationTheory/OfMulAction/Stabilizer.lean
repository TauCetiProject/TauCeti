/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Extension

/-!
# Extending a stabilizer-fixed vector along an orbit

If a group permutes a basis, an equivariant map supported on one orbit can send a chosen
basis vector to any vector fixed by its stabilizer. The extension takes the corresponding
translates on that orbit and vanishes elsewhere. This avoids averaging over the stabilizer,
so it also works in modular characteristic.
-/

public section

namespace Representation

open MulAction

variable {R G X V W : Type*} [Semiring R] [Group G] [MulAction G X]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Extend a stabilizer-fixed vector to an equivariant function supported on the
orbit of the given point. -/
theorem exists_equivariant_of_stabilizer (τ : Representation R G W) (x : X) (w : W)
    (hw : ∀ g ∈ MulAction.stabilizer G x, τ g w = w) :
    ∃ f : X → W, f x = w ∧ (∀ g y, f (g • y) = τ g (f y)) ∧
      ∀ y ∉ orbit G x, f y = 0 := by
  let : MulAction G W := MulAction.compHom W τ
  have hfix : MulAction.stabilizer G x ≤ MulAction.stabilizer G w := by
    intro g hg
    rw [mem_stabilizer_iff, compHom_smul_def, Module.End.smul_def]
    exact hw g hg
  obtain ⟨f, hx, hf, hzero⟩ := MulAction.exists_equivariant_of_stabilizer x w 0 hfix
    (fun g ↦ by rw [compHom_smul_def, Module.End.smul_def, map_zero])
  refine ⟨f, hx, ?_, hzero⟩
  intro g y
  rw [hf, compHom_smul_def, Module.End.smul_def]

/-- Extend a stabilizer-fixed vector to an intertwiner from a representation with a
permuted basis, taking zero on the other basis orbits. -/
theorem exists_intertwiner_of_stabilizer (ρ : Representation R G V) (τ : Representation R G W)
    (b : Module.Basis X R V) (hb : ∀ g x, ρ g (b x) = b (g • x)) (x : X) (w : W)
    (hw : ∀ g ∈ stabilizer G x, τ g w = w) :
    ∃ F : V →ₗ[R] W, F (b x) = w ∧ (∀ g, F.comp (ρ g) = (τ g).comp F) ∧
      ∀ y ∉ orbit G x, F (b y) = 0 := by
  obtain ⟨f, hx, hmap, hzero⟩ := τ.exists_equivariant_of_stabilizer x w hw
  refine ⟨b.constr ℕ f, by rw [Module.Basis.constr_basis, hx], ?_, ?_⟩
  · intro g
    apply b.ext
    intro y
    simp only [LinearMap.comp_apply, hb, Module.Basis.constr_basis, hmap]
  · intro y hy
    rw [Module.Basis.constr_basis, hzero y hy]

end Representation
