/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.GroupTheory.GroupAction.Stabilizer.Extension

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

variable {R G X V W : Type*} [Semiring R] [Group G] [MulAction G X]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Extend a stabilizer-fixed vector to an intertwiner from a representation with a
permuted basis, taking zero on the other basis orbits. -/
theorem exists_intertwiner_of_stabilizer (ρ : Representation R G V) (τ : Representation R G W)
    (b : Module.Basis X R V) (hb : ∀ g x, ρ g (b x) = b (g • x)) (x : X) (w : W)
    (hw : ∀ g ∈ stabilizer G x, τ g w = w) :
    ∃ F : V →ₗ[R] W, F (b x) = w ∧ (∀ g, F.comp (ρ g) = (τ g).comp F) ∧
      ∀ y ∉ orbit G x, F (b y) = 0 := by
  let : MulAction G W :=
    { smul := fun g v ↦ τ g v
      one_smul := fun v ↦ congrArg (fun e : Module.End R W ↦ e v) (map_one τ)
      mul_smul := fun g h v ↦ congrArg (fun e : Module.End R W ↦ e v) (map_mul τ g h) }
  have hfix : stabilizer G x ≤ stabilizer G w :=
    fun g hg ↦ mem_stabilizer_iff.mpr (hw g hg)
  obtain ⟨f, hx, hf, hzero⟩ := exists_equivariant_of_stabilizer x w 0 hfix
    (fun g ↦ map_zero (τ g))
  have hmap (g : G) (y : X) : f (g • y) = τ g (f y) := hf g y
  refine ⟨b.constr ℕ f, by rw [Module.Basis.constr_basis, hx], ?_, ?_⟩
  · intro g
    apply b.ext
    intro y
    simp only [LinearMap.comp_apply, hb, Module.Basis.constr_basis, hmap]
  · intro y hy
    rw [Module.Basis.constr_basis, hzero y hy]

end Representation
