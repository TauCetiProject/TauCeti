/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.RepresentationTheory.GaloisLattice.Basic
import TauCeti.RepresentationTheory.Smooth.Dual.Basic

/-!
# Duals of integral Galois lattices

The contragredient representation on the integral dual of a Galois lattice is again a Galois
lattice. Continuity is proved using the open kernel of the representation on a finitely generated
module: it is an open subgroup, and it fixes every linear functional under the contragredient
action. The integral dual of a finitely generated module is finite free, so no freeness of `V` is
assumed.

## Main declaration

* `TauCeti.galoisLatticeProperty_dual`: the integral dual of a Galois lattice,
  with its contragredient action, is a Galois lattice.
* `TauCeti.galoisLatticeProperty_contragredient`: transport the contragredient action across a
  linear equivalence with an integral dual.

## References

See J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k V : Type u} [Field k] [AddCommGroup V]
variable [Module.Finite ℤ V]

/-- A representation identified equivariantly with the contragredient of a Galois lattice is
itself a Galois lattice. This form lets a construction retain its intrinsic carrier rather than
replacing it by an integral dual. -/
theorem galoisLatticeProperty_contragredient
    {W : Type u} [AddCommGroup W] [Module ℤ W]
    (ρ : Representation ℤ (Field.absoluteGaloisGroup k) V)
    (τ : Representation ℤ (Field.absoluteGaloisGroup k) W)
    (e : W ≃ₗ[ℤ] Module.Dual ℤ V)
    (he : ∀ (σ : Field.absoluteGaloisGroup k) (w : W) (x : V),
      e (τ σ w) x = e w (ρ σ⁻¹ x))
    (hopen : ∀ x : V, IsOpen {σ | ρ σ x = x}) :
    galoisLatticeProperty k (Rep.of τ) := by
  have : Module.Free ℤ (Module.Dual ℤ V) := inferInstance
  let _ : Module.Free ℤ W := Module.Free.of_equiv e.symm
  let _ : Module.Finite ℤ W := Module.Finite.equiv e.symm
  have : ρ.IsSmooth := (Representation.isSmooth_iff _).2 fun x ↦ by
    simpa only [Representation.coe_stabilizer] using hopen x
  rw [galoisLatticeProperty_iff]
  refine ⟨⟨inferInstance, inferInstance⟩, fun w ↦ ?_⟩
  -- The stabilizer of `w` is that of `e w` in the dual of the smooth representation `ρ`.
  have hw : τ.stabilizer w = ρ.dual.stabilizer (e w) := by
    ext σ
    have hσ : e (τ σ w) = ρ.dual σ (e w) := LinearMap.ext fun x ↦ by
      rw [he, Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
    rw [Representation.mem_stabilizer, Representation.mem_stabilizer, ← hσ, e.injective.eq_iff]
  have hsmooth : e w ∈ ρ.dual.smoothVectors := by
    rw [Representation.smoothVectors_dual_eq_top]
    exact Submodule.mem_top
  simpa only [← hw, Representation.coe_stabilizer] using
    Representation.mem_smoothVectors_iff.1 hsmooth

/-- The contragredient representation on the integral dual of a Galois lattice is again a
Galois lattice. -/
theorem galoisLatticeProperty_dual
    (ρ : Representation ℤ (Field.absoluteGaloisGroup k) V)
    (hopen : ∀ x : V, IsOpen {σ | ρ σ x = x}) :
    galoisLatticeProperty k (Rep.of ρ.dual) := by
  apply galoisLatticeProperty_contragredient ρ ρ.dual (LinearEquiv.refl ℤ _)
  · intro σ f x
    rfl
  · exact hopen

end TauCeti
