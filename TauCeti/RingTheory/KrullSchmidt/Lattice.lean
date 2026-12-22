/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.RingTheory.KrullSchmidt.Existence

/-!
# Indecomposable integral lattices

`TauCeti.exists_isInternal_isIndecomposableModule_of_finite_of_isTorsionFree` applies
`TauCeti.exists_isInternal_isIndecomposableModule_of_isNoetherian` to an integral lattice
over any ring, retaining freeness and finiteness over `ℤ` on each summand.
-/

public section

open Module

namespace TauCeti

/-- A module over a ring `A` that is finite and torsion-free over `ℤ` is the internal direct sum
of finitely many indecomposable `A`-submodules that are finite and free over `ℤ`. This applies in
particular to lattices over `ℤ`-orders and to `ℤ[G]`-lattices. -/
theorem exists_isInternal_isIndecomposableModule_of_finite_of_isTorsionFree
    {A L : Type*} [Ring A] [AddCommGroup L] [Module A L]
    [Module.Finite ℤ L] [IsTorsionFree ℤ L] :
    ∃ s : Finset (Submodule A L),
      (∀ N : s, IsIndecomposableModule A N.val ∧
        Module.Finite ℤ ↥N.val ∧ Module.Free ℤ ↥N.val) ∧
      DirectSum.IsInternal fun N : s ↦ N.val := by
  classical
  have hZ : IsNoetherian ℤ L := inferInstance
  have : IsNoetherian A L := isNoetherian_of_tower ℤ hZ
  obtain ⟨s, hs, hInternal⟩ :=
    exists_isInternal_isIndecomposableModule_of_isNoetherian (A := A) (M := L)
  have hLattice (N : s) : Module.Finite ℤ ↥N.val ∧ Module.Free ℤ ↥N.val := by
    let f : ↥N.val →ₗ[ℤ] L := N.val.subtype.restrictScalars ℤ
    have hf : Function.Injective f := N.val.subtype_injective
    have : Module.Finite ℤ ↥N.val := Module.Finite.of_injective f hf
    have : IsTorsionFree ℤ ↥N.val := Function.Injective.moduleIsTorsionFree f hf f.map_smul
    exact ⟨inferInstance, inferInstance⟩
  exact ⟨s, fun N ↦ ⟨hs N N.property, hLattice N⟩, hInternal⟩

end TauCeti
