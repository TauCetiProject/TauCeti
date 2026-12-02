/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Module.Submodule.ScalarAction
import Mathlib.RingTheory.Artinian.Module

/-!
# Central elements on Artinian modules

A central element of a ring acts injectively on an Artinian module exactly when it annihilates
no simple subquotient. In particular, applying this to `z - 1` detects the absence of nonzero
vectors fixed by a central group element on an Artinian group-algebra module.

The forward implication uses the descending chain condition: an injective scalar action on a
submodule is surjective there, so its inverse also preserves the submodule. The reverse implication
is detected by a simple submodule of the kernel.

The application to central group elements occurs in the finite-module dévissage of
[ShortProof], `grh/src/Lib/General/Algebra/CartanMap` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision
`72fead102f663d5c7a407964a13dc0cf9d977207`. The criterion is stated for arbitrary central ring
elements, using the lattice of submodules.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III (composition factors).
-/

public section

namespace TauCeti

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A central element acts injectively on an Artinian module exactly when it does not
annihilate any simple submodule. -/
theorem injective_smul_iff_forall_simple_submodule [IsArtinian R M] {a : R}
    (ha : a ∈ Set.center R) :
    Function.Injective (fun x : M ↦ a • x) ↔
      ∀ N : Submodule R M, IsSimpleModule R N → ∃ x : N, a • x ≠ 0 := by
  constructor
  · intro hinj N hN
    have := hN.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : N)
    refine ⟨x, fun h ↦ hx (Subtype.ext ?_)⟩
    exact hinj (by simpa using congrArg Subtype.val h)
  · intro h
    let f : M →ₗ[R] M := Module.End.smulLeft a ha
    apply (LinearMap.ker_eq_bot (f := f)).mp
    rcases eq_bot_or_exists_atom_le (LinearMap.ker f) with hker | ⟨N, hN, hle⟩
    · exact hker
    · obtain ⟨x, hx⟩ := h N (isSimpleModule_iff_isAtom.mpr hN)
      exact (hx (Subtype.ext (hle x.property))).elim

/-- A central element acts injectively on an Artinian module exactly when it does not
annihilate any simple quotient of any submodule. These are precisely the simple subquotients
of the module. -/
theorem injective_smul_iff_forall_simple_subquotient [IsArtinian R M] {a : R}
    (ha : a ∈ Set.center R) :
    Function.Injective (fun x : M ↦ a • x) ↔
      ∀ (N : Submodule R M) (P : Submodule R N), IsSimpleModule R (N ⧸ P) →
        ∃ x : N ⧸ P, a • x ≠ 0 := by
  constructor
  · intro hinj N P hP
    have := hP.nontrivial
    have hN : Function.Injective (fun x : N ↦ a • x) :=
      fun x y h ↦ Subtype.ext (hinj (congrArg Subtype.val h))
    have hQ := P.injective_smul_quotient ha hN
    obtain ⟨x, hx⟩ := exists_ne (0 : N ⧸ P)
    exact ⟨x, fun h ↦ hx (hQ (by simpa using h))⟩
  · intro h
    apply (injective_smul_iff_forall_simple_submodule ha).mpr
    intro N hN
    let e : (N ⧸ (⊥ : Submodule R N)) ≃ₗ[R] N := Submodule.quotEquivOfEqBot _ rfl
    have : IsSimpleModule R (N ⧸ (⊥ : Submodule R N)) := .congr e
    obtain ⟨x, hx⟩ := h N ⊥ inferInstance
    refine ⟨e x, fun he ↦ hx (e.injective ?_)⟩
    simpa only [map_smul, map_zero] using he

end TauCeti
