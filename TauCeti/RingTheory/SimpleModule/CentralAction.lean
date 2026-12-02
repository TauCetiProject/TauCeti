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

A linear map out of a module with atomic submodule lattice is injective exactly when it kills no
simple submodule. Consequently, a central element of a ring is regular on an Artinian module
exactly when it annihilates no simple subquotient. In particular, applying this to `z - 1`
detects the absence of nonzero vectors fixed by a central group element on an Artinian
group-algebra module.

For the subquotient criterion, the forward implication uses the descending chain condition: an
injective scalar action on a submodule is surjective there, so regularity passes to its quotients.
The reverse implication is detected by a simple submodule of the kernel.

The application to central group elements occurs in the finite-module dévissage of
[ShortProof], `grh/src/Lib/General/Algebra/CartanMap` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision
`72fead102f663d5c7a407964a13dc0cf9d977207`. The criterion is stated for arbitrary central ring
elements, using the lattice of submodules.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III (composition factors).
-/

public section

namespace LinearMap

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- In a module whose submodule lattice is atomic (for instance an Artinian module), a linear map
is injective exactly when it does not kill any simple submodule. -/
theorem injective_iff_forall_simple_submodule [IsAtomic (Submodule R M)] (f : M →ₗ[R] M') :
    Function.Injective f ↔ ∀ N : Submodule R M, IsSimpleModule R N → ∃ x : N, f x ≠ 0 := by
  constructor
  · intro hinj N hN
    have := hN.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : N)
    exact ⟨x, fun h ↦ hx (Subtype.ext (hinj (h.trans f.map_zero.symm)))⟩
  · intro h
    rw [← ker_eq_bot]
    rcases eq_bot_or_exists_atom_le (ker f) with hker | ⟨N, hN, hle⟩
    · exact hker
    · obtain ⟨x, hx⟩ := h N (isSimpleModule_iff_isAtom.mpr hN)
      exact (hx (mem_ker.mp (hle x.property))).elim

end LinearMap

namespace TauCeti

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- In a module whose submodule lattice is atomic (for instance an Artinian module), a central
element is regular exactly when it does not annihilate any simple submodule. -/
theorem isSMulRegular_iff_forall_simple_submodule [IsAtomic (Submodule R M)] {a : R}
    (ha : a ∈ Set.center R) :
    IsSMulRegular M a ↔ ∀ N : Submodule R M, IsSimpleModule R N → ∃ x : N, a • x ≠ 0 := by
  -- `IsSMulRegular M a` unfolds to injectivity of `a • ·`, which is `⇑(smulLeft a ha)`.
  refine (Module.End.smulLeft (M := M) a ha).injective_iff_forall_simple_submodule.trans <|
    forall_congr' fun N ↦ forall_congr' fun _ ↦ exists_congr fun x ↦ not_congr ?_
  rw [Module.End.smulLeft_apply, ← Submodule.coe_smul, Submodule.coe_eq_zero]

/-- A central element is regular on an Artinian module exactly when it does not annihilate any
simple quotient of any submodule. These are precisely the simple subquotients of the module. -/
theorem isSMulRegular_iff_forall_simple_subquotient [IsArtinian R M] {a : R}
    (ha : a ∈ Set.center R) :
    IsSMulRegular M a ↔
      ∀ (N : Submodule R M) (P : Submodule R N), IsSimpleModule R (N ⧸ P) →
        ∃ x : N ⧸ P, a • x ≠ 0 := by
  constructor
  · intro hinj N P hP
    have := hP.nontrivial
    have hQ := ((hinj.submodule N a).quotient_of_isArtinian ha P)
    obtain ⟨x, hx⟩ := exists_ne (0 : N ⧸ P)
    exact ⟨x, fun h ↦ hx (hQ (h.trans (smul_zero a).symm))⟩
  · intro h
    refine (isSMulRegular_iff_forall_simple_submodule ha).mpr fun N hN ↦ ?_
    let e : (N ⧸ (⊥ : Submodule R N)) ≃ₗ[R] N := Submodule.quotEquivOfEqBot _ rfl
    have : IsSimpleModule R (N ⧸ (⊥ : Submodule R N)) := .congr e
    obtain ⟨x, hx⟩ := h N ⊥ inferInstance
    refine ⟨e x, fun he ↦ hx (e.injective ?_)⟩
    simpa only [map_smul, map_zero] using he

end TauCeti
