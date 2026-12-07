/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining

import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.KrullSchmidt.Cancellation

/-!
# Cancelling a trivial line from an equivalence of representations

Let `ρ` and `σ` be representations of a monoid `G` over a field `k`, and write `1` for the trivial
representation of `G` on `k`. If `1 ⊕ ρ` and `1 ⊕ σ` are equivalent, then so are `ρ` and `σ`
(`Representation.nonempty_equiv_trivial_prod_iff`). No finiteness or semisimplicity is assumed:
the trivial line cancels from every direct sum.

This is the Krull–Schmidt–Azumaya cancellation of a summand with local endomorphism ring
(`TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isLocalRing_end`), applied to the
`k[G]`-modules of the representations. The trivial line is a simple `k[G]`-module, so its
endomorphisms form a division ring, which is local.

## Main results

* `Representation.nonempty_equiv_trivial_prod_iff`: `1 ⊕ ρ ≅ 1 ⊕ σ` exactly when `ρ ≅ σ`.

## References

* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, second edition, §12, for the
  exchange and cancellation of summands with local endomorphism rings.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- **The trivial line cancels from equivalences of representations.** Over a field, the
representations `1 ⊕ ρ` and `1 ⊕ σ`, where `1` is the trivial representation on the base field,
are equivalent exactly when `ρ` and `σ` are. No finiteness or semisimplicity is needed. -/
theorem nonempty_equiv_trivial_prod_iff {ρ : Representation k G V} {σ : Representation k G W} :
    Nonempty (((trivial k G k).prod ρ).Equiv ((trivial k G k).prod σ)) ↔
      Nonempty (ρ.Equiv σ) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨(Equiv.refl _).prodCongr e⟩⟩
  -- The trivial line is a simple `k[G]`-module, so its endomorphism ring is a division ring and
  -- hence local.
  have : IsSimpleModule k[G] (trivial k G k).asModule :=
    (irreducible_iff_isSimpleModule_asModule _).mp inferInstance
  have : IsLocalRing (Module.End k[G] (trivial k G k).asModule) := by
    let := Module.End.instDivisionRing (R := k[G]) (M := (trivial k G k).asModule)
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
    rcases eq_or_ne f 0 with hf | hf
    · simp [hf]
    · exact .inl hf.isUnit
  rw [TauCeti.Representation.nonempty_equiv_iff]
  exact TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isLocalRing_end
    ⟨LinearEquiv.prodComm _ _ _ ≪≫ₗ ((trivial k G k).prodAsModuleEquiv ρ).symm ≪≫ₗ
      TauCeti.Representation.asModuleLinearEquivOfEquiv e ≪≫ₗ
      (trivial k G k).prodAsModuleEquiv σ ≪≫ₗ LinearEquiv.prodComm _ _ _⟩

end Representation
