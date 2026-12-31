/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Irreducible quotients of a representation

The quotient of a representation by a subrepresentation `σ` is irreducible exactly when `σ` is
maximal, that is, a coatom of the lattice of subrepresentations. This is the counterpart for
quotients of `Representation.isIrreducible_toRepresentation_of_isAtom`, and the analogue for
representations of Mathlib's `isSimpleModule_iff_isCoatom`.

## Main results

* `Subrepresentation.isSimpleOrder_quotient_iff_isCoatom`: over a commutative ring, `σ.quotient` has
  exactly two subrepresentations if and only if `σ` is a coatom. Over a field, the left side is
  `Representation.IsIrreducible σ.quotient` by definition.
* `Subrepresentation.nontrivial_of_isSimpleOrder`: a representation with exactly two
  subrepresentations is nonzero.
-/

public section

namespace Subrepresentation

open Representation

variable {k G V : Type*} [Monoid G] [AddCommGroup V]

/-- A representation with exactly two subrepresentations is nonzero. -/
theorem nontrivial_of_isSimpleOrder {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
    (ρ : Representation A G W) [IsSimpleOrder (Subrepresentation ρ)] : Nontrivial W :=
  (Submodule.nontrivial_iff A).mp (toSubmodule_injective (ρ := ρ)).nontrivial

/-- **The quotient by a subrepresentation is simple exactly when the subrepresentation is maximal**,
that is, a coatom of the lattice of subrepresentations. The coefficients are a commutative ring.
Over a field, the left side is `Representation.IsIrreducible σ.quotient` by definition. -/
theorem isSimpleOrder_quotient_iff_isCoatom [CommRing k] [Module k V] {ρ : Representation k G V}
    {σ : Subrepresentation ρ} : IsSimpleOrder (Subrepresentation σ.quotient) ↔ IsCoatom σ := by
  -- `ρ.asModule` is the type `V` with another module structure, and `f` has the values of `σ.mkQ`.
  let f := IntertwiningMap.equivLinearMapAsModule _ _ σ.mkQ
  have hmk (v : V) : σ.mkQ v = 0 ↔ v ∈ σ := by
    rw [coe_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_toSubmodule]
  have hf : Function.Surjective f :=
    (IntertwiningMap.equivLinearMapAsModule_surjective_iff σ.mkQ).2 σ.mkQ_surjective
  have hker : LinearMap.ker f = σ.asSubmodule := by
    ext v
    rw [LinearMap.mem_ker, IntertwiningMap.equivLinearMapAsModule_apply]
    -- `ρ.asModuleEquiv` is the identity of `V`, and the zero of `σ.quotient.asModule` is the zero
    -- of the quotient.
    exact (hmk (ρ.asModuleEquiv v)).trans mem_asSubmodule_iff.symm
  rw [subrepresentationSubmoduleOrderIso.isSimpleOrder_iff, ← isSimpleModule_iff,
    ← (f.quotKerEquivOfSurjective hf).isSimpleModule_iff, isSimpleModule_iff_isCoatom, hker]
  exact subrepresentationSubmoduleOrderIso.isCoatom_iff σ

end Subrepresentation
