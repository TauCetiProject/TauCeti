/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Irreducible quotients of a representation

The quotient of a representation by a subrepresentation `σ` is irreducible exactly when `σ` is
maximal, that is, a coatom of the lattice of subrepresentations. This is the counterpart for
quotients of `Representation.isIrreducible_toRepresentation_of_isAtom`, and the analogue for
representations of Mathlib's `isSimpleModule_iff_isCoatom`.

## Main results

* `Subrepresentation.isSimpleOrder_quotient_iff_isCoatom`: over any ring, `σ.quotient` has exactly
  two subrepresentations if and only if `σ` is a coatom. Over a field, the left side is
  `Representation.IsIrreducible σ.quotient` by definition.
-/

public section

namespace Subrepresentation

variable {k G V : Type*} [Monoid G] [AddCommGroup V]

/-- **The quotient by a subrepresentation is simple exactly when the subrepresentation is maximal**,
that is, a coatom of the lattice of subrepresentations. The coefficients are an arbitrary ring. Over
a field, the left side is `Representation.IsIrreducible σ.quotient` by definition. -/
theorem isSimpleOrder_quotient_iff_isCoatom [Ring k] [Module k V] {ρ : Representation k G V}
    {σ : Subrepresentation ρ} : IsSimpleOrder (Subrepresentation σ.quotient) ↔ IsCoatom σ :=
  σ.comapMkQOrderIso.isSimpleOrder_iff.trans Set.isSimpleOrder_Ici_iff_isCoatom

end Subrepresentation
