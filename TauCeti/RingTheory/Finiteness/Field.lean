/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Fields that are finite over a subring

A field `K` that is finitely generated as a module over a subring `R` is integral over `R`, so `R`
is a field too (`isField_of_isIntegral_of_isField`). Contrapositively, a field is never a finitely
generated module over a subring that is not a field; for instance `ℚ` is not a finitely generated
abelian group.

## Main results

* `TauCeti.not_moduleFinite_of_not_isField`: a field is not a finite module over a subring that is
  not a field.
-/

public section

namespace TauCeti

/-- A field `K` is not a finitely generated module over a subring `R` that is not a field: it
would be integral over `R`, which would make `R` a field. For instance, `ℚ` is not a finitely
generated abelian group. -/
theorem not_moduleFinite_of_not_isField {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [FaithfulSMul R K] (hR : ¬ IsField R) : ¬ Module.Finite R K := fun _ ↦
  hR (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective R K) (Field.toIsField K))

end TauCeti
