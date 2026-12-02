/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GenericDepressed.Tschirnhaus
public import TauCeti.RingTheory.Polynomial.Resultant.GenericDepressed.Basic

import TauCeti.RingTheory.Polynomial.Resultant.RootCoordinates

/-!
# Tschirnhaus invariance of the generic discriminant

When `(m : R)` is invertible, `TauCeti.tschirnhausAlgEquiv` (defined in
`TauCeti.RingTheory.Polynomial.GenericDepressed.Tschirnhaus`) translates the universal monic
polynomial `Polynomial.freeMonic R m` to the shifted generic depressed polynomial
`((TauCeti.genericDepressed R m).map C).comp (X + C X)`. Since translating a monic polynomial by a
constant preserves its discriminant, `TauCeti.tschirnhausAlgEquiv` identifies
`(Polynomial.freeMonic R m).discr` with `Polynomial.C (TauCeti.depressedDiscr R m)`.

## Main results

* `TauCeti.tschirnhausAlgEquiv_discr_freeMonic`,
  `TauCeti.tschirnhausAlgEquiv_symm_C_depressedDiscr`: forward and inverse transport rules for
  the generic discriminants under `TauCeti.tschirnhausAlgEquiv`.
-/

public section

open Polynomial

namespace TauCeti

/-- **Tschirnhaus invariance of the universal discriminant.** When `(m : R)` is invertible,
`TauCeti.tschirnhausAlgEquiv` carries `(Polynomial.freeMonic R m).discr` to the constant
polynomial `Polynomial.C (depressedDiscr R m)`. -/
@[simp]
theorem tschirnhausAlgEquiv_discr_freeMonic {R : Type*} [CommRing R] {m : ℕ}
    (hmu : IsUnit (m : R)) :
    tschirnhausAlgEquiv hmu (freeMonic R m).discr = Polynomial.C (depressedDiscr R m) := by
  have h := congrArg Polynomial.discr (map_tschirnhausAlgEquiv_freeMonic hmu)
  rw [(monic_freeMonic R m).discr_map, discr_comp_X_add_C,
    (monic_genericDepressed (R := R) (m := m)).discr_map, discr_genericDepressed] at h
  simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv] using h

/-- The inverse of `TauCeti.tschirnhausAlgEquiv` carries `Polynomial.C (depressedDiscr R m)` back
to `(Polynomial.freeMonic R m).discr`. -/
@[simp]
theorem tschirnhausAlgEquiv_symm_C_depressedDiscr {R : Type*} [CommRing R] {m : ℕ}
    (hmu : IsUnit (m : R)) :
    (tschirnhausAlgEquiv hmu).symm (Polynomial.C (depressedDiscr R m)) =
      (freeMonic R m).discr :=
  (tschirnhausAlgEquiv hmu).symm_apply_eq.mpr (tschirnhausAlgEquiv_discr_freeMonic hmu).symm

end TauCeti
