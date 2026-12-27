/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended
public import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Symbols of the ordinary and extended Rees algebras

`Ideal.toAssociatedGraded_toExtendedRees` shows that restricting the extended symbol map along
`Ideal.toExtendedRees` gives `reesAlgebra.toAssociatedGraded`. Thus the ordinary Rees description
of `gr_I R` agrees with the special fibre at `t⁻¹ = 0` of the extended Rees algebra.

The inclusion used here is defined in `TauCeti.RingTheory.ReesAlgebra.Extended` and adapted
from `reesToExtended` in Paul-Lez/GromovWitten,
[Cones/DeformationSpace.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Cones/DeformationSpace.lean)
(Apache-2.0).
-/

public section
open LaurentPolynomial

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Taking the symbol after inclusion agrees with the ordinary Rees symbol. -/
@[simp]
theorem toAssociatedGraded_toExtendedRees (p : reesAlgebra I) :
    Ideal.extendedReesAlgebra.toAssociatedGraded I (toExtendedRees I p) =
      reesAlgebra.toAssociatedGraded I p := by
  apply DirectSum.ext_iff.mpr
  intro n
  rw [Ideal.extendedReesAlgebra.toAssociatedGraded_apply,
    reesAlgebra.toAssociatedGraded_apply]
  congr 1
  apply Subtype.ext
  simp only [coe_toExtendedRees, LaurentPolynomial.coeff_toLaurent_natCast]

end Ideal
