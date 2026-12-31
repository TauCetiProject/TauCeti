/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.MonoidAlgebra.Center
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# The block decomposition over a domain

For a finite monoid `G`, `1` is a sum of orthogonal block idempotents of `R[G]` when `R` is Artinian
(`TauCeti.exists_completeOrthogonalIdempotents_isBlockIdempotent`). This file proves the same when
`R` is a domain, for instance the ring of integers of a `p`-adic field, by embedding the centre of
`R[G]` in that of `K[G]`, for `K` the fraction field of `R`.

## Main results

* `TauCeti.exists_completeOrthogonalIdempotents_isBlockIdempotent_of_isDomain`: the block
  decomposition of `R[G]` for a domain `R`.
-/

public section

open MonoidAlgebra

namespace TauCeti

/-- **The block decomposition over a domain**: for a finite monoid `G` and a domain `R`, `1` is a
sum of finitely many orthogonal block idempotents of `R[G]`. -/
theorem exists_completeOrthogonalIdempotents_isBlockIdempotent_of_isDomain (R G : Type*)
    [CommRing R] [IsDomain R] [Monoid G] [Finite G] :
    ∃ (n : ℕ) (b : Fin n → Subalgebra.center R (MonoidAlgebra R G)),
      CompleteOrthogonalIdempotents b ∧ ∀ i, IsBlockIdempotent (b i) :=
  exists_completeOrthogonalIdempotents_isPrimitiveIdempotent_of_injective
    (C := Subalgebra.center (FractionRing R) (MonoidAlgebra (FractionRing R) G))
    (centerMapRingHom_injective G (IsFractionRing.injective R (FractionRing R)))

end TauCeti
