/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Algebraically independent families in finite-type algebras

An algebraically independent family in a finite-type algebra over an integral domain is finite.
-/

public section

/-- An algebraically independent family in a finite-type algebra over an integral domain has
finite index type. The algebra itself need not be a domain. -/
theorem AlgebraicIndependent.finite_of_finiteType {R A ι : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] {x : ι → A}
    (hx : AlgebraicIndependent R x) : Finite ι := by
  refine Cardinal.lt_aleph0_iff_finite.1 <| Cardinal.lift_lt_aleph0.1 <|
    hx.lift_cardinalMk_le_trdeg.trans_lt <| Cardinal.lift_lt_aleph0.2 ?_
  exact trdeg_lt_aleph0_of_finiteType
