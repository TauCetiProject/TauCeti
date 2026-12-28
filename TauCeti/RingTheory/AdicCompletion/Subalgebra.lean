/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Adic separatedness of subalgebras

Separatedness for the filtration by powers of a coefficient ideal passes to subalgebras,
in particular to the centre of a possibly noncommutative algebra.
-/

public section

/-- Every subalgebra of an adically separated algebra is adically separated. -/
instance Subalgebra.isHausdorff {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    (I : Ideal A) [IsHausdorff I B] (S : Subalgebra A B) : IsHausdorff I S :=
  Submodule.isHausdorff I S.toSubmodule
