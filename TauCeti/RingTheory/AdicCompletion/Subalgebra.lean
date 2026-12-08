/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Adic separatedness of subalgebras

Adic separatedness over the coefficient ring passes to a subalgebra by its injective
linear inclusion. The ambient algebra may be noncommutative.
-/

public section

variable {A B : Type*} [CommRing A] [Ring B] [Algebra A B] (I : Ideal A)

/-- A subalgebra of an `I`-adically separated algebra is `I`-adically separated over the same
coefficient ring. -/
instance Subalgebra.isHausdorff [IsHausdorff I B] (S : Subalgebra A B) :
    IsHausdorff I S :=
  .of_injective I S.val.toLinearMap Subtype.val_injective
