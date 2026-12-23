/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.RingTheory.Etale.Basic

/-!
# Universe-transfer instances for étale algebras

Étaleness is preserved under universe lifting (`ULift`) and universe shrinking (`Shrink`), since
both are `R`-algebra equivalences.

## Main declarations

* `Algebra.Etale.ulift`: if `A` is étale over `R`, then `ULift.{w} A` is étale over `R`.
* `Algebra.Etale.shrink`: if `A` is étale over `R` and `w`-small, then `Shrink.{w} A` is étale
  over `R`.
-/

public section

universe u v w

namespace Algebra.Etale

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- Lifting the universe of an étale `R`-algebra preserves étaleness. -/
instance ulift [Algebra.Etale R A] : Algebra.Etale R (ULift.{w} A) :=
  .of_equiv ULift.algEquiv.symm

/-- Shrinking an étale `R`-algebra to a smaller universe preserves étaleness. -/
instance shrink [Algebra.Etale R A] [Small.{w} A] : Algebra.Etale R (Shrink.{w} A) :=
  .of_equiv (Shrink.algEquiv.{w} R A).symm

end Algebra.Etale
