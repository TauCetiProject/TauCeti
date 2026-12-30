/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.ULift
public import TauCeti.RingTheory.Prismatic.Rigidity

/-!
# The universe lift of a prism

A prism `(T, L)` in one universe gives the prism `(ULift T, L (ULift T))` in a larger one. This
allows a mapping property that is known for prisms in a large universe to be used for prisms in a
smaller one.

## Main definitions

* `TauCeti.Prism.ulift`: the universe lift of a prism.
-/

public section

universe w

namespace TauCeti.Prism

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]

/-- The universe lift of a prism `(T, L)`: the prism on `ULift T` whose ideal is the extension
of `L`. -/
def ulift (R : Prism p T) : Prism p (ULift.{w} T) :=
  R.baseChange isDeltaMap_algebraMap_uLift
    ((isDerivedComplete_span_natCast_sup_map_iff p).2
      (R.isDerivedComplete.of_linearEquiv ULift.moduleEquiv.symm))
    fun _ hb ↦ ULift.ext <|
      R.eq_zero_of_forall_mul_eq_zero R (isDeltaMap_id p T) (Ideal.map_id _).le fun a ha ↦
        congrArg ULift.down (hb a ha)

/-- The ideal of the universe lift of `(T, L)` is the extension of `L`. -/
@[simp]
theorem ulift_ideal (R : Prism p T) :
    (ulift.{w} R).ideal = R.ideal.map (algebraMap T (ULift.{w} T)) :=
  R.baseChange_ideal _ _ _

end TauCeti.Prism
