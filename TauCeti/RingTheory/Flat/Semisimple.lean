/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Flat modules over a commutative semisimple ring

The module structure supplies additive inverses, so the additive monoid need not
carry a separate additive group instance.
-/

public section

/-- Every module over a commutative semisimple ring is flat, including modules
given with only an additive commutative monoid structure. -/
theorem Module.Flat.of_isSemisimpleRing {R M : Type*} [CommRing R] [IsSemisimpleRing R]
    [AddCommMonoid M] [Module R M] : Module.Flat R M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  have : Module.Projective R M := Module.projective_of_isSemisimpleRing R M
  exact Module.Flat.of_projective
