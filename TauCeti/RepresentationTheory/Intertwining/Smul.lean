/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Rescaling an equivalence of representations by a unit

Scaling an equivariant map by a unit preserves equivariance and bijectivity.
This lets us match two choices of generator of an invariant line.
-/

public section

namespace Representation.Equiv

variable {R G V W : Type*} [CommSemiring R] [Monoid G]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W} (e : ρ.Equiv σ) (c : Rˣ)

/-- Multiply the values of an equivalence of representations by a unit. -/
noncomputable def smulOfUnit : ρ.Equiv σ :=
  -- Both the scaled intertwiner and the composite send v to c • e v.
  ((c : R) • e.toIntertwiningMap).ofBijective
    (e.toLinearEquiv.trans (LinearEquiv.smulOfUnit c)).bijective

@[simp]
theorem smulOfUnit_apply (v : V) : e.smulOfUnit c v = (c : R) • e v := by
  rfl

@[simp]
theorem smulOfUnit_toIntertwiningMap :
    (e.smulOfUnit c).toIntertwiningMap = (c : R) • e.toIntertwiningMap := by
  rfl

end Representation.Equiv
