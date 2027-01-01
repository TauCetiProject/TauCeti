/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining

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
theorem smulOfUnit_toIntertwiningMap :
    (e.smulOfUnit c).toIntertwiningMap = (c : R) • e.toIntertwiningMap :=
  IntertwiningMap.toIntertwiningMap_ofBijective ((c : R) • e.toIntertwiningMap)
    (e.toLinearEquiv.trans (LinearEquiv.smulOfUnit c)).bijective

@[simp]
theorem smulOfUnit_apply (v : V) : e.smulOfUnit c v = (c : R) • e v := by
  rw [← coe_toIntertwiningMap, smulOfUnit_toIntertwiningMap, IntertwiningMap.smul_apply,
    coe_toIntertwiningMap]

/-- Scaling by the identity leaves an equivalence unchanged. -/
@[simp]
theorem smulOfUnit_one : e.smulOfUnit 1 = e := by
  ext
  simp

/-- Inversion replaces the unit scaling an equivalence by its inverse. -/
@[simp]
theorem smulOfUnit_symm : (e.smulOfUnit c).symm = e.symm.smulOfUnit c⁻¹ := by
  ext w
  apply (e.smulOfUnit c).injective
  refine ((e.smulOfUnit c).apply_symm_apply w).trans ?_
  simp [smul_smul]

/-- Composing two scaled equivalences multiplies their scaling factors. -/
@[simp]
theorem smulOfUnit_trans {U : Type*} [AddCommMonoid U] [Module R U]
    {τ : Representation R G U} (f : σ.Equiv τ) (d : Rˣ) :
    (e.smulOfUnit c).trans (f.smulOfUnit d) = (e.trans f).smulOfUnit (c * d) := by
  ext x
  simp [smul_smul]

end Representation.Equiv
