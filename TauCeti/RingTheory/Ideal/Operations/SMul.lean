/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Localization.Submodule
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Elements of ideal multiples of submodules

Let `L` be a submodule of a module over a ring `A` and `I` an ideal of `A`. This file relates the
submodule `I • L`
* to the action of the elements that come from `I` in an `A`-algebra `K`, for example the fraction
  field of `A`;
* to units of `A`, when `L` is cyclic and `I` is in the Jacobson radical.

The behaviour of `I • L` under linear maps is in `TauCeti.RingTheory.Ideal.Operations.LinearMap`.

## Main results

* `TauCeti.Submodule.smul_mem_smul_of_mem_coeSubmodule`: if a `K`-module contains `L` as an
  `A`-submodule, then the image of `I` in `K` carries `L` into `I • L`.
* `TauCeti.Submodule.exists_units_smul_eq_of_sub_mem_smul_span_singleton`: if `I` is in the Jacobson
  radical, a vector congruent to `x` modulo `I • span {x}` is a unit multiple of `x`.
-/

public section

namespace TauCeti.Submodule

/-- If `a` is the image in the algebra `K` of an element of `I`, then `a • x ∈ I • L` for
`x ∈ L`. -/
theorem smul_mem_smul_of_mem_coeSubmodule {A K M : Type*} [CommSemiring A] [CommSemiring K]
    [Algebra A K] [AddCommMonoid M] [Module K M] [Module A M] [IsScalarTower A K M]
    {I : Ideal A} {L : Submodule A M} {a : K} (ha : a ∈ IsLocalization.coeSubmodule K I)
    {x : M} (hx : x ∈ L) : a • x ∈ I • L := by
  obtain ⟨b, hb, rfl⟩ := (IsLocalization.mem_coeSubmodule K I).1 ha
  rw [algebraMap_smul]
  exact Submodule.smul_mem_smul hb hx

/-- If the left ideal `I` is contained in the Jacobson radical, then a vector congruent to `x`
modulo `I • span {x}` is a unit multiple of `x`. -/
theorem exists_units_smul_eq_of_sub_mem_smul_span_singleton {A M : Type*} [Ring A]
    [AddCommGroup M] [Module A M] {I : Ideal A} (hI : I ≤ Ring.jacobson A) {x y : M}
    (h : y - x ∈ I • Submodule.span A {x}) : ∃ u : Aˣ, y = u • x := by
  obtain ⟨a, ha, h⟩ := Submodule.mem_smul_span_singleton.1 (Submodule.smul_mono_left hI h)
  have hu : IsUnit (a + 1) := by
    simpa [add_comm] using Ring.isUnit_one_sub_of_mem_jacobson (neg_mem ha)
  refine ⟨hu.unit, ?_⟩
  rw [Units.smul_def, IsUnit.unit_spec, add_smul, one_smul, h, sub_add_cancel]

end TauCeti.Submodule
