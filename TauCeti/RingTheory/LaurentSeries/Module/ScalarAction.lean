/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent series as continuous endomorphisms of module-valued Laurent series

Let `V` be a module over a commutative ring `R`. Multiplication by a Laurent series is a continuous
`R`-linear endomorphism of `V((t)) = HahnModule ℤ R V`, for the topology in which the lattices form
a basis of neighbourhoods of zero. This gives a ring homomorphism from `R((t))` to the continuous
endomorphisms of `V((t))`, and the monomials `tⁿ` act by topological automorphisms.

## Main definitions

* `HahnModule.smulCLM R V`: the action of `R((t))` on `V((t))` by continuous endomorphisms.

## Main results

* `HahnModule.isUnit_smulCLM_single`: the monomials `tⁿ` act by topological automorphisms.
-/

public section

open scoped LaurentSeries

namespace HahnModule

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- The action of Laurent series on `V((t)) = HahnModule ℤ R V` by continuous endomorphisms. -/
noncomputable def smulCLM : R⸨X⸩ →+* (HahnModule ℤ R V →L[R] HahnModule ℤ R V) :=
  letI : IsScalarTower R⸨X⸩ (HahnModule ℤ R V →L[R] HahnModule ℤ R V)
    (HahnModule ℤ R V →L[R] HahnModule ℤ R V) := ⟨fun _ _ _ ↦ rfl⟩
  RingHom.smulOneHom

variable {R V}

@[simp]
theorem smulCLM_apply (f : R⸨X⸩) (g : HahnModule ℤ R V) : smulCLM R V f g = f • g :=
  (rfl)

/-- Multiplication by `tⁿ` on `V((t))` is a topological automorphism, for every integer `n`. -/
theorem isUnit_smulCLM_single (n : ℤ) : IsUnit (smulCLM R V (HahnSeries.single n 1)) := by
  rw [← TauCeti.LaurentSeries.val_unitX_zpow]
  exact (Units.isUnit _).map _

/-- Multiplication by `tⁿ` on `V((t))` is bijective, for every integer `n`. -/
theorem bijective_smulCLM_single (n : ℤ) :
    Function.Bijective (smulCLM R V (HahnSeries.single n 1)) :=
  (ContinuousLinearEquiv.unitsEquiv R _ (isUnit_smulCLM_single n).unit).bijective

end HahnModule
