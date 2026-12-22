/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic

/-!
# Kähler differentials over a formally unramified base

For a scalar tower `R → S → A`, the map `Ω[A⁄R] → Ω[A⁄S]` is bijective when the universal
derivation of `A` over `R` vanishes on `S`, in particular when `S/R` is formally unramified.
Thus differentials, and their Fitting ideals, do not depend on which of these two base rings
is used. In particular this applies to changing affine
base charts along an open immersion.

## References

* The Stacks Project, Tag 00RS: the transitivity sequence for differentials.
-/

public section

noncomputable section

namespace KaehlerDifferential

variable (R S A : Type*) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- Enlarging the base leaves the differential module unchanged if elements of the larger
base already have zero differential in the target algebra. -/
theorem map_bijective_of_forall_D_eq_zero (h : ∀ s : S, D R A (algebraMap S A s) = 0) :
    Function.Bijective (map R S A A) := by
  have hz : KaehlerDifferential.map R R S A = 0 := by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← span_range_derivation R S, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr ((map_D R R S A x).trans (h x))
  refine ⟨?_, map_surjective R S A⟩
  rw [← LinearMap.ker_eq_bot, ← range_mapBaseChange, LinearMap.range_eq_bot]
  ext x
  simp [mapBaseChange_tmul, hz]

variable [Algebra.FormallyUnramified R S]

/-- Enlarging the base through a formally unramified algebra makes the canonical map
on Kähler differentials bijective. -/
theorem map_bijective_of_formallyUnramified_base :
    Function.Bijective (map R S A A) := by
  apply map_bijective_of_forall_D_eq_zero
  intro s
  rw [← map_D R R S A, Subsingleton.elim (D R S s) 0, map_zero]

/-- The canonical identification `Ω[A⁄R] ≃ₗ[A] Ω[A⁄S]` when `S/R` is formally
unramified. -/
def equivOfFormallyUnramifiedBase : Ω[A⁄R] ≃ₗ[A] Ω[A⁄S] :=
  LinearEquiv.ofBijective (map R S A A)
    (map_bijective_of_formallyUnramified_base R S A)

/-- The base comparison is the canonical map on Kähler differentials. -/
@[simp]
theorem equivOfFormallyUnramifiedBase_apply (x : Ω[A⁄R]) :
    equivOfFormallyUnramifiedBase R S A x = map R S A A x :=
  (rfl)

/-- The inverse base comparison preserves the differential of a function. -/
@[simp]
theorem equivOfFormallyUnramifiedBase_symm_D (a : A) :
    (equivOfFormallyUnramifiedBase R S A).symm (D S A a) = D R A a := by
  rw [LinearEquiv.symm_apply_eq]
  simp

end KaehlerDifferential
