/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Kähler differentials over a formally unramified base

For a scalar tower `R → S → A`, formal unramifiedness of `S/R` identifies
`Ω[A⁄R]` with `Ω[A⁄S]`. Thus differentials, and their Fitting ideals, do not depend on
which of these two base rings is used. In particular this applies to changing affine
base charts along an open immersion. More generally the differentials do not change as soon as the
image of `S` in `A` consists of elements with `da = 0` in `Ω[A⁄R]`. For a field `A` of
characteristic `p` this allows every base ring whose image lies in `A ^ p`.

## Main results

* `KaehlerDifferential.map_bijective_of_forall_D_algebraMap_eq_zero` and
  `KaehlerDifferential.equivOfForallDAlgebraMapEqZero`: `Ω[A⁄R] ≃ₗ[A] Ω[A⁄S]` when `d` over `R`
  vanishes on the image of `S`.
* `KaehlerDifferential.map_bijective_of_formallyUnramified_base`: this holds when `S/R` is formally
  unramified, and `KaehlerDifferential.equivOfFormallyUnramifiedBase` is the resulting equivalence.

## References

* The Stacks Project, Tag 00RS: the transitivity sequence for differentials.
-/

public section

noncomputable section

namespace KaehlerDifferential

variable (R S A : Type*) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- Enlarging the base from `R` to `S` does not change the Kähler differentials of `A` when the
image of `S` in `A` consists of constants, that is of elements with `da = 0` in `Ω[A⁄R]`. -/
theorem map_bijective_of_forall_D_algebraMap_eq_zero (h : ∀ s : S, D R A (algebraMap S A s) = 0) :
    Function.Bijective (map R S A A) := by
  have h0 : mapBaseChange R S A = 0 :=
    TauCeti.kaehlerBaseChange_linearMap_ext fun s ↦ by simp [h]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, map_surjective R S A⟩
  obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map R S A x).1 hx
  rw [h0, LinearMap.zero_apply]

/-- The canonical identification `Ω[A⁄R] ≃ₗ[A] Ω[A⁄S]` when `D R A` vanishes on the image of
`S`. -/
def equivOfForallDAlgebraMapEqZero (h : ∀ s : S, D R A (algebraMap S A s) = 0) :
    Ω[A⁄R] ≃ₗ[A] Ω[A⁄S] :=
  LinearEquiv.ofBijective (map R S A A)
    (map_bijective_of_forall_D_algebraMap_eq_zero R S A h)

/-- `equivOfForallDAlgebraMapEqZero` is the canonical map `KaehlerDifferential.map R S A A`. -/
@[simp]
theorem equivOfForallDAlgebraMapEqZero_apply (h : ∀ s : S, D R A (algebraMap S A s) = 0)
    (x : Ω[A⁄R]) :
    equivOfForallDAlgebraMapEqZero R S A h x = map R S A A x := by
  simp only [equivOfForallDAlgebraMapEqZero, LinearEquiv.ofBijective_apply]

/-- The inverse of `equivOfForallDAlgebraMapEqZero` preserves the differential of a function. -/
@[simp]
theorem equivOfForallDAlgebraMapEqZero_symm_D (h : ∀ s : S, D R A (algebraMap S A s) = 0)
    (a : A) :
    (equivOfForallDAlgebraMapEqZero R S A h).symm (D S A a) = D R A a := by
  rw [LinearEquiv.symm_apply_eq]
  simp

variable [Algebra.FormallyUnramified R S]

private theorem D_algebraMap_eq_zero_of_formallyUnramified (s : S) :
    D R A (algebraMap S A s) = 0 := by
  rw [← map_D R R S A, Subsingleton.elim (D R S s) 0, map_zero]

/-- Enlarging the base through a formally unramified algebra makes the canonical map
on Kähler differentials bijective. -/
theorem map_bijective_of_formallyUnramified_base :
    Function.Bijective (map R S A A) :=
  map_bijective_of_forall_D_algebraMap_eq_zero R S A
    (D_algebraMap_eq_zero_of_formallyUnramified R S A)

/-- The canonical identification `Ω[A⁄R] ≃ₗ[A] Ω[A⁄S]` when `S/R` is formally
unramified. -/
def equivOfFormallyUnramifiedBase : Ω[A⁄R] ≃ₗ[A] Ω[A⁄S] :=
  equivOfForallDAlgebraMapEqZero R S A
    (D_algebraMap_eq_zero_of_formallyUnramified R S A)

/-- The base comparison is the canonical map on Kähler differentials. -/
@[simp]
theorem equivOfFormallyUnramifiedBase_apply (x : Ω[A⁄R]) :
    equivOfFormallyUnramifiedBase R S A x = map R S A A x :=
  equivOfForallDAlgebraMapEqZero_apply R S A _ x

/-- The inverse base comparison preserves the differential of a function. -/
@[simp]
theorem equivOfFormallyUnramifiedBase_symm_D (a : A) :
    (equivOfFormallyUnramifiedBase R S A).symm (D S A a) = D R A a :=
  equivOfForallDAlgebraMapEqZero_symm_D R S A _ a

end KaehlerDifferential
