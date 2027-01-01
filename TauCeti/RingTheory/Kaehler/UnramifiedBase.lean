/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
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

* `KaehlerDifferential.map_bijective_of_forall_D_algebraMap_eq_zero`: `Ω[A⁄R] → Ω[A⁄S]` is
  bijective when `d` over `R` vanishes on the image of `S`.
* `KaehlerDifferential.map_bijective_of_formallyUnramified_base`: this holds when `S/R` is formally
  unramified, and `KaehlerDifferential.equivOfFormallyUnramifiedBase` is the resulting equivalence.
* `KaehlerDifferential.liftBaseChange_map_bijective_of_formallyEtale`: the comparison
  remains bijective after a formally étale pullback.

## References

* The Stacks Project, Tag 00RS: the transitivity sequence for differentials.
-/

public section

noncomputable section

namespace KaehlerDifferential

section UnramifiedBase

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

variable [Algebra.FormallyUnramified R S]

/-- Enlarging the base through a formally unramified algebra makes the canonical map
on Kähler differentials bijective. -/
theorem map_bijective_of_formallyUnramified_base :
    Function.Bijective (map R S A A) := by
  refine map_bijective_of_forall_D_algebraMap_eq_zero R S A fun s ↦ ?_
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

end UnramifiedBase

variable (R S A B : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra A B] [Algebra R B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B]

/-- If `S/R` is formally unramified and `B/A` is formally étale, the canonical map
`B ⊗[A] Ω[A⁄R] → Ω[B⁄S]` is bijective for the compatible scalar towers through
`A` and `S`. -/
theorem liftBaseChange_map_bijective_of_formallyEtale
    [Algebra.FormallyUnramified R S] [Algebra.FormallyEtale A B] :
    Function.Bijective ((map R S A B).liftBaseChange B) := by
  have he : (map R S B B).comp (mapBaseChange R A B) =
      (map R S A B).liftBaseChange B :=
    TauCeti.kaehlerBaseChange_linearMap_ext fun a ↦ by simp
  rw [← he]
  refine (map_bijective_of_formallyUnramified_base R S B).comp ?_
  rw [TauCeti.mapBaseChange_eq_liftBaseChange]
  exact isBaseChange_of_formallyEtale R A B

end KaehlerDifferential
