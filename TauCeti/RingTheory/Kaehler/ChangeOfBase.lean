/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Kähler differentials when changing the coefficient ring

Formal unramifiedness of an intermediate coefficient ring identifies the two modules
of differentials. This identification also applies after a formally étale pullback.
-/

public section

open scoped KaehlerDifferential

namespace KaehlerDifferential

variable (R S A : Type*) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- Passing through a formally unramified intermediate base leaves the module of
Kähler differentials unchanged. -/
theorem bijective_map_of_formallyUnramified [Algebra.FormallyUnramified R S] :
    Function.Bijective (map R S A A) := by
  refine ⟨?_, map_surjective R S A⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, hy⟩ := (exact_mapBaseChange_map R S A x).mp hx
  rw [← hy, Subsingleton.elim y 0, map_zero]

variable (B : Type*) [CommRing B] [Algebra A B] [Algebra R B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B]

omit [Algebra S A] [IsScalarTower R S A] in
/-- The comparison of differentials is bijective when the algebra map is formally
étale and the map of coefficient rings is formally unramified. -/
theorem bijective_liftBaseChange_map_of_formallyEtale
    [Algebra.FormallyUnramified R S] [Algebra.FormallyEtale A B] :
    Function.Bijective ((map R S A B).liftBaseChange B) := by
  have he : (map R S B B).comp (mapBaseChange R A B) =
      (map R S A B).liftBaseChange B :=
    TauCeti.kaehlerBaseChange_linearMap_ext fun a ↦ by simp
  rw [← he]
  refine (bijective_map_of_formallyUnramified R S B).comp ?_
  have hmap : (⇑(tensorKaehlerEquivOfFormallyEtale R A B)) = ⇑(mapBaseChange R A B) :=
    funext fun x ↦ tensorKaehlerEquivOfFormallyEtale_apply R A B x
  rw [← hmap]
  exact (tensorKaehlerEquivOfFormallyEtale R A B).bijective

end KaehlerDifferential
