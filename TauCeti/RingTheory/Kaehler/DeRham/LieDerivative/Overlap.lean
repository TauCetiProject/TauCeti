/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# The two-open Čech–de Rham calculation

After restriction to the intersection, the Čech differential is the difference
of the two components. The involution supplies the sign in form degree.

On a double intersection, contraction by the difference of two local lifts corrects the
Lie derivative in the Čech–de Rham action. For this signed action see Katz–Oda (1968),
§3, Theorem 2 and Katz (1972), (3.4.1.5), as cited in §3.3 of the Gauss–Manin roadmap.
We check commutation with the total differential for this two-open specialization.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- On a double intersection the Lie derivatives corrected by contraction on the
second component commute with the signed total differential. The triple records
the two restricted forms and the overlap form, in that order. -/
theorem commute_deRhamLieDeriv_overlap {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k S] [Algebra R S] {P Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) :
    let E := ExteriorAlgebra S Ω[S⁄R]
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
    let d := extDeriv R S
    Function.Commute
      (fun z : E × E × E ↦ (d z.1, d z.2.1, d z.2.2 + σ (z.2.1 - z.1)))
      (fun z ↦ (P.deRhamLieDeriv hP z.1,
        Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hε) z.2.1,
        P.deRhamLieDeriv hP z.2.2 + I (σ z.2.1))) := by
  intro E σ I d
  rintro ⟨x, y, z⟩
  refine Prod.ext (extDeriv_deRhamLieDeriv _ _ _) (Prod.ext (extDeriv_deRhamLieDeriv _ _ _) ?_)
  have h := deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq hP hε (σ y)
  dsimp only [d, I, σ] at *
  rw [extDeriv_involute, map_neg, deRhamLieDeriv_involute, deRhamLieDeriv_involute] at h
  simp only [map_add, map_sub, extDeriv_deRhamLieDeriv, deRhamLieDeriv_involute]
  rw [sub_eq_iff_eq_add'.mp h]
  abel

end Derivation
