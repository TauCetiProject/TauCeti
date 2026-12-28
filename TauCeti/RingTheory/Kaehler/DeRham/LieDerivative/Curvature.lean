/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# The commutator of corrected Lie derivatives on an overlap

On a double intersection, contraction by the difference of two local lifts corrects the
Lie derivative in the Čech–de Rham action. For this signed action see Katz–Oda (1968),
§3, Theorem 2 and Katz (1972), (3.4.1.5), as cited in §3.3 of the Gauss–Manin roadmap.
Here a double contraction gives the first-edge homotopy comparing the commutator of
two corrected actions with the action of the bracket.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- For pairs of lifts P,Q and U,V the bracket difference is [P,η] − [V,ε],
where ε = P − Q and η = U − V. On the first edge, the commutator differs
from contraction by this bracket difference by an explicit double contraction
homotopy. The sign is taken on the input form. -/
theorem deRhamLieDeriv_edge_commutator {k R S : Type*}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]
    {P Q U V : Derivation k S S} {ε η α β : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hU : ∀ r : R, KaehlerDifferential.D R S (U (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) (hη : ∀ s, U s - V s = η s)
    (hα : ∀ s, P (η s) - η (P s) = α s) (hβ : ∀ s, V (ε s) - ε (V s) = β s)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let I := fun δ : Derivation R S S ↦
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential
    let B := fun y ↦ I η (I ε (σ y))
    let d := extDeriv R S
    P.deRhamLieDeriv hP (I η (σ x)) +
        I ε (σ (V.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hU hη) x)) -
      (U.deRhamLieDeriv hU (I ε (σ x)) +
        I η (σ (Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hε) x))) =
      I α (σ x) - I β (σ x) - (d (B x) + B (d x)) := by
  intro σ I B d
  have ha := deRhamLieDeriv_contractLeft_sub_eq_of_sub_eq hP hα (σ x)
  have hb := deRhamLieDeriv_contractLeft_sub_eq_of_sub_eq
    (D_algebraMap_eq_zero_of_sub_eq hU hη) hβ (σ x)
  have he := congrArg (I η)
    (deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq hP hε (σ x))
  have hf := deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq
    hU hη (I ε (σ x))
  dsimp only [B, d, I, σ] at *
  rw [map_sub, map_add, extDeriv_involute, map_neg, map_neg] at he
  simp only [deRhamLieDeriv_involute] at ha hb he
  linear_combination (norm := abel) ha - hb + he - hf

end Derivation
