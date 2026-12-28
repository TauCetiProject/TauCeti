/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# A cup product homotopy on a Čech intersection

On a double intersection, contraction by the difference of two local lifts corrects the
Lie derivative in the Čech–de Rham action. For this signed action see Katz–Oda (1968),
§3, Theorem 2 and Katz (1972), (3.4.1.5), as cited in §3.3 of the Gauss–Manin roadmap.
Here a bilinear homotopy witnesses the cup product Leibniz rule on the edge.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- The Leibniz defect of the corrected action on the edge of a two-open cup
product is null-homotopic. Here x₀,x₁ are the first factor on the two opens,
y is the second factor on the second open, and u,v are the edge components.
The corrected action `T` specializes Katz (1972), (3.4.1.5). The bilinear map `H`
is the homotopy constructed here. The minus in the last term accounts for the Čech degree of u. -/
theorem deRhamLieDeriv_cup_homotopy {k R S : Type*}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]
    {P Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) (x₀ x₁ y u v : ExteriorAlgebra S Ω[S⁄R]) :
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
    let d := extDeriv R S
    let L := P.deRhamLieDeriv hP
    let K := Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hε)
    let T := fun a b ↦ L b + I (σ a)
    let cup := fun a b c e ↦ a * e + c * σ b
    let H := fun c b ↦ σ c * I (σ b)
    T (x₁ * y) (cup x₀ y u v) -
        (cup (L x₀) y (T x₁ u) v + cup x₀ (K y) u (T y v)) =
      d (H u y) + H (d u + σ (x₁ - x₀)) y - H (σ u) (d y) := by
  intro σ I d L K T cup H
  have h := congrArg (u * ·)
    (deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq hP hε (σ y))
  dsimp only [T, cup, H, L, K, σ, I, d] at *
  simp only [map_add, map_sub, map_mul, contractLeft_mul, involute_involute,
    deRhamLieDeriv_mul, deRhamLieDeriv_involute, extDeriv_mul, extDeriv_involute,
    map_neg, neg_mul, mul_neg, add_mul, sub_mul, mul_add, mul_sub] at h ⊢
  linear_combination (norm := abel) h

end Derivation
