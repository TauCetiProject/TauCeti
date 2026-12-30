/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# The overlap term for iterated Lie derivatives

The sum in Katz (1972), Lemma 3.4.2, before the totalization sign, is a homotopy
between the powers of the Lie derivatives on an overlap. No commutation of the two
lifts is needed.
-/

public section

open scoped KaehlerDifferential
open TauCeti.KaehlerDeRham CliffordAlgebra

namespace Derivation

/-- The antidiagonal sum of contractions intertwines the iterated actions up to homotopy. -/
theorem iterate_deRhamLieDeriv_sub_iterate {k R S : Type*}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]
    (P : Derivation k S S) {Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) (n : ℕ) (x : ExteriorAlgebra S Ω[S⁄R]) :
    let L := P.deRhamLieDeriv hP
    let K := Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hε)
    let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
    let H := fun (m : ℕ) y ↦ ∑ p ∈ Finset.antidiagonal m, L^[p.1] (I (K^[p.2] y))
    L^[n + 1] x - K^[n + 1] x = extDeriv R S (H n x) + H n (extDeriv R S x) := by
  intro L K I H
  have step (m : ℕ) (y) : H (m + 1) y = I (K^[m + 1] y) + L (H m y) := by
    simp only [H, Finset.Nat.sum_antidiagonal_succ, Function.iterate_zero_apply,
      Function.iterate_succ_apply', map_sum]
  have comm : Function.Commute (extDeriv R S) K := extDeriv_deRhamLieDeriv Q _
  have hom (y) : L y - K y = extDeriv R S (I y) + I (extDeriv R S y) :=
    deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq hP hε y
  induction n with
  | zero => simpa [H] using hom x
  | succ n ih =>
    rw [step, step, map_add, extDeriv_deRhamLieDeriv, ← comm.iterate_right (n + 1) x,
      Function.iterate_succ_apply' L, Function.iterate_succ_apply' K]
    have h := congrArg L ih
    rw [map_sub, map_add] at h
    linear_combination (norm := abel) h + hom (K^[n + 1] x)

/-- Every iterate of `deRhamLieDeriv` commutes with `extDeriv`. -/
theorem extDeriv_iterate_deRhamLieDeriv {k R S : Type*}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]
    (P : Derivation k S S)
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (n : ℕ) (x : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S ((P.deRhamLieDeriv hP)^[n] x) =
      (P.deRhamLieDeriv hP)^[n] (extDeriv R S x) :=
  Function.Commute.iterate_right (extDeriv_deRhamLieDeriv P hP) n x

/-- On a closed form (`extDeriv R S x = 0`), the difference of iterated Lie derivatives along two
lifts differing by a relative derivation is exact. -/
theorem iterate_deRhamLieDeriv_sub_iterate_of_extDeriv_eq_zero {k R S : Type*}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]
    (P : Derivation k S S) {Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) (n : ℕ) {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : extDeriv R S x = 0) :
    let L := P.deRhamLieDeriv hP
    let K := Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hε)
    let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
    L^[n + 1] x - K^[n + 1] x =
      extDeriv R S (∑ p ∈ Finset.antidiagonal n, L^[p.1] (I (K^[p.2] x))) := by
  have h := iterate_deRhamLieDeriv_sub_iterate P hP hε n x
  simpa [hx] using h

end Derivation
