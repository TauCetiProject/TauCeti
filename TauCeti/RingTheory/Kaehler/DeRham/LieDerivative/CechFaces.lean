/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# The mixed Čech–de Rham identity in every column

`Derivation.deRhamLieDeriv_sum_faces` verifies the component raising Čech degree by one
in the commutation of the corrected Lie action with the total differential. The face
values have already been restricted to the common intersection.

The signed correction is the second term of Katz (1972), p. 45, (3.4.1.5).
For the Katz–Oda construction see Katz–Oda (1968), §3, Theorem 2, as cited in
the GaussManinAndKatzPCurvature roadmap, §3.3.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- On a common intersection the zeroth face uses Q and all other faces use P.
For arbitrary restricted face values the discrepancy of the alternating sum
is exactly cancelled by the two vertical contributions of the signed contraction. -/
theorem deRhamLieDeriv_sum_faces {k R S : Type*}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]
    {P Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) {n : ℕ} (x : Fin (n + 1) → ExteriorAlgebra S Ω[S⁄R]) :
    let L := P.deRhamLieDeriv hP
    let K := Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hε)
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
    let d := extDeriv R S
    d (I (σ (x 0))) + σ (∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • (if j = 0 then K else L) (x j)) =
      L (σ (∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • x j)) + I (σ (d (x 0))) := by
  intro L K σ I d
  have h := deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq
    hP hε (σ (x 0))
  dsimp only [L, K, σ, I, d] at *
  rw [extDeriv_involute, map_neg, deRhamLieDeriv_involute, deRhamLieDeriv_involute] at h
  simp only [Fin.sum_univ_succ (n := n), ite_true, Fin.succ_ne_zero, ite_false, Fin.val_zero,
    pow_zero, one_smul, map_add, map_sum, map_zsmul, deRhamLieDeriv_involute]
  rw [sub_eq_iff_eq_add'.mp h]
  abel

end Derivation
