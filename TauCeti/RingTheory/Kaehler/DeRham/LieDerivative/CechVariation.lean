/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Changing Čech lifts in arbitrary degree

`Derivation.deRhamLieDeriv_variation_faces` computes the contribution of one simplex
to the change-of-lifts homotopy on the Čech–de Rham total complex. The simplex and
face values already lie in a common exterior algebra. This is the local calculation
for independence of the chosen lifts up to homotopy.

The signed correction is the second term of Katz (1972), p. 45, (3.4.1.5).
For the Katz–Oda construction see Katz–Oda (1968), §3, Theorem 2, as cited in
the GaussManinAndKatzPCurvature roadmap, §3.3.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- A vertical change α at the first vertex and β at the next changes the
edge field by α − β. The total homotopy at this simplex uses contraction by
α on z and on every face except the zeroth, where it uses β. -/
theorem deRhamLieDeriv_variation_faces {k R S : Type*}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]
    {P Q : Derivation k S S} {α : Derivation R S S} (β : Derivation R S S)
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hα : ∀ s, P s - Q s = α s) {n : ℕ}
    (x : Fin (n + 1) → ExteriorAlgebra S Ω[S⁄R]) (z : ExteriorAlgebra S Ω[S⁄R]) :
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let I := fun δ : Derivation R S S ↦
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential
    let d := extDeriv R S
    P.deRhamLieDeriv hP z - Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hα) z +
        I (α - β) (σ (x 0)) =
      d (I α z) +
        σ (∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • I (if j = 0 then β else α) (x j)) +
        I α (d z + σ (∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • x j)) := by
  intro σ I d
  have hs : (α - β).liftKaehlerDifferential =
      α.liftKaehlerDifferential - β.liftKaehlerDifferential :=
    map_sub (KaehlerDifferential.linearMapEquivDerivation R S).symm α β
  dsimp only [σ, d, I]
  rw [deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq hP hα,
    hs, map_sub, LinearMap.sub_apply]
  simp only [Fin.sum_univ_succ (n := n), ite_true, Fin.succ_ne_zero, ite_false, Fin.val_zero,
    pow_zero, one_smul, map_add, map_sum, map_zsmul, involute_contractLeft, smul_neg,
    Finset.sum_neg_distrib]
  abel

end Derivation
