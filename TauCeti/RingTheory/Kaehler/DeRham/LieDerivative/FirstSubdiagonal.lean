/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# The first subdiagonal of an iterated Čech–Lie action
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- For an input tail and an existing edge component, iteration propagates the
edge and adds the antidiagonal sum of all single contractions. Parity is taken
on the input, as in Katz, *Algebraic solutions of differential equations*,
Lemma 3.4.2. The two diagonal actions can be chosen independently. -/
theorem iterate_deRhamLieDeriv_firstSubdiagonal {k l R S : Type*}
    [CommRing k] [CommRing l] [CommRing R] [CommRing S] [Algebra k S] [Algebra l S] [Algebra R S]
    (P : Derivation k S S) (Q : Derivation l S S) (ε : Derivation R S S)
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hQ : ∀ r : R, KaehlerDifferential.D R S (Q (algebraMap R S r)) = 0)
    (n : ℕ) (x y : ExteriorAlgebra S Ω[S⁄R]) :
    let L := P.deRhamLieDeriv hP
    let K := Q.deRhamLieDeriv hQ
    let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let T := fun z : ExteriorAlgebra S Ω[S⁄R] × ExteriorAlgebra S Ω[S⁄R] ↦
      (K z.1, L z.2 + I (σ z.1))
    T^[n + 1] (x, y) = (K^[n + 1] x, L^[n + 1] y +
      ∑ p ∈ Finset.antidiagonal n, L^[p.1] (I (K^[p.2] (σ x)))) := by
  intro L K I σ T
  have hc : Function.Commute K σ := Q.deRhamLieDeriv_involute hQ
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [Function.iterate_succ_apply' T, ih, Finset.Nat.sum_antidiagonal_succ]
    simp only [T, Function.iterate_succ_apply', Function.iterate_zero_apply, map_add, map_sum]
    rw [hc.iterate_left n x, hc.eq]
    rw [add_assoc, add_comm _ (I _)]

end Derivation
