/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.TriangularIterate
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# Iterates of a triangular Lie-derivative map

We give a closed formula for the iterates of `(x, y) ↦ (L_Q x, L_P y + ι_ε (σ x))`
on pairs of elements of an exterior algebra. Here `σ` is the grade involution and `ε`
is an arbitrary `R`-derivation.

The intended Čech application reads `x` as the value on the tail face of a fixed simplex,
`y` as the value of the next component, and `ε` as the difference of two lifts. The
Čech action itself is not formalized here. With initial second component zero, the formula
isolates the signed single-contraction sum of Katz, *Algebraic solutions of differential
equations (p-curvature and the Hodge filtration)* (1972), p. 47, Lemma 3.4.2, (3.4.2.2).
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- Iterating the pair map with diagonal actions `L_Q` and `L_P` and transfer
`ι_ε ∘ σ` sends `(x, y)` to the iterated diagonal terms plus the antidiagonal sum
of single contractions. The derivations `P`, `Q` and `ε` are independent. -/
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
  simpa only [T, Function.comp_apply, LinearMap.toAddMonoidHom_coe, ← hc.iterate_left _ _] using
    Function.iterate_triangular K L.toAddMonoidHom (I ∘ σ) n x y

end Derivation
