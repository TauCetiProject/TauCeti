/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# Scalar compatibility of the corrected Čech–Lie action

In Katz's Čech formula the edge receives the contraction of the tail by the difference
of the two local lifts, with sign `(-1)^b` in form degree `b` (N. M. Katz, *Algebraic
solutions of differential equations (p-curvature and the Hodge filtration)*, Invent.
Math. **18** (1972), p. 45, (3.4.1.5)).

The criterion here allows any relative derivation in the contraction. Since the signed
correction is scalar-linear, the coupled tail and edge satisfy the Leibniz rule at a scalar
exactly when both fields give its prescribed derivative. In particular, two lifts of a
common base derivation give the expected Leibniz rule on base scalars.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- For any scalar, the corrected action on a tail and edge satisfies Leibniz
with prescribed scalar derivative exactly when both local fields give this
derivative. No equality of the fields on the whole base is required. -/
theorem deRhamLieDeriv_edge_leibniz_iff {k l R S : Type*}
    [CommRing k] [CommRing l] [CommRing R] [CommRing S] [Algebra k S] [Algebra l S] [Algebra R S]
    (P : Derivation k S S) (Q : Derivation l S S) (ε : Derivation R S S)
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hQ : ∀ r : R, KaehlerDifferential.D R S (Q (algebraMap R S r)) = 0)
    (a b : S) :
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
    let T := fun z : ExteriorAlgebra S Ω[S⁄R] × ExteriorAlgebra S Ω[S⁄R] ↦
      (Q.deRhamLieDeriv hQ z.1, P.deRhamLieDeriv hP z.2 + I (σ z.1))
    (∀ z, T (a • z) = b • z + a • T z) ↔ P a = b ∧ Q a = b := by
  intro σ I T
  constructor
  · intro h
    have hp := congrArg Prod.snd (h (0, 1))
    have hq := congrArg Prod.fst (h (1, 0))
    simp only [T, Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add,
      deRhamLieDeriv_smul, smul_zero, map_zero, add_zero, add_left_inj] at hp hq
    simpa only [Algebra.smul_def, mul_one, ExteriorAlgebra.algebraMap_inj] using And.intro hp hq
  · rintro ⟨hp, hq⟩ ⟨x, y⟩
    simp only [T, Prod.smul_mk, Prod.mk_add_mk,
      deRhamLieDeriv_smul, hp, hq, _root_.map_smul, smul_add, add_assoc]

/-- When `P` and `Q` agree at a scalar `a : S`, the corrected Čech–Lie action satisfies the
Leibniz rule at `a` with derivative `P a`. -/
theorem deRhamLieDeriv_edge_leibniz_of_eq {k l R S : Type*}
    [CommRing k] [CommRing l] [CommRing R] [CommRing S] [Algebra k S] [Algebra l S] [Algebra R S]
    (P : Derivation k S S) (Q : Derivation l S S) (ε : Derivation R S S)
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hQ : ∀ r : R, KaehlerDifferential.D R S (Q (algebraMap R S r)) = 0)
    {a : S} (ha : P a = Q a) (z : ExteriorAlgebra S Ω[S⁄R] × ExteriorAlgebra S Ω[S⁄R]) :
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
    let T := fun w : ExteriorAlgebra S Ω[S⁄R] × ExteriorAlgebra S Ω[S⁄R] ↦
      (Q.deRhamLieDeriv hQ w.1, P.deRhamLieDeriv hP w.2 + I (σ w.1))
    T (a • z) = P a • z + a • T z :=
  (deRhamLieDeriv_edge_leibniz_iff P Q ε hP hQ a (P a)).mpr ⟨rfl, ha.symm⟩ z

/-- Two lifts `P` and `Q` of a common derivation `δ` on the base ring `R` give a corrected
Čech–Lie action satisfying the Leibniz rule on base scalars `algebraMap R S r` with derivative
`algebraMap R S (δ r)`. -/
theorem deRhamLieDeriv_edge_leibniz_algebraMap {k l R S : Type*}
    [CommRing k] [CommRing l] [CommRing R] [CommRing S]
    [Algebra k S] [Algebra l S] [Algebra R S]
    (P : Derivation k S S) (Q : Derivation l S S) (ε : Derivation R S S)
    (δ : R → R)
    (hP : ∀ r : R, P (algebraMap R S r) = algebraMap R S (δ r))
    (hQ : ∀ r : R, Q (algebraMap R S r) = algebraMap R S (δ r))
    (r : R) (z : ExteriorAlgebra S Ω[S⁄R] × ExteriorAlgebra S Ω[S⁄R]) :
    let hP' : ∀ r' : R, KaehlerDifferential.D R S (P (algebraMap R S r')) = 0 :=
      fun r' ↦ by rw [hP r', Derivation.map_algebraMap]
    let hQ' : ∀ r' : R, KaehlerDifferential.D R S (Q (algebraMap R S r')) = 0 :=
      fun r' ↦ by rw [hQ r', Derivation.map_algebraMap]
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
    let T := fun w : ExteriorAlgebra S Ω[S⁄R] × ExteriorAlgebra S Ω[S⁄R] ↦
      (Q.deRhamLieDeriv hQ' w.1, P.deRhamLieDeriv hP' w.2 + I (σ w.1))
    T (algebraMap R S r • z) = algebraMap R S (δ r) • z + algebraMap R S r • T z :=
  (deRhamLieDeriv_edge_leibniz_iff P Q ε _ _ (algebraMap R S r) (algebraMap R S (δ r))).mpr
    ⟨hP r, hQ r⟩ z

end Derivation
