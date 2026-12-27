/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# Scalar compatibility of the corrected Čech–Lie action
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

end Derivation
