/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# Relative Lie derivatives from absolute forms

For a tower k → R → S the relative Lie derivative can be computed on any
absolute lift by Cartan's formula, even when contraction itself does not descend.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- Compute the relative action of a lift by projecting the absolute Cartan formula.
The derivation need only send the base to relative constants. -/
theorem deRhamLieDeriv_map_of_tower {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (P : Derivation k S S) (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄k]) :
    P.deRhamLieDeriv hP (ExteriorAlgebra.map (KaehlerDifferential.map k R S S) x) =
      ExteriorAlgebra.map (KaehlerDifferential.map k R S S)
        (extDeriv k S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄k]))
          P.liftKaehlerDifferential x) +
        contractLeft (Q := (0 : QuadraticForm S Ω[S⁄k])) P.liftKaehlerDifferential
          (extDeriv k S x)) := by
  rw [← P.deRhamLieDeriv_eq_extDeriv_contractLeft_add (D_apply_algebraMap_eq_zero P)]
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a => simp
  | ι_D a => simp [KaehlerDifferential.map_D]
  | mul x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [hx, hy]

end Derivation
