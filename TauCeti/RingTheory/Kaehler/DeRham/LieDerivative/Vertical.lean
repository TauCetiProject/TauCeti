/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# Detecting vertical differences by Cartan homotopies

Two Lie derivatives differ by a unique homotopy of contraction type precisely when the
derivations agree on base scalars. Applied to the bracket of two lifts and a chosen lift
of the bracket, this identifies the vertical derivation witnessing flatness on cohomology.
-/

public section

open scoped KaehlerDifferential
open TauCeti.KaehlerDeRham CliffordAlgebra

namespace Derivation

/-- The homotopy identity on functions recovers the vertical difference uniquely. -/
theorem existsUnique_cartanHomotopy_iff {k R S : Type*}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]
    (P Q : Derivation k S S)
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hQ : ∀ r : R, KaehlerDifferential.D R S (Q (algebraMap R S r)) = 0) :
    (∃! ε : Derivation R S S, ∀ x : ExteriorAlgebra S Ω[S⁄R],
      let I := contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
      P.deRhamLieDeriv hP x - Q.deRhamLieDeriv hQ x = extDeriv R S (I x) + I (extDeriv R S x)) ↔
      ∀ r : R, P (algebraMap R S r) = Q (algebraMap R S r) := by
  have recover (ε : Derivation R S S) (s : S)
      (h : let x := algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s
           P.deRhamLieDeriv hP x - Q.deRhamLieDeriv hQ x =
             ε.deRhamLieDeriv (fun _ ↦ by simp) x) : P s - Q s = ε s := by
    simpa [deRhamLieDeriv_algebraMap] using congrArg ExteriorAlgebra.algebraMapInv h
  have cartan (ε : Derivation R S S) :=
    deRhamLieDeriv_eq_extDeriv_contractLeft_add ε (fun _ ↦ by simp)
  simp only [← cartan]
  constructor
  · rintro ⟨ε, h, -⟩ r
    exact sub_eq_zero.mp ((recover ε _ (h _)).trans (ε.map_algebraMap r))
  · intro h
    refine ⟨subRelative P Q h, ?_, ?_⟩
    · intro x
      rw [cartan]
      exact deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add hP h x
    · intro ε he
      ext s
      exact (recover ε s (he _)).symm.trans (subRelative_apply P Q h s).symm

end Derivation
