/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.RingTheory.RegularLocalRing.DiagonalForm

/-!
# Regular local rings with formally real residue field

A sum of squares is anisotropic over a formally real field.
`MvPolynomial.IsHomogeneous.anisotropic_of_map_residue` lifts this anisotropy from the
residue field of a regular local ring, proving that the local ring is formally real.
-/

public section

open IsLocalRing MvPolynomial

universe u

namespace TauCeti.IsRegularLocalRing

/-- A regular local ring with formally real residue field is formally real. -/
theorem isFormallyReal_of_residueField (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [IsSemireal (ResidueField R)] : IsFormallyReal R := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := ResidueField R)
  refine IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs h ↦ ?_
  obtain ⟨m, b, rfl⟩ := isSumSq_iff_exists_eq_sum_sq.mp hs
  have hres : (map (residue R) (diagonalForm 2 (fun _ : Fin (m + 1) ↦ (1 : R)))).Anisotropic := by
    refine anisotropic_iff.mpr fun x hx ↦ funext fun i ↦ ?_
    have hsum : ∑ j, x j ^ 2 = 0 := by
      simpa only [RingHom.map_diagonalForm, map_one, eval_diagonalForm, one_mul] using hx
    exact (Finset.sum_sq_eq_zero_iff Finset.univ x).mp hsum i (Finset.mem_univ _)
  have han := (isHomogeneous_diagonalForm 2 _).anisotropic_of_map_residue hres
  have hz : Fin.cons a b = 0 := han.eq_zero (by
    simpa only [eval_diagonalForm, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sq]
      using h)
  simpa only [Fin.cons_zero, Pi.zero_apply] using congrFun hz 0

end TauCeti.IsRegularLocalRing
