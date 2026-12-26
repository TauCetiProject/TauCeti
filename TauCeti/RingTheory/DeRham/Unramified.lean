/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.DeRham.Complex

/-!
# The de Rham complex of a formally unramified algebra

If `B` is formally unramified over `A`, for example étale or a localization, then `Ωⁿ_(B/A) = 0`
for `n > 0`. So the de Rham complex has zero differentials and is exact in positive degrees, and
every element of `B` is closed.
-/

public section

universe u

namespace TauCeti.DeRham

open CategoryTheory

section

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FormallyUnramified A B]

/-- A formally unramified algebra has no nonzero forms of positive degree. -/
instance subsingleton_forms_succ (n : ℕ) : Subsingleton (Forms A B (n + 1)) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt (ι := Empty) (fun i ↦ i.elim)
    (Subsingleton.elim _ _) _ (by simp)

/-- The de Rham differential of a formally unramified algebra is zero. -/
theorem d_eq_zero_of_formallyUnramified (n : ℕ) : d A B n = 0 :=
  LinearMap.ext fun _ ↦ Subsingleton.elim _ _

end

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FormallyUnramified A B]

/-- The de Rham complex of a formally unramified algebra is zero in positive degrees. -/
theorem isZero_complex_X_succ_of_formallyUnramified (n : ℕ) :
    Limits.IsZero ((complex A B).X (n + 1)) := by
  rw [complex_X]
  exact ModuleCat.isZero_of_subsingleton _

/-- The de Rham complex of a formally unramified algebra has zero differentials. -/
theorem complex_d_eq_zero_of_formallyUnramified (i j : ℕ) : (complex A B).d i j = 0 := by
  cases j with
  | zero => exact (complex A B).shape _ _ (by simp)
  | succ j => exact (isZero_complex_X_succ_of_formallyUnramified A B j).eq_of_tgt _ _

/-- The de Rham complex of a formally unramified algebra is exact in positive degrees. -/
theorem exactAt_complex_succ_of_formallyUnramified (n : ℕ) : (complex A B).ExactAt (n + 1) :=
  HomologicalComplex.ExactAt.of_isZero (isZero_complex_X_succ_of_formallyUnramified A B n)

end TauCeti.DeRham
