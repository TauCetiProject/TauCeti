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
for `n > 0`. So the de Rham complex has zero differentials and is exact in positive degrees,
every form is closed (`ker_d_eq_top_of_formallyUnramified`), no nonzero form is exact
(`range_d_eq_bot_of_formallyUnramified`), and every logarithmic `1`-form vanishes
(`dlogForm_eq_zero_of_formallyUnramified`).
-/

public section

namespace TauCeti.DeRham

open CategoryTheory

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FormallyUnramified A B]

/-- A formally unramified algebra has no nonzero forms of positive degree. -/
instance subsingleton_forms_succ (n : ℕ) : Subsingleton (Forms A B (n + 1)) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt (ι := Empty) (fun i ↦ i.elim)
    (Subsingleton.elim _ _) _ (by simp)

/-- The de Rham differential of a formally unramified algebra is zero. -/
theorem d_eq_zero_of_formallyUnramified (n : ℕ) : d A B n = 0 :=
  LinearMap.ext fun _ ↦ Subsingleton.elim _ _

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

/-- Every differential form of a formally unramified algebra is closed. -/
theorem ker_d_eq_top_of_formallyUnramified (n : ℕ) : LinearMap.ker (d A B n) = ⊤ := by
  rw [d_eq_zero_of_formallyUnramified, LinearMap.ker_zero]

/-- The image of the de Rham differential of a formally unramified algebra is `⊥`. -/
theorem range_d_eq_bot_of_formallyUnramified (n : ℕ) : LinearMap.range (d A B n) = ⊥ := by
  rw [d_eq_zero_of_formallyUnramified, LinearMap.range_zero]

/-- Every logarithmic `1`-form of a formally unramified algebra vanishes. -/
theorem dlogForm_eq_zero_of_formallyUnramified (u : Bˣ) : dlogForm A B u = 0 :=
  Subsingleton.elim _ _

end TauCeti.DeRham
