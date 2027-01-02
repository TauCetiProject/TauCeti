/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.ShiftTorsion
public import TauCeti.RingTheory.AdicCompletion.TorsionQuotient

/-!
# The comparison for the polynomial shift module

This computes the kernel of the canonical comparison itself, rather than
comparing the abstract isomorphism classes of its source and target.
-/

public section

noncomputable section

open Polynomial Module Finsupp Submodule

namespace AdicCompletion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (I : Ideal R) {f : R}

/-- For a regular action the only obstruction is torsion created by completion. -/
def torsionEquivComparisonKer (h : IsSMulRegular M f) :
    torsionBy R (AdicCompletion I M) f ≃ₗ[R] LinearMap.ker (torsionQuotientComparison I M f) := by
  have he : Function.Bijective (torsionBy R M f).mkQ :=
    ⟨by rw [← LinearMap.ker_eq_bot, ker_mkQ, ← isSMulRegular_iff_torsionBy_eq_bot]; exact h,
      mkQ_surjective _⟩
  let e := LinearEquiv.ofBijective ((map I (torsionBy R M f).mkQ).restrictScalars R)
    (map_bijective I he)
  exact e.ofSubmodules _ _ (ker_torsionQuotientComparison I M f).symm

variable {I} {x : R}

/-- The kernel of the comparison on the shift module is the completed base ring. -/
def shiftComparisonKernelEquiv (hx : IsLeftRegular x) (hi : x ∈ I) :
    LinearMap.ker (torsionQuotientComparison (I.map (algebraMap R R[X]))
      (AEval' (shiftSub x)) X) ≃ₗ[R] AdicCompletion I R :=
  let h := (isSMulRegular_X_aeval_iff (shiftSub x)).mpr (shiftSub_injective x hx)
  ((torsionEquivComparisonKer (I.map (algebraMap R R[X])) h).symm.restrictScalars R).trans
    (shiftTorsionEquiv hi)

theorem not_bijective_shiftComparison (hx : IsLeftRegular x) (hi : x ∈ I) (hI : I ≠ ⊤) :
    ¬ Function.Bijective (torsionQuotientComparison (I.map (algebraMap R R[X]))
      (AEval' (shiftSub x)) X) := by
  obtain ⟨h, hn⟩ := shiftSub_completion_counterexample hx hi hI
  rwa [torsionQuotientComparison_bijective_iff _ _ _ h]

end AdicCompletion
