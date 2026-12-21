/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Periodic
public import TauCeti.RepresentationTheory.Species.Necessity.Periodicity
public import TauCeti.RepresentationTheory.Species.RankTwo.Classification
public import TauCeti.RepresentationTheory.Species.RankTwo.FiniteType

/-!
# Dimension sequences along a right-dual orbit

For a representation-finite arrow, the left dimensions of the successive right duals
form a periodic sequence. A window of length the number of indecomposable classes
is a dimension sequence, and moving the window rotates the coefficients.

These conclusions are numerical. To obtain the full rank-two certificate one still
needs a semilinear return of the arrow at that length.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1, p. 233.
-/

public section

open CategoryTheory Comma TauCeti.DimensionSequence

universe u

namespace TauCeti.Species.Arrow

/-- Left dimensions along the first `k` terms of the right-dual orbit, starting
at the original arrow. As with `Module.finrank`, an infinite dimension reads as zero. -/
noncomputable def rightDimensions (M : Arrow.{u}) (k : ℕ) : List ℕ :=
  (List.range k).map fun i ↦ Module.finrank (rightDual^[i] M).left (rightDual^[i] M).carrier

@[simp]
theorem length_rightDimensions (M : Arrow.{u}) (k : ℕ) :
    (M.rightDimensions k).length = k := by
  simp [rightDimensions]

@[simp]
theorem getElem_rightDimensions (M : Arrow.{u}) (k i : ℕ)
    (hi : i < (M.rightDimensions k).length) :
    (M.rightDimensions k)[i] =
      Module.finrank (rightDual^[i] M).left (rightDual^[i] M).carrier := by
  unfold rightDimensions at hi ⊢
  rw [List.getElem_map, List.getElem_range]

variable {M : Arrow.{u}} (h : M.FiniteLeft) (hf : Finite (M.IndecomposableClasses h))

include hf

/-- In finite type the number of indecomposable classes is positive, since it includes
the sink simple even when the arrow vanishes. -/
theorem card_indecomposable_pos : 0 < Nat.card (M.IndecomposableClasses h) := by
  have : Nonempty (M.IndecomposableClasses h) := ⟨toSkeleton ⟨_, indecomposable_atSink⟩⟩
  exact Nat.card_pos

/-- In finite type every nonempty prefix supplies a chain of adjoint tensor functors. -/
theorem isReflectionSequence_rightDimensions {k : ℕ} (hk : 0 < k) :
    IsReflectionSequence (M.tensorFunctor h) (M.rightDimensions k) :=
  isReflectionSequence_tensorFunctor (M := M) (l := M.rightDimensions k) (by simpa using hk)
    fun i hi ↦ ⟨(finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf i).1,
      getElem_rightDimensions M k i hi⟩

/-- The prefix with one entry per indecomposable class is a dimension sequence. -/
theorem isDimensionSequence_rightDimensions :
    IsDimensionSequence (M.rightDimensions (Nat.card (M.IndecomposableClasses h))) := by
  have hs := isReflectionSequence_rightDimensions h hf (card_indecomposable_pos h hf)
  exact hs.isDimensionSequence_iff_card_indecomposable.mpr (length_rightDimensions _ _).symm

/-- The branches of this prefix are exactly the indecomposable dimension vectors. -/
theorem indecomposableVectors_eq_branchSystem :
    indecomposableVectors (M.tensorFunctor h) =
      branchSystem (M.rightDimensions (Nat.card (M.IndecomposableClasses h))) := by
  have hs := isReflectionSequence_rightDimensions h hf (card_indecomposable_pos h hf)
  exact hs.indecomposableVectors_eq_branchSystem (isDimensionSequence_rightDimensions h hf)

omit hf

/-- The number of indecomposable classes is a period of the left dimensions
of the right duals. It need not be the least period. In infinite type the
cardinality is zero by convention and the identity is trivial. -/
theorem periodic_finrank_rightDualIterate :
    Function.Periodic (fun i ↦ Module.finrank (rightDual^[i] M).left (rightDual^[i] M).carrier)
      (Nat.card (M.IndecomposableClasses h)) := by
  intro i
  by_cases hz : Nat.card (M.IndecomposableClasses h) = 0
  · rw [hz, Nat.add_zero]
  have hf := Nat.finite_of_card_ne_zero hz
  let d := (indecomposableVectors (M.tensorFunctor h)).ncard
  have hs := isReflectionSequence_rightDimensions h hf (Nat.succ_pos (i + d))
  rw [hs.card_indecomposable_eq_ncard (by rw [length_rightDimensions]; omega)]
  have he := hs.getElem_add_ncard i (by rw [length_rightDimensions]; exact Nat.lt_succ_self _)
  rw [getElem_rightDimensions, getElem_rightDimensions] at he
  exact he

/-- Moving the start of the window by `k` duals rotates the coefficient list by `k`.
No semilinear isomorphism of the two ends of the window is assumed. -/
theorem rightDimensions_rightDualIterate (k : ℕ) :
    (rightDual^[k] M).rightDimensions (Nat.card (M.IndecomposableClasses h)) =
      (M.rightDimensions (Nat.card (M.IndecomposableClasses h))).rotate k := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  rw [List.getElem_rotate, getElem_rightDimensions, getElem_rightDimensions,
    ← Function.iterate_add_apply, length_rightDimensions]
  exact ((periodic_finrank_rightDualIterate h).map_mod_nat (i + k)).symm

include hf

/-- In finite type a semilinear return after one window is precisely the
remaining condition for the certificate on the opposite arrow. -/
theorem isRankTwoCertificate_op_rightDimensions_iff :
    M.op.IsRankTwoCertificate (M.rightDimensions (Nat.card (M.IndecomposableClasses h))) ↔
      Nonempty ((rightDual^[Nat.card (M.IndecomposableClasses h)] M).Iso M) := by
  rw [isRankTwoCertificate_op_iff]
  constructor
  · intro hc
    simpa only [length_rightDimensions] using hc.2.1
  · intro he
    refine ⟨isDimensionSequence_rightDimensions h hf, ?_, fun i hi ↦
      ⟨(finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf i).1,
        getElem_rightDimensions M _ i hi⟩⟩
    rwa [length_rightDimensions]

end TauCeti.Species.Arrow
