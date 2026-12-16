/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Filtered
public import TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Grading
public import TauCeti.RepresentationTheory.KLR.Parameters.Homogeneous

/-!
# Universal parameters over the graded coefficient ring

The universal filtered parameters are homogeneous over the missing-degree grading of their
coefficient ring. The leading units have degree zero, while a retained coefficient of `u^p v^q`
has degree `2(dᵢ(-aᵢⱼ) - dᵢ p - dⱼ q)`. Coefficients outside the filtered bound vanish, so they
belong even to the negative-degree pieces prescribed by this formula.

The theorem `TauCeti.KLR.Parameters.isHomogeneousOver_universalFiltered` supplies the coefficient
condition for the total grading of quiver Hecke algebras over a graded base, without requiring
the parameters to be homogeneous over a ring concentrated in degree zero.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, (3.1).
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

variable {I : Type*} (A : SymmetrizableDatum I)

/-- The universal filtered parameter family is homogeneous over its integer missing-degree
grading. This includes all symmetrizable data, without a finiteness assumption on the colours. -/
theorem isHomogeneousOver_universalFiltered :
    (universalFiltered A).IsHomogeneousOver (FilteredCoefficients.integerGradedPiece A) := by
  classical
  constructor
  · intro i j h
    rw [universalFiltered_t, ← Nat.cast_zero]
    simpa only [FilteredCoefficients.integerGradedPiece, Graded.extendByZero_natCast] using
      FilteredCoefficients.unit_mem_gradedPiece_zero A (leadingIndex A i j h)
  · intro i j h p q
    rw [universalFiltered_s]
    split_ifs with hw
    · have hdeg :
          (((lowerIndex A ⟨i, j, h, p.cast (edgeDegree_def A i j),
            q.cast (edgeDegree_def A j i)⟩).parameterDegree : ℕ) : ℤ) =
            2 * ((A.symmetrizer i * edgeDegree A i j : ℕ) -
              (A.symmetrizer i * p + A.symmetrizer j * q : ℕ) : ℤ) := by
        rw [LowerIndex.parameterDegree_lowerIndex]
        simp only [Fin.val_cast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hw]
      rw [← hdeg]
      simpa only [FilteredCoefficients.integerGradedPiece, Graded.extendByZero_natCast] using
        FilteredCoefficients.lowerVar_mem_gradedPiece A
          ⟨lowerIndex A ⟨i, j, h, p.cast (edgeDegree_def A i j),
            q.cast (edgeDegree_def A j i)⟩, by simpa using hw⟩
    · exact zero_mem _

end TauCeti.KLR.Parameters
