/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Shift
public import TauCeti.RepresentationTheory.Quiver.GradedPair.Standard
public import TauCeti.RepresentationTheory.Quiver.Multisegment.ContainCount
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Path ranks of raising and lowering operators

For a raising or lowering pair `P = (V, T)` in direction `d`, the path rank
`P.pathRank a k` is the dimension of the image `T ^ k (Vₐ)`, that is the rank of the component
`Vₐ → V_{a + k d.step}` of `T ^ k`. Path ranks are invariant under graded isomorphism.

On the standard pair of a multisegment `m`, the path rank from degree `a` in `k` steps counts the
occurrences of `m` containing both `a` and `a + k d.step`: for a raising operator the rank of
`N ^ (j - i) : Vᵢ → Vⱼ` is the number `containCount m i j` of occurrences containing `[i, j]`,
and for a lowering operator the same holds for `L ^ (j - i) : Vⱼ → Vᵢ`. By the inclusion–exclusion
formula `TauCeti.Multisegment.count_eq_containCount_sub`, the path ranks of any pair isomorphic
to a standard pair determine the multiplicity of every interval, so two standard pairs in the
same direction are isomorphic exactly when their multisegments are equal.

## Main definitions

* `TauCeti.GradedPair.pathRank`: the dimension of the image of a grade under a power of the
  operator.

## Main results

* `TauCeti.GradedPair.Isomorphic.pathRank_eq`: isomorphic pairs have equal path ranks.
* `TauCeti.Multisegment.pathRank_standardPair`: the path ranks of a standard pair are its
  containment counts.
* `TauCeti.GradedPair.Isomorphic.count_eq_pathRank_up`,
  `TauCeti.GradedPair.Isomorphic.count_eq_pathRank_down`: the multiplicity of an interval in `m`
  as an alternating sum of four path ranks of any pair isomorphic to a standard pair of `m`.
* `TauCeti.Multisegment.standardPair_isomorphic_standardPair_iff`: standard pairs in the same
  direction are isomorphic if and only if their multisegments are equal.

## References

* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math. Extra
  Vol. ICM 1998, III, 409–417, §3, formula (2).
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1 and Lemma 3.1.
-/

public section

open Module

namespace TauCeti

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}

/-- The path rank of `P` from degree `a` in `k` steps: the dimension of the image of the
degree-`a` piece under the `k`-th power of the operator, which is the rank of the component of
`P.operator ^ k` from degree `a` to degree `a + k * d.step`. -/
noncomputable def pathRank (P : GradedPair S d) (a : ℤ) (k : ℕ) : ℕ :=
  finrank ℂ ((S.grade a).map (P.operator ^ k))

theorem pathRank_def (P : GradedPair S d) (a : ℤ) (k : ℕ) :
    P.pathRank a k = finrank ℂ ((S.grade a).map (P.operator ^ k)) :=
  (rfl)

/-- The path rank in zero steps is the dimension of the grade. -/
@[simp]
theorem pathRank_zero (P : GradedPair S d) (a : ℤ) :
    P.pathRank a 0 = finrank ℂ (S.grade a) := by
  rw [pathRank_def, pow_zero, Module.End.one_eq_id, Submodule.map_id]

/-- A path rank is at most the dimension of its source grade. -/
theorem pathRank_le (P : GradedPair S d) (a : ℤ) (k : ℕ) :
    P.pathRank a k ≤ finrank ℂ (S.grade a) :=
  Submodule.finrank_map_le _ _

/-- Shifting the grading by `c` moves the path ranks from degree `a - c` to degree `a`. -/
@[simp]
theorem pathRank_shift (P : GradedPair S d) (c a : ℤ) (k : ℕ) :
    (P.shift c).pathRank a k = P.pathRank (a - c) k := by
  have h : (S.shift c).grade a = S.grade (a - c) := by
    ext v
    exact GradedCoordSpace.mem_grade_shift
  rw [pathRank_def, pathRank_def, h, operator_shift]

end GradedPair

namespace GradedPairEquiv

variable {S T : GradedCoordSpace} {d : StepDirection} {P : GradedPair S d} {Q : GradedPair T d}

/-- A graded equivalence of pairs preserves every path rank. -/
theorem pathRank_eq (e : GradedPairEquiv P Q) (a : ℤ) (k : ℕ) :
    P.pathRank a k = Q.pathRank a k := by
  have hcomm : (Q.operator ^ k).comp (e.toLinearEquiv : S.Carrier →ₗ[ℂ] T.Carrier) =
      (e.toLinearEquiv : S.Carrier →ₗ[ℂ] T.Carrier).comp (P.operator ^ k) :=
    Module.End.commute_pow_left_of_commute (LinearMap.ext fun v ↦ (e.map_operator v).symm) k
  rw [GradedPair.pathRank_def, GradedPair.pathRank_def, ← e.map_grade a, ← Submodule.map_comp,
    hcomm, Submodule.map_comp, LinearEquiv.finrank_map_eq]

end GradedPairEquiv

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}

/-- Isomorphic pairs have equal path ranks. -/
theorem Isomorphic.pathRank_eq {P : GradedPair S d} {Q : GradedPair T d} (h : P.Isomorphic Q)
    (a : ℤ) (k : ℕ) : P.pathRank a k = Q.pathRank a k :=
  h.nonempty.elim fun e ↦ e.pathRank_eq a k

end GradedPair

namespace Multisegment

variable (m : Multisegment)

/-- The image of the degree-`a` piece of the standard space under the `k`-th power of the
standard operator is spanned by the standard vectors of degree `b = a + k * d.step` of the
occurrences containing both `a` and `b`. -/
private theorem map_grade_standardPair_pow (d : StepDirection) (a : ℤ) (k : ℕ) :
    ((standardSpace m).grade a).map ((standardPair m d).operator ^ k) =
      Submodule.span ℂ (Set.range fun i : {i : Fin m.card //
        a ∈ occurrenceInterval m i ∧ a + k * d.step ∈ occurrenceInterval m i} ↦
          standardVector m i (a + k * d.step)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [grade_standardSpace, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    dsimp only
    by_cases ha : a ∈ occurrenceInterval m i
    · rw [SetLike.mem_coe, standardPair_operator_pow_standardVector d ha]
      by_cases hb : a + k * d.step ∈ occurrenceInterval m i
      · exact Submodule.subset_span ⟨⟨i, ha, hb⟩, rfl⟩
      · rw [standardVector_of_notMem hb]
        exact zero_mem _
    · rw [standardVector_of_notMem ha, map_zero]
      exact zero_mem _
  · rintro _ ⟨i, rfl⟩
    exact ⟨standardVector m i a, standardVector_mem_grade i.val a,
      standardPair_operator_pow_standardVector d i.property.1 k⟩

/-- The path rank of the standard pair of `m` from degree `a` in `k` steps is the number of
occurrences of `m` containing both `a` and `a + k * d.step`. -/
@[simp]
theorem pathRank_standardPair (d : StepDirection) (a : ℤ) (k : ℕ) :
    (standardPair m d).pathRank a k = containCount m a (a + k * d.step) := by
  -- The spanning standard vectors are basis vectors of the degree-`(a + k * d.step)` piece.
  have hli : LinearIndependent ℂ fun i : {i : Fin m.card // a ∈ occurrenceInterval m i ∧
      a + k * d.step ∈ occurrenceInterval m i} ↦ standardVector m i (a + k * d.step) := by
    have h := ((standardGradeBasis m (a + k * d.step)).linearIndependent.map' _
      (Submodule.ker_subtype _)).comp
      (fun i : {i : Fin m.card // a ∈ occurrenceInterval m i ∧
        a + k * d.step ∈ occurrenceInterval m i} ↦
        (⟨i.val, i.property.2⟩ : {i : Fin m.card // a + k * d.step ∈ occurrenceInterval m i}))
      fun i j hij ↦ Subtype.ext (by simpa using hij)
    simpa only [Function.comp_def, Submodule.subtype_apply, coe_standardGradeBasis_apply] using h
  rw [GradedPair.pathRank_def, map_grade_standardPair_pow, finrank_span_eq_card hli,
    Fintype.card_subtype, card_filter_mem_mem_occurrenceInterval]

/-- The rank of `N ^ k : Vₐ → V_{a + k}` for the standard raising operator of `m` counts the
occurrences containing `[a, a + k]`. -/
theorem pathRank_standardPair_up (a : ℤ) (k : ℕ) :
    (standardPair m .up).pathRank a k = containCount m a (a + k) := by
  rw [pathRank_standardPair, StepDirection.step_up, mul_one]

/-- The rank of `L ^ k : Vₐ → V_{a - k}` for the standard lowering operator of `m` counts the
occurrences containing `[a - k, a]`. -/
theorem pathRank_standardPair_down (a : ℤ) (k : ℕ) :
    (standardPair m .down).pathRank a k = containCount m (a - k) a := by
  rw [pathRank_standardPair, StepDirection.step_down, containCount_comm, mul_neg_one,
    sub_eq_add_neg]

variable {m}

/-- Standard pairs in the same direction with equal path ranks have equal multisegments. -/
theorem eq_of_pathRank_standardPair_eq {m' : Multisegment} {d : StepDirection}
    (h : ∀ a k, (standardPair m d).pathRank a k = (standardPair m' d).pathRank a k) :
    m = m' := by
  refine eq_of_containCount_eq fun i j hij ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + k := ⟨(j - i).toNat, by omega⟩
  cases d
  · simpa only [pathRank_standardPair_up] using h i k
  · simpa only [pathRank_standardPair_down, add_sub_cancel_right] using h (i + k) k

/-- Two standard pairs in the same direction are isomorphic if and only if their multisegments
are equal. -/
theorem standardPair_isomorphic_standardPair_iff {m' : Multisegment} {d : StepDirection} :
    (standardPair m d).Isomorphic (standardPair m' d) ↔ m = m' := by
  refine ⟨fun h ↦ eq_of_pathRank_standardPair_eq h.pathRank_eq, ?_⟩
  rintro rfl
  exact .refl _

end Multisegment

namespace GradedPair

variable {S : GradedCoordSpace} {m : Multisegment}

/-- If a raising pair `P` is isomorphic to the standard pair of `m`, the multiplicity of
`[i, i + k]` in `m` is `R(i, i + k) - R(i - 1, i + k) - R(i, i + k + 1) + R(i - 1, i + k + 1)`,
where `R(i, j)` is the rank of the component `Vᵢ → Vⱼ` of `P.operator ^ (j - i)`. -/
theorem Isomorphic.count_eq_pathRank_up {P : GradedPair S .up}
    (h : P.Isomorphic (m.standardPair .up)) (i : ℤ) (k : ℕ) :
    (m.count ⟨(i, i + k), by omega⟩ : ℤ) = P.pathRank i k - P.pathRank (i - 1) (k + 1) -
      P.pathRank i (k + 1) + P.pathRank (i - 1) (k + 2) := by
  simp only [h.pathRank_eq, Multisegment.pathRank_standardPair_up,
    Multisegment.count_eq_containCount_sub]
  push_cast
  ring_nf

/-- If a lowering pair `P` is isomorphic to the standard pair of `m`, the multiplicity of
`[j - k, j]` in `m` is `R(j - k, j) - R(j - k - 1, j) - R(j - k, j + 1) + R(j - k - 1, j + 1)`,
where `R(i, j)` is the rank of the component `Vⱼ → Vᵢ` of `P.operator ^ (j - i)`. -/
theorem Isomorphic.count_eq_pathRank_down {P : GradedPair S .down}
    (h : P.Isomorphic (m.standardPair .down)) (j : ℤ) (k : ℕ) :
    (m.count ⟨(j - k, j), by omega⟩ : ℤ) = P.pathRank j k - P.pathRank j (k + 1) -
      P.pathRank (j + 1) (k + 1) + P.pathRank (j + 1) (k + 2) := by
  simp only [h.pathRank_eq, Multisegment.pathRank_standardPair_down,
    Multisegment.count_eq_containCount_sub]
  push_cast
  ring_nf

end GradedPair

end TauCeti
