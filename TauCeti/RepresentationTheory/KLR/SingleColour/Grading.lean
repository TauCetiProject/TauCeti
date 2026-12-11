/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.SingleColour.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.Algebra.NilHecke.Grading
public import TauCeti.RingTheory.Idempotents.Corner.Grading
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Degrees in the single-colour nilHecke comparison

The isomorphism from the nilHecke algebra to the constant-colour corner sends degree `t`
to degree `d_c * t`, where `d_c` is the symmetrizer of the colour. In particular, the
negative sign on crossings does not change their degree. The forward homogeneity result
holds for all parameters. For homogeneous parameters the comparison also reflects degrees,
restricts to a linear equivalence on each scaled piece, and commutes with homogeneous
projections. The other corner pieces vanish.
These results allow nilHecke graded modules and divided powers to be compared with their
single-colour quiver Hecke counterparts without assuming that `d_c = 1`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke grading.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the coloured degrees.

The construction uses the existing `cornerNilHeckeEquiv` and the word-span gradings.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (c : I)

/-- The nilHecke-to-KLR corner isomorphism multiplies degrees by the symmetrizer of the
colour, for every parameter family. -/
theorem val_cornerNilHeckeEquiv_symm_mem_gradedPiece {t : ℤ} {x : NilHeckeAlgebra k n}
    (hx : x ∈ NilHeckeAlgebra.gradedPiece k n t) :
    ((cornerNilHeckeEquiv P n c).symm x).val ∈ gradedPiece P n (A.symmetrizer c * t) := by
  let he := isIdempotentElem_e P n (fun _ => c)
  let := he.gradedMonoid (gradedPiece P n) (e_mem_gradedPiece P _)
  rw [NilHeckeAlgebra.gradedPiece_def] at hx
  rw [← he.mem_grading_iff (gradedPiece P n)]
  apply TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan
    (ℬ := he.grading (gradedPiece P n)) (cornerNilHeckeEquiv P n c).symm
    (AddMonoidHom.mulLeft (A.symmetrizer c)) (fun s => ?_) hx
  cases s with
  | inl r =>
    simp only [Sum.elim_inl, NilHeckeAlgebra.generatorDegree_inl,
      AddMonoidHom.coe_mulLeft, IsIdempotentElem.mem_grading_iff,
      val_cornerNilHeckeEquiv_symm_x]
    simpa only [(commute_y_e r (fun _ => c)).eq, mul_comm (A.symmetrizer c : ℤ) 2]
      using y_mul_e_mem_gradedPiece P r (fun _ => c)
  | inr r =>
    simp only [Sum.elim_inr, NilHeckeAlgebra.generatorDegree_inr,
      AddMonoidHom.coe_mulLeft, IsIdempotentElem.mem_grading_iff,
      val_cornerNilHeckeEquiv_symm_d]
    have h := (gradedPiece P n (-2 * A.symmetrizer c)).neg_mem
      (by simpa only [SymmetrizableDatum.crossingDegree_self,
        (commute_psi_e_of_eq r (i := fun _ => c) rfl).eq] using
        psi_mul_e_mem_gradedPiece P r (fun _ => c))
    simpa only [mul_comm (A.symmetrizer c : ℤ) (-2)] using h

variable [Fact P.IsHomogeneous]

/-- The single-colour comparison commutes with homogeneous projections, after multiplying the
index by the colour's symmetrizer. -/
theorem val_cornerNilHeckeEquiv_symm_decompose (x : NilHeckeAlgebra k n) (t : ℤ) :
    ((cornerNilHeckeEquiv P n c).symm
      (DirectSum.decompose (NilHeckeAlgebra.gradedPiece k n) x t)).val =
      (DirectSum.decompose (gradedPiece P n)
        ((cornerNilHeckeEquiv P n c).symm x).val (A.symmetrizer c * t) :
          QuiverHeckeAlgebra P n) := by
  let he := isIdempotentElem_e P n (fun _ => c)
  let := he.gradedAlgebra (gradedPiece P n) (e_mem_gradedPiece P _)
  have h := DirectSum.map_decompose_shift (NilHeckeAlgebra.gradedPiece k n)
    (he.grading (gradedPiece P n)) ((cornerNilHeckeEquiv P n c).symm.toAlgHom : _ →+ _)
    (fun t : ℤ => A.symmetrizer c * t)
    (mul_right_injective₀ (ne_of_gt (Int.natCast_pos.mpr (A.symmetrizer_pos c))))
    (fun _ _ hx => (he.mem_grading_iff (gradedPiece P n) _ _).mpr
      (val_cornerNilHeckeEquiv_symm_mem_gradedPiece P n c hx)) t x
  simpa only [AlgHom.coe_toAddMonoidHom, AlgEquiv.coe_toAlgHom,
    IsIdempotentElem.val_decompose_grading] using congrArg Subtype.val h

/-- Membership in a nilHecke degree piece is equivalent to membership of its image in the
symmetrizer-scaled degree piece of the KLR algebra. -/
@[simp]
theorem val_cornerNilHeckeEquiv_symm_mem_gradedPiece_iff {t : ℤ} {x : NilHeckeAlgebra k n} :
    ((cornerNilHeckeEquiv P n c).symm x).val ∈ gradedPiece P n (A.symmetrizer c * t) ↔
      x ∈ NilHeckeAlgebra.gradedPiece k n t := by
  refine ⟨fun hx => ?_, val_cornerNilHeckeEquiv_symm_mem_gradedPiece P n c⟩
  have h := val_cornerNilHeckeEquiv_symm_decompose P n c x t
  rw [DirectSum.decompose_of_mem_same (gradedPiece P n) hx] at h
  have hx' := (cornerNilHeckeEquiv P n c).symm.injective (Subtype.ext h)
  exact hx' ▸ (DirectSum.decompose (NilHeckeAlgebra.gradedPiece k n) x t).property

/-- On the constant-colour corner, the nilHecke equivalence divides degrees by the symmetrizer.
-/
@[simp]
theorem toNilHecke_val_mem_gradedPiece_iff {t : ℤ}
    {x : (isIdempotentElem_e P n (fun _ => c)).Corner} :
    toNilHecke P n c x.val ∈ NilHeckeAlgebra.gradedPiece k n t ↔
      x.val ∈ gradedPiece P n (A.symmetrizer c * t) := by
  rw [← cornerNilHeckeEquiv_apply]
  simpa only [AlgEquiv.symm_apply_apply] using
    (val_cornerNilHeckeEquiv_symm_mem_gradedPiece_iff P n c
      (x := cornerNilHeckeEquiv P n c x) (t := t)).symm

/-- The constant-colour corner has no homogeneous elements in degrees not divisible by the
colour's symmetrizer. -/
theorem corner_eq_zero_of_mem_gradedPiece_of_not_dvd {d : ℤ}
    (hd : ¬(A.symmetrizer c : ℤ) ∣ d)
    {x : (isIdempotentElem_e P n (fun _ => c)).Corner}
    (hx : x.val ∈ gradedPiece P n d) : x = 0 := by
  classical
  let he := isIdempotentElem_e P n (fun _ => c)
  let := he.gradedAlgebra (gradedPiece P n) (e_mem_gradedPiece P _)
  have h := DirectSum.decompose_map_eq_sum (NilHeckeAlgebra.gradedPiece k n)
    (he.grading (gradedPiece P n)) ((cornerNilHeckeEquiv P n c).symm.toAlgHom : _ →+ _)
    (fun t : ℤ => A.symmetrizer c * t)
    (fun _ _ hy => (he.mem_grading_iff (gradedPiece P n) _ _).mpr
      (val_cornerNilHeckeEquiv_symm_mem_gradedPiece P n c hy))
    (cornerNilHeckeEquiv P n c x) d
  simp only [AlgHom.coe_toAddMonoidHom, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply] at h
  rw [DirectSum.decompose_of_mem_same (he.grading (gradedPiece P n))
    ((he.mem_grading_iff (gradedPiece P n) _ _).mpr hx)] at h
  refine h.trans (Finset.sum_eq_zero fun t ht => ?_)
  exact (hd ⟨t, (Finset.mem_filter.mp ht).2.symm⟩).elim

/-- The single-colour isomorphism restricted to a scaled homogeneous piece. -/
def cornerNilHeckePieceEquiv (t : ℤ) :
    (isIdempotentElem_e P n (fun _ => c)).grading (gradedPiece P n) (A.symmetrizer c * t) ≃ₗ[k]
      NilHeckeAlgebra.gradedPiece k n t :=
  (cornerNilHeckeEquiv P n c).toLinearEquiv.ofSubmodules _ _ (by
    ext x
    rw [Submodule.mem_map_equiv]
    simpa only [← AlgEquiv.toLinearEquiv_symm, AlgEquiv.toLinearEquiv_apply,
      IsIdempotentElem.mem_grading_iff] using
      (val_cornerNilHeckeEquiv_symm_mem_gradedPiece_iff P n c (x := x)))

/-- The degreewise equivalence acts by the original corner isomorphism. -/
@[simp]
theorem coe_cornerNilHeckePieceEquiv_apply (t : ℤ)
    (x : (isIdempotentElem_e P n (fun _ => c)).grading
      (gradedPiece P n) (A.symmetrizer c * t)) :
    (cornerNilHeckePieceEquiv P n c t x : NilHeckeAlgebra k n) =
      cornerNilHeckeEquiv P n c x :=
  LinearEquiv.ofSubmodules_apply ..

/-- The inverse degreewise equivalence acts by the inverse corner isomorphism. -/
@[simp]
theorem coe_cornerNilHeckePieceEquiv_symm_apply (t : ℤ)
    (x : NilHeckeAlgebra.gradedPiece k n t) :
    ((cornerNilHeckePieceEquiv P n c t).symm x :
      (isIdempotentElem_e P n (fun _ => c)).Corner) = (cornerNilHeckeEquiv P n c).symm x :=
  LinearEquiv.ofSubmodules_symm_apply ..

end TauCeti.KLR.QuiverHeckeAlgebra
