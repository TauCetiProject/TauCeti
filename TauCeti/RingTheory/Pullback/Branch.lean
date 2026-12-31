/-
Copyright (c) 2026 Paul Lezeau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Lezeau, OpenAI Codex
-/
module

public import TauCeti.RingTheory.Pullback

/-!
# Sections of the pullback of augmented algebras

The two sections extend the identity on one branch by the augmentation on the other.
The coefficient map of the branch contraction is the first section. See the
[GromovWitten branch contraction](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/Clutching/BranchContraction.lean).
-/

public section

universe u v w

namespace AlgHom

section Algebra

variable {R : Type u} {A : Type v} {B : Type w} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B] (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

/-- The coefficient map of the affine contraction, extending the identity of the retained
branch by the constant section on the contracted branch. -/
def branchContractionAlgHom : A →ₐ[R] εA.pullback εB :=
  εA.pullbackLift εB (AlgHom.id R A) ((Algebra.ofId R B).comp εA) (by
    ext a
    simp)

/-- The first projection after the coefficient map is the identity. -/
@[simp]
theorem pullbackFst_comp_branchContractionAlgHom :
    (εA.pullbackFst εB).comp (branchContractionAlgHom εA εB) = AlgHom.id R A := by
  ext a
  simp [branchContractionAlgHom]

/-- The second projection after the coefficient map factors through the augmentation. -/
@[simp]
theorem pullbackSnd_comp_branchContractionAlgHom :
    (εA.pullbackSnd εB).comp (branchContractionAlgHom εA εB) =
      (Algebra.ofId R B).comp εA := by
  ext a
  simp [branchContractionAlgHom]

/-- The first projection splits the contraction's coefficient map. -/
@[simp]
theorem pullbackFst_branchContractionAlgHom_apply (a : A) :
    εA.pullbackFst εB (branchContractionAlgHom εA εB a) = a := by
  simp [branchContractionAlgHom]

/-- The second projection of the coefficient map factors through the augmentation. -/
@[simp]
theorem pullbackSnd_branchContractionAlgHom_apply (a : A) :
    εA.pullbackSnd εB (branchContractionAlgHom εA εB a) = algebraMap R B (εA a) := by
  simp [branchContractionAlgHom]

/-- The image of the augmentation ideal under the coefficient map generates the kernel of
the second projection. -/
@[simp]
theorem map_branchContractionAlgHom_ker :
    Ideal.map (branchContractionAlgHom εA εB : A →+* εA.pullback εB)
        (RingHom.ker (εA : A →+* R)) =
      RingHom.ker (εA.pullbackSnd εB : εA.pullback εB →+* B) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 ?_) ?_
  · intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have ha' : εA a = 0 := RingHom.mem_ker.mp ha
    simp [ha']
  · intro x hx
    have hs : εA.pullbackSnd εB x = 0 := RingHom.mem_ker.mp hx
    have ha : εA (εA.pullbackFst εB x) = 0 := by
      have h := AlgHom.pullback_comm_sq_apply εA εB x
      rw [← AlgHom.pullbackFst_apply εA εB x, ← AlgHom.pullbackSnd_apply εA εB x,
        hs, map_zero] at h
      exact h
    have heq : branchContractionAlgHom εA εB (εA.pullbackFst εB x) = x := by
      apply AlgHom.pullback_ext
      · simp
      · rw [pullbackSnd_branchContractionAlgHom_apply, ha, map_zero, hs]
    rw [← heq]
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr ha)

/-- The second section is the identity on the second branch and constant on the first. -/
def branchSectionB : B →ₐ[R] εA.pullback εB :=
  εA.pullbackLift εB ((Algebra.ofId R A).comp εB) (AlgHom.id R B) (by ext; simp)

/-- The first projection of the second section is the augmentation followed by the unit map. -/
@[simp]
theorem pullbackFst_branchSectionB_apply (b : B) :
    εA.pullbackFst εB (branchSectionB εA εB b) = algebraMap R A (εB b) := by
  simp [branchSectionB]

/-- The second projection splits the second section. -/
@[simp]
theorem pullbackSnd_branchSectionB_apply (b : B) :
    εA.pullbackSnd εB (branchSectionB εA εB b) = b := by
  simp [branchSectionB]

/-- The first projection of the second section factors through the augmentation. -/
@[simp]
theorem pullbackFst_comp_branchSectionB :
    (εA.pullbackFst εB).comp (branchSectionB εA εB) = (Algebra.ofId R A).comp εB := by
  ext b
  simp [branchSectionB]

/-- The second projection after the second section is the identity. -/
@[simp]
theorem pullbackSnd_comp_branchSectionB :
    (εA.pullbackSnd εB).comp (branchSectionB εA εB) = AlgHom.id R B := by
  ext b
  simp [branchSectionB]

/-- The two sections recover a pair up to the common scalar counted twice. -/
theorem branch_decomposition (p : εA.pullback εB) :
    branchContractionAlgHom εA εB p.val.1 + branchSectionB εA εB p.val.2 =
      p + algebraMap R (εA.pullback εB) (εA p.val.1) := by
  apply AlgHom.pullback_ext
  · rw [map_add, map_add, pullbackFst_branchContractionAlgHom_apply,
      pullbackFst_branchSectionB_apply, AlgHom.commutes, pullbackFst_apply,
      ← pullback_comm_sq_apply εA εB p]
  · rw [map_add, map_add, pullbackSnd_branchContractionAlgHom_apply,
      pullbackSnd_branchSectionB_apply, AlgHom.commutes, pullbackSnd_apply, add_comm]

/-- The image of the second augmentation ideal under its branch section is the kernel of the
first projection. -/
@[simp]
theorem map_branchSectionB_ker :
    Ideal.map (branchSectionB εA εB : B →+* εA.pullback εB)
        (RingHom.ker (εB : B →+* R)) =
      RingHom.ker (εA.pullbackFst εB : εA.pullback εB →+* A) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 ?_) ?_
  · intro b hb
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hb' : εB b = 0 := RingHom.mem_ker.mp hb
    simp [hb']
  · intro x hx
    have ha : εA.pullbackFst εB x = 0 := RingHom.mem_ker.mp hx
    have hb : εB (εA.pullbackSnd εB x) = 0 := by
      have h := AlgHom.pullback_comm_sq_apply εA εB x
      rw [← AlgHom.pullbackFst_apply εA εB x, ← AlgHom.pullbackSnd_apply εA εB x,
        ha, map_zero] at h
      exact h.symm
    have heq : branchSectionB εA εB (εA.pullbackSnd εB x) = x := by
      apply AlgHom.pullback_ext
      · rw [pullbackFst_branchSectionB_apply, hb, map_zero, ha]
      · simp
    rw [← heq]
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hb)

end Algebra

end AlgHom
