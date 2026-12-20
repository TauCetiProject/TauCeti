/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Noetherian homogeneous pieces over the degree-zero semiring

Suppose the homogeneous ideals of a graded commutative semiring satisfy the ascending chain
condition. Each piece whose degree is add-right-regular is then a Noetherian module over the
degree-zero part, and hence is finitely generated. In particular, this holds for every piece of
a grading by a right-cancellative monoid, including every group grading. The degree-zero
semiring is Noetherian for any grading monoid.

The key extension-contraction statement is that a submodule of one piece is recovered from
the ideal it generates in the ambient semiring. This gives an order embedding into the
homogeneous ideals. No finite-generation assumption on the grading monoid is needed.

## Main results

* `TauCeti.GradedAlgebra.coe_mem_ideal_span_image_iff`: extension followed by contraction
  recovers a submodule of a piece with add-right-regular degree.
* `TauCeti.GradedAlgebra.spanIdealOrderEmbedding`: extension as an order embedding into the
  homogeneous ideals.
* `TauCeti.GradedAlgebra.isNoetherian_gradeZeroSubmodule`: ACC on homogeneous ideals makes
  every piece of a right-cancellative grading Noetherian over degree zero.
* `TauCeti.GradedAlgebra.isNoetherianRing_gradeZero`: ACC on homogeneous ideals makes the
  degree-zero semiring Noetherian.

These are the homogeneous-piece reductions in the proof of Lemma 2.4 of H. Brenner and
S. Schröer, *Ample families, multihomogeneous spectra, and algebraization of formal schemes*,
[arXiv:math/0012082](https://arxiv.org/abs/math/0012082), extended here to commutative semirings.
-/

public section

open DirectSum

namespace HomogeneousIdeal

variable {ι A σ : Type*} [AddMonoid ι] [DecidableEq ι] [Semiring A]
  [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]

/-- The homogeneous ideals of a Noetherian semiring satisfy the ascending chain condition. -/
instance wellFoundedGT [IsNoetherianRing A] : WellFoundedGT (HomogeneousIdeal 𝒜) :=
  (OrderEmbedding.ofMapLEIff (HomogeneousIdeal.toIdeal : HomogeneousIdeal 𝒜 → Ideal A)
    (fun _ _ ↦ Iff.rfl)).wellFoundedGT

end HomogeneousIdeal

namespace TauCeti.GradedAlgebra

variable {ι A σ : Type*} [CommSemiring A] [SetLike σ A] [AddSubmonoidClass σ A]

section AddMonoid

variable [AddMonoid ι] [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜]

/-- A degree-zero submodule of a piece whose degree is add-right-regular is recovered by
intersecting that piece with the ideal it generates in the ambient semiring. -/
@[simp]
theorem coe_mem_ideal_span_image_iff (i : ι) (hi : IsAddRightRegular i)
    (P : Submodule (𝒜 0) (gradeZeroSubmodule 𝒜 i)) (x : gradeZeroSubmodule 𝒜 i) :
    (x : A) ∈ Ideal.span ((↑) '' (P : Set (gradeZeroSubmodule 𝒜 i))) ↔ x ∈ P := by
  constructor
  · intro hx
    obtain ⟨s, hs, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun A).mp hx
    have hproj (a : A) (b : gradeZeroSubmodule 𝒜 i) :
        GradedRing.proj 𝒜 i (a * b) = (decompose 𝒜 a 0 : A) * b := by
      rw [GradedRing.proj_apply, decompose_mul,
        decompose_of_mem 𝒜 ((mem_gradeZeroSubmodule 𝒜).mp b.property)]
      exact coe_mul_of_apply_aux _ _ _ fun j ↦
        ⟨fun h ↦ hi (h.trans (zero_add i).symm), fun h ↦ h ▸ zero_add i⟩
    -- In degree `i`, only the degree-zero components of the coefficients contribute.
    have hsum : (∑ j : s, (decompose 𝒜 (c j) 0) • j.val : gradeZeroSubmodule 𝒜 i) = x := by
      apply Subtype.ext
      have h := congrArg (GradedRing.proj 𝒜 i) hc
      simpa only [map_sum, hproj, GradedRing.proj_apply,
        decompose_of_mem_same 𝒜 ((mem_gradeZeroSubmodule 𝒜).mp x.property),
        Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
        SetLike.GradeZero.algebraMap_apply, Algebra.algebraMap_self_apply] using h
    rw [← hsum]
    exact P.sum_mem fun j _ ↦ P.smul_mem _ (hs j.property)
  · intro hx
    exact Ideal.subset_span ⟨x, hx, rfl⟩

/-- Extension to the ambient semiring embeds the submodules of a piece with add-right-regular
degree into the homogeneous ideals, with their inclusion orders. -/
def spanIdealOrderEmbedding (i : ι) (hi : IsAddRightRegular i) :
    Submodule (𝒜 0) (gradeZeroSubmodule 𝒜 i) ↪o HomogeneousIdeal 𝒜 :=
  OrderEmbedding.ofMapLEIff
    (fun P ↦ ⟨Ideal.span ((↑) '' (P : Set (gradeZeroSubmodule 𝒜 i))),
      Ideal.homogeneous_span 𝒜 _ (by
        rintro _ ⟨x, _, rfl⟩
        exact ⟨i, (mem_gradeZeroSubmodule 𝒜).mp x.property⟩)⟩)
    (by
      intro P Q
      constructor
      · intro h x hx
        apply (coe_mem_ideal_span_image_iff 𝒜 i hi Q x).mp
        exact h (Ideal.subset_span ⟨x, hx, rfl⟩)
      · intro h
        exact Ideal.span_mono (Set.image_mono h))

/-- The ideal underlying extension is generated by the ambient images of the submodule. -/
@[simp]
theorem toIdeal_spanIdealOrderEmbedding (i : ι) (hi : IsAddRightRegular i)
    (P : Submodule (𝒜 0) (gradeZeroSubmodule 𝒜 i)) :
    (spanIdealOrderEmbedding 𝒜 i hi P).toIdeal =
      Ideal.span ((↑) '' (P : Set (gradeZeroSubmodule 𝒜 i))) :=
  (rfl)

/-- ACC on homogeneous ideals makes a piece with add-right-regular degree Noetherian over
the degree-zero semiring. -/
theorem isNoetherian_gradeZeroSubmodule_of_isAddRightRegular
    [WellFoundedGT (HomogeneousIdeal 𝒜)] (i : ι) (hi : IsAddRightRegular i) :
    IsNoetherian (𝒜 0) (gradeZeroSubmodule 𝒜 i) :=
  isNoetherian_mk (spanIdealOrderEmbedding 𝒜 i hi).wellFoundedGT

/-- The degree-zero part of a commutative graded semiring with ACC on homogeneous ideals is
Noetherian. No cancellation assumption on the degree monoid is required. -/
theorem isNoetherianRing_gradeZero [WellFoundedGT (HomogeneousIdeal 𝒜)] :
    IsNoetherianRing (𝒜 0) := by
  have := isNoetherian_gradeZeroSubmodule_of_isAddRightRegular 𝒜 0 isAddRegular_zero.right
  let f : (𝒜 0) →ₗ[𝒜 0] gradeZeroSubmodule 𝒜 0 :=
    { toFun := fun x ↦ ⟨x, (mem_gradeZeroSubmodule 𝒜).mpr x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine isNoetherian_of_injective f ?_
  intro x y h
  exact Subtype.ext (congrArg (fun z : gradeZeroSubmodule 𝒜 0 ↦ (z : A)) h)

end AddMonoid

variable [AddRightCancelMonoid ι] [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜]

/-- For a right-cancellative grading with ACC on homogeneous ideals, each piece is Noetherian
over degree zero. In particular, Mathlib's `IsNoetherian.finite` gives its finite generation. -/
instance isNoetherian_gradeZeroSubmodule [WellFoundedGT (HomogeneousIdeal 𝒜)] (i : ι) :
    IsNoetherian (𝒜 0) (gradeZeroSubmodule 𝒜 i) :=
  isNoetherian_gradeZeroSubmodule_of_isAddRightRegular 𝒜 i (fun _ _ h ↦ add_right_cancel h)

end TauCeti.GradedAlgebra
