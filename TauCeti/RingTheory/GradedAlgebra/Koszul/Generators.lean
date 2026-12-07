/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Generators
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Basic

/-!
# The generators of the augmentation ideal of a Koszul algebra

The linear resolution of the right augmentation module gives generators in degree one
for the augmentation ideal. Together with degree zero, these generate the whole algebra,
as in BGS Proposition 2.3.1.
-/

public noncomputable section

namespace TauCeti

open GradedModuleCat

universe uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]

private abbrev oppositeHeadMap (G : InternalGrading k A ℤ) [GradedAlgebra G.piece] :=
  gradedPositiveMulQuotientπ (SetLike.one_mem_graded G.opposite.piece)

private theorem mem_oppositeHeadKernel_piece_iff {G : InternalGrading k A ℤ}
    [GradedAlgebra G.piece] (z : kernelObj (oppositeHeadMap G)) (p : ℤ) :
    z ∈ (kernelObj (oppositeHeadMap G)).grading.piece p ↔ z.val.val ∈ G.opposite.piece p :=
  (InternalGrading.mem_ker_piece _ _).trans (mem_ofIdeal_piece_iff _)

private def oppositeHeadKernelOfMem {G : InternalGrading k A ℤ} [GradedAlgebra G.piece]
    {x : Aᵐᵒᵖ} (hx : x ∈ gradedPositiveMulIdeal G.opposite.piece 1) :
    kernelObj (oppositeHeadMap G) :=
  ⟨⟨x, by simp⟩, by
    rw [LinearMap.mem_ker, oppositeHeadMap, gradedPositiveMulQuotientπ_hom]
    exact (gradedPositiveMulQuotientMk_eq_zero_iff _ _).2 hx⟩

private theorem isGeneratedInDegree_one_of_isRightKoszul (G : InternalGrading k A ℤ)
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) :
    (kernelObj (oppositeHeadMap G)).grading.IsGeneratedInDegree Aᵐᵒᵖ 1 := by
  obtain ⟨r, hr⟩ := h.exists_isLinear
  exact hr.isGeneratedInDegree_one_kernelObj
    (fun p hp => (G.opposite_piece_eq_bot_iff p).2 (h.piece_eq_bot_of_neg p hp))

/-- For a right Koszul algebra, the opposite algebra's augmentation ideal is the left ideal
spanned by the opposite degree-one piece. Equivalently the positive right ideal is generated
by degree one. -/
theorem InternalGrading.IsRightKoszul.gradedPositiveMulIdeal_one_eq_span
    {G : InternalGrading k A ℤ}
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) :
    gradedPositiveMulIdeal G.opposite.piece 1 = Ideal.span (G.opposite.piece 1 : Set Aᵐᵒᵖ) := by
  have hK := isGeneratedInDegree_one_of_isRightKoszul G h
  let K := kernelObj (oppositeHeadMap G)
  let ι : K →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := (Ideal.span {(1 : Aᵐᵒᵖ)}).subtype.comp
    (LinearMap.ker (oppositeHeadMap G).hom).subtype
  apply le_antisymm
  · intro x hx
    let z : K := oppositeHeadKernelOfMem hx
    have hz := (InternalGrading.isGeneratedInDegree_iff _ _).1 hK z
    apply Submodule.span_mono _ (Submodule.apply_mem_span_image_of_mem_span ι hz)
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_oppositeHeadKernel_piece_iff y 1).1 hy
  · apply Ideal.span_le.2
    intro x hx
    simpa using mul_mem_gradedPositiveMulIdeal G.opposite.piece (e := 1) zero_lt_one hx

/-- The degree-zero and degree-one pieces generate a nonnegatively graded right Koszul
algebra as an algebra over the ground ring. This allows a noncentral degree-zero ring. -/
theorem InternalGrading.IsRightKoszul.adjoin_eq_top {G : InternalGrading k A ℤ}
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) :
    Algebra.adjoin k ((G.piece 0 : Set A) ∪ (G.piece 1 : Set A)) = ⊤ := by
  let B := Algebra.adjoin k ((G.piece 0 : Set A) ∪ (G.piece 1 : Set A))
  let K := kernelObj (oppositeHeadMap G)
  let _ := K.gradedSMul
  have hK : K.grading.IsGeneratedInDegree Aᵐᵒᵖ 1 :=
    isGeneratedInDegree_one_of_isRightKoszul G h
  have hnat (n : ℕ) : ∀ x : Aᵐᵒᵖ, x ∈ G.opposite.piece n → x.unop ∈ B := by
    induction n with
    | zero =>
      exact fun x hx => Algebra.subset_adjoin (Or.inl ((G.mem_opposite_piece_iff _ _).1 hx))
    | succ n ih =>
      intro x hx
      let z : K := oppositeHeadKernelOfMem (x := x) (by
        simpa using mul_mem_gradedPositiveMulIdeal G.opposite.piece (e := 1)
          (by positivity : (0 : ℤ) < (n.succ : ℤ)) hx)
      have hz : z ∈ K.grading.piece ((n : ℤ) + 1) := (mem_oppositeHeadKernel_piece_iff z _).2 hx
      rw [hK.piece_add_eq_smul G.opposite.piece] at hz
      -- Use the lift z of x as the induction variable in its span.
      change ((z.val.val : Aᵐᵒᵖ).unop) ∈ B
      refine Submodule.smul_induction_on hz (fun a ha y hy => ?_) (fun a b ha hb => ?_)
      · -- The kernel inherits left multiplication in the opposite, which unop reverses.
        rw [Submodule.coe_smul, Submodule.coe_smul, smul_eq_mul, MulOpposite.unop_mul]
        exact B.mul_mem (Algebra.subset_adjoin (Or.inr ((G.mem_opposite_piece_iff _ _).1
          ((mem_oppositeHeadKernel_piece_iff y 1).1 hy)))) (ih a ha)
      · exact B.add_mem ha hb
  refine top_unique fun x hx => ?_
  clear hx
  change x ∈ B
  induction x using DirectSum.Decomposition.inductionOn G.piece with
  | zero => exact B.zero_mem
  | add x y hx hy => exact B.add_mem hx hy
  | @homogeneous p x =>
    rcases lt_or_ge p 0 with hp | hp
    · have hx := (Submodule.eq_bot_iff _).1 (h.piece_eq_bot_of_neg p hp) _ x.prop
      simpa only [hx] using B.zero_mem
    · lift p to ℕ using hp
      exact hnat p (MulOpposite.op x.val) ((G.op_mem_opposite_piece_iff _ _).2 x.prop)

end TauCeti
