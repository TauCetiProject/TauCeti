/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# The generators of the augmentation ideal of a Koszul algebra

BGS Proposition 2.3.1 is the generation step in quadraticity. The long exact Ext sequence
for the regular quotient turns off-diagonal vanishing of Ext in degree one into concentration
of the head of the augmentation ideal. Graded Nakayama then generates the ideal in degree one.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian GradedModuleCat
open scoped Pointwise

universe uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

private abbrev headMap (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] :=
  gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜)

private theorem headMap_eq_zero_iff (y : Ideal.span {(1 : A)}) :
    (headMap 𝒜).hom y = 0 ↔ (y : A) ∈ gradedPositiveMulIdeal 𝒜 1 := by
  rw [headMap, gradedPositiveMulQuotientπ_hom, gradedPositiveMulQuotientMk_eq_zero_iff]

private theorem mem_kernelObj_piece_iff (z : kernelObj (headMap 𝒜)) (p : ℤ) :
    z ∈ (kernelObj (headMap 𝒜)).grading.piece p ↔ z.val.val ∈ 𝒜 p :=
  (InternalGrading.mem_ker_piece _ _).trans (mem_ofIdeal_piece_iff _)

private def kernelObjOfMem {x : A} (hx : x ∈ gradedPositiveMulIdeal 𝒜 1) :
    kernelObj (headMap 𝒜) :=
  ⟨⟨x, by simp⟩, (headMap_eq_zero_iff _).2 hx⟩

private theorem headKernel_piece_eq_bot (hneg : ∀ p < 0, 𝒜 p = ⊥) {p : ℤ} (hp : p ≤ 0) :
    (kernelObj (headMap 𝒜)).grading.piece p = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hmem := (mem_kernelObj_piece_iff x p).1 hx
  have hk := (headMap_eq_zero_iff x.val).1 x.prop
  have hz := decompose_eq_zero_of_mem_gradedPositiveMulIdeal hneg (SetLike.one_mem_graded 𝒜) hk hp
  exact Subtype.ext (Subtype.ext (by
    -- Both subtype inclusions preserve zero in the ambient algebra.
    change x.val.val = 0
    simpa only [DirectSum.decompose_of_mem_same 𝒜 hmem] using hz))

private theorem headKernel_shortExact :
    (ShortComplex.mk (kernelι (headMap 𝒜)) (headMap 𝒜) (kernelι_comp _)).ShortExact := by
  refine ShortComplex.ShortExact.mk' (exact_iff.2 ?_) ((GradedModuleCat.mono_iff_injective _).2 ?_)
    ((GradedModuleCat.epi_iff_surjective _).2 (by
      simpa only [headMap, gradedPositiveMulQuotientπ_hom] using
        gradedPositiveMulQuotientMk_surjective (SetLike.one_mem_graded 𝒜)))
  · -- The short complex uses the underlying linear maps of the two displayed arrows.
    change Function.Exact (kernelι (headMap 𝒜)).hom (headMap 𝒜).hom
    rw [hom_kernelι]
    exact LinearMap.exact_subtype_ker_map _
  · -- Its first arrow is the inclusion of the linear kernel.
    change Function.Injective (kernelι (headMap 𝒜)).hom
    rw [hom_kernelι]
    exact Subtype.val_injective

/-- If the regular head has a linear resolution, the kernel of the regular quotient is
generated in internal degree one. -/
theorem GradedProjectiveResolution.IsLinear.isGeneratedInDegree_one_kernelObj
    (hneg : ∀ p < 0, 𝒜 p = ⊥)
    {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜
      (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)).grading} (hr : r.IsLinear) :
    (kernelObj (gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜))).grading.IsGeneratedInDegree
      A 1 := by
  let := HasExt.standard (GradedModuleCat.{uA} 𝒜)
  let K := kernelObj (headMap 𝒜)
  let _ := K.gradedSMul
  change K.grading.IsGeneratedInDegree A 1
  refine (K.grading.isGeneratedInDegree_iff_piece_le_positive_smul_top 𝒜
    hneg 0 (fun _ hp => headKernel_piece_eq_bot hneg hp.le) 1).2 fun p hp => ?_
  by_cases hp₀ : p = 0
  · subst p
    rw [headKernel_piece_eq_bot hneg le_rfl]
    exact bot_le
  apply K.piece_le_positive_smul_top_of_subsingleton_hom hneg
  let N := K.degreeQuotient p
  have hN := fun q hq => K.degreeQuotient_piece_eq_bot (p := p) (q := q) hq
  have := hr.subsingleton_ext_of_ne p hN 1 (by exact_mod_cast hp.symm)
  refine subsingleton_of_forall_eq 0 fun f => ?_
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ headKernel_shortExact N
    (Ext.mk₀ f) (show 1 + 0 = 1 by rfl) (Subsingleton.elim _ _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective z
  have hzero : g = 0 := by
    let e := ofIdealSpanSingletonHomEquiv IsIdempotentElem.one (SetLike.one_mem_graded 𝒜)
      (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, SetLike.one_mem_graded 𝒜⟩) N
    apply e.injective
    have h0 : (1 : A) • N.grading.piece 0 = ⊥ := by simpa only [one_smul] using hN 0 (Ne.symm hp₀)
    rw [map_zero]
    exact Subtype.ext ((Submodule.eq_bot_iff _).1 h0 _ (e g).property)
  simpa [hzero, Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] using hz.symm

private theorem isGeneratedInDegree_one_of_isRightKoszul (G : InternalGrading k A ℤ)
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) :
    (kernelObj (headMap G.opposite.piece)).grading.IsGeneratedInDegree Aᵐᵒᵖ 1 := by
  obtain ⟨r, hr⟩ := h.exists_isLinear
  exact hr.isGeneratedInDegree_one_kernelObj
    (fun p hp => (G.opposite_piece_eq_bot_iff p).2 (h.piece_eq_bot_of_neg p hp))

/-- For a right Koszul algebra, the opposite algebra's augmentation ideal is the left ideal
spanned by the opposite degree-one piece. Equivalently the positive right ideal is generated
by degree one. -/
theorem InternalGrading.IsRightKoszul.gradedPositiveMulIdeal_one_eq_span
    (G : InternalGrading k A ℤ)
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) :
    gradedPositiveMulIdeal G.opposite.piece 1 = Ideal.span (G.opposite.piece 1 : Set Aᵐᵒᵖ) := by
  have hK := isGeneratedInDegree_one_of_isRightKoszul G h
  let K := kernelObj (headMap G.opposite.piece)
  let ι : K →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := (Ideal.span {(1 : Aᵐᵒᵖ)}).subtype.comp
    (LinearMap.ker (headMap G.opposite.piece).hom).subtype
  apply le_antisymm
  · intro x hx
    let z : K := kernelObjOfMem hx
    have hz := (InternalGrading.isGeneratedInDegree_iff _ _).1 hK z
    apply Submodule.span_mono _ (Submodule.apply_mem_span_image_of_mem_span ι hz)
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_kernelObj_piece_iff y 1).1 hy
  · apply Ideal.span_le.2
    intro x hx
    simpa using mul_mem_gradedPositiveMulIdeal G.opposite.piece (e := 1) zero_lt_one hx

/-- The degree-zero and degree-one pieces generate a nonnegatively graded right Koszul
algebra as an algebra over the ground ring. This allows a noncentral degree-zero ring. -/
theorem InternalGrading.IsRightKoszul.adjoin_eq_top (G : InternalGrading k A ℤ)
    [GradedAlgebra G.piece] (h : G.IsRightKoszul) :
    Algebra.adjoin k ((G.piece 0 : Set A) ∪ (G.piece 1 : Set A)) = ⊤ := by
  let B := Algebra.adjoin k ((G.piece 0 : Set A) ∪ (G.piece 1 : Set A))
  let K := kernelObj (headMap G.opposite.piece)
  let _ := K.gradedSMul
  have hK : K.grading.IsGeneratedInDegree Aᵐᵒᵖ 1 :=
    isGeneratedInDegree_one_of_isRightKoszul G h
  have hnat (n : ℕ) : ∀ x : Aᵐᵒᵖ, x ∈ G.opposite.piece n → x.unop ∈ B := by
    induction n with
    | zero =>
      exact fun x hx => Algebra.subset_adjoin (Or.inl ((G.mem_opposite_piece_iff _ _).1 hx))
    | succ n ih =>
      intro x hx
      let z : K := kernelObjOfMem (x := x) (by
        simpa using mul_mem_gradedPositiveMulIdeal G.opposite.piece (e := 1)
          (by positivity : (0 : ℤ) < (n.succ : ℤ)) hx)
      have hz : z ∈ K.grading.piece ((n : ℤ) + 1) := (mem_kernelObj_piece_iff z _).2 hx
      rw [hK.piece_add_eq_smul G.opposite.piece] at hz
      -- Use the lift z of x as the induction variable in its span.
      change ((z.val.val : Aᵐᵒᵖ).unop) ∈ B
      refine Submodule.smul_induction_on hz (fun a ha y hy => ?_) (fun a b ha hb => ?_)
      · -- The kernel inherits left multiplication in the opposite, which unop reverses.
        change y.val.val.unop * a.unop ∈ B
        exact B.mul_mem (Algebra.subset_adjoin (Or.inr ((G.mem_opposite_piece_iff _ _).1
          ((mem_kernelObj_piece_iff y 1).1 hy)))) (ih a ha)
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
