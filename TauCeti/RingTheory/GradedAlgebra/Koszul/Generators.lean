/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.Algebra.Homology.Ext.Presentation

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

private theorem headKernel_piece_eq_bot (hneg : ∀ p < 0, 𝒜 p = ⊥) {p : ℤ} (hp : p ≤ 0) :
    (kernelObj (headMap 𝒜)).grading.piece p = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hmem := (mem_ofIdeal_piece_iff _).1 ((InternalGrading.mem_ker_piece _ _).1 hx)
  have hker := x.prop
  change (gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜)).hom x.val = 0 at hker
  have hmk := (LinearMap.congr_fun (gradedPositiveMulQuotientπ_hom
    (SetLike.one_mem_graded 𝒜)) x.val).symm.trans hker
  have hk := (gradedPositiveMulQuotientMk_eq_zero_iff (SetLike.one_mem_graded 𝒜) x.val).1 hmk
  have hz := decompose_eq_zero_of_mem_gradedPositiveMulIdeal hneg (SetLike.one_mem_graded 𝒜) hk hp
  exact Subtype.ext (Subtype.ext (by
    change ((x.val : Ideal.span {(1 : A)}) : A) = 0
    simpa only [DirectSum.decompose_of_mem_same 𝒜 hmem] using hz))

private theorem headKernel_shortExact :
    (ShortComplex.mk (kernelι (headMap 𝒜)) (headMap 𝒜) (kernelι_comp _)).ShortExact := by
  refine ShortComplex.ShortExact.mk' (exact_iff.2 ?_) ((GradedModuleCat.mono_iff_injective _).2 ?_)
    ((GradedModuleCat.epi_iff_surjective _).2 (by
      simpa only [headMap, gradedPositiveMulQuotientπ_hom] using
        gradedPositiveMulQuotientMk_surjective (SetLike.one_mem_graded 𝒜)))
  · change Function.Exact (kernelι (headMap 𝒜)).hom (headMap 𝒜).hom
    rw [hom_kernelι]
    exact LinearMap.exact_subtype_ker_map _
  · change Function.Injective (kernelι (headMap 𝒜)).hom
    rw [hom_kernelι]
    exact Subtype.val_injective

/-- If the regular head has a linear resolution, the kernel of the regular quotient is
generated in internal degree one. -/
theorem isGeneratedInDegree_one_headKernel (hneg : ∀ p < 0, 𝒜 p = ⊥)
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

/-- For a right Koszul algebra, the opposite algebra's augmentation ideal is the left ideal
spanned by the opposite degree-one piece. Equivalently the positive right ideal is generated
by degree one. -/
theorem InternalGrading.IsRightKoszul.augmentationIdeal_eq_span (G : InternalGrading k A ℤ)
    [GradedAlgebra G.piece] (hneg : ∀ p < 0, G.piece p = ⊥) (h : G.IsRightKoszul) :
    gradedPositiveMulIdeal G.opposite.piece 1 = Ideal.span (G.opposite.piece 1 : Set Aᵐᵒᵖ) := by
  obtain ⟨r, hr⟩ := h
  have hK := isGeneratedInDegree_one_headKernel (fun p hp => by simp [hneg p hp]) hr
  let K := kernelObj (headMap G.opposite.piece)
  let ι : K →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := (Ideal.span {(1 : Aᵐᵒᵖ)}).subtype.comp
    (LinearMap.ker (headMap G.opposite.piece).hom).subtype
  apply le_antisymm
  · intro x hx
    let y : Ideal.span {(1 : Aᵐᵒᵖ)} := ⟨x, by simp⟩
    let z : K := ⟨y, by
      change (gradedPositiveMulQuotientπ (SetLike.one_mem_graded G.opposite.piece)).hom y = 0
      rw [gradedPositiveMulQuotientπ_hom, gradedPositiveMulQuotientMk_eq_zero_iff]
      exact hx⟩
    have hz := (InternalGrading.isGeneratedInDegree_iff _ _).1 hK z
    apply Submodule.span_mono _ (Submodule.apply_mem_span_image_of_mem_span ι hz)
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_ofIdeal_piece_iff _).1 ((InternalGrading.mem_ker_piece _ _).1 hy)
  · apply Ideal.span_le.2
    intro x hx
    simpa using mul_mem_gradedPositiveMulIdeal G.opposite.piece (e := 1) zero_lt_one hx

/-- The degree-zero and degree-one pieces generate a nonnegatively graded right Koszul
algebra as an algebra over the ground ring. This allows a noncentral degree-zero ring. -/
theorem InternalGrading.IsRightKoszul.adjoin_eq_top (G : InternalGrading k A ℤ)
    [GradedAlgebra G.piece] (hneg : ∀ p < 0, G.piece p = ⊥) (h : G.IsRightKoszul) :
    Algebra.adjoin k ((G.piece 0 : Set A) ∪ (G.piece 1 : Set A)) = ⊤ := by
  let B := Algebra.adjoin k ((G.piece 0 : Set A) ∪ (G.piece 1 : Set A))
  obtain ⟨r, hr⟩ := h
  let K := kernelObj (headMap G.opposite.piece)
  let _ := K.gradedSMul
  have hK : K.grading.IsGeneratedInDegree Aᵐᵒᵖ 1 :=
    isGeneratedInDegree_one_headKernel (fun p hp => by simp [hneg p hp]) hr
  have hnat (n : ℕ) : ∀ x : Aᵐᵒᵖ, x ∈ G.opposite.piece n → x.unop ∈ B := by
    induction n with
    | zero =>
      exact fun x hx => Algebra.subset_adjoin (Or.inl ((G.mem_opposite_piece_iff _ _).1 hx))
    | succ n ih =>
      intro x hx
      let y : Ideal.span {(1 : Aᵐᵒᵖ)} := ⟨x, by simp⟩
      let z : K := ⟨y, by
        change (gradedPositiveMulQuotientπ (SetLike.one_mem_graded G.opposite.piece)).hom y = 0
        rw [gradedPositiveMulQuotientπ_hom, gradedPositiveMulQuotientMk_eq_zero_iff]
        simpa using mul_mem_gradedPositiveMulIdeal G.opposite.piece (e := 1)
          (by positivity : (0 : ℤ) < (n.succ : ℤ)) hx⟩
      have hz : z ∈ K.grading.piece ((n : ℤ) + 1) := (InternalGrading.mem_ker_piece _ _).2
        ((mem_ofIdeal_piece_iff _).2 hx)
      rw [hK.piece_add_eq_smul G.opposite.piece] at hz
      change ((z.val.val : Aᵐᵒᵖ).unop) ∈ B
      refine Submodule.smul_induction_on hz (fun a ha y hy => ?_) (fun a b ha hb => ?_)
      · change y.val.val.unop * a.unop ∈ B
        exact B.mul_mem (Algebra.subset_adjoin (Or.inr ((G.mem_opposite_piece_iff _ _).1
          ((mem_ofIdeal_piece_iff _).1 ((InternalGrading.mem_ker_piece _ _).1 hy))))) (ih a ha)
      · exact B.add_mem ha hb
  refine top_unique fun x hx => ?_
  clear hx
  change x ∈ B
  induction x using DirectSum.Decomposition.inductionOn G.piece with
  | zero => exact B.zero_mem
  | add x y hx hy => exact B.add_mem hx hy
  | @homogeneous p x =>
    rcases lt_or_ge p 0 with hp | hp
    · have hx := (Submodule.eq_bot_iff _).1 (hneg p hp) _ x.prop
      simpa only [hx] using B.zero_mem
    · lift p to ℕ using hp
      exact hnat p (MulOpposite.op x.val) ((G.op_mem_opposite_piece_iff _ _).2 x.prop)

end TauCeti
