/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.GradedSimple

/-!
# Graded Yoneda classes of arrows in a path algebra

The first-arrow resolution sends the projection onto the summand for an arrow `i ⟶ j`,
followed by the shifted vertex quotient, to an extension from `Sᵢ` to `Sⱼ{1}`, where `Sᵢ`
is the vertex head (simple over a field). The classes of the arrows `i ⟶ j` form a basis of
`Ext¹(Sᵢ, Sⱼ{1})` over any commutative coefficient ring, so each of them is nonzero when the ring
is nontrivial. The product for consecutive arrows vanishes because the source vertex head has
projective dimension at most one. Graded composition shifts the class of the second arrow by
one.

## Main definitions

* `TauCeti.PathAlgebra.gradedArrowExtClass`: the Yoneda class of an arrow.
* `TauCeti.PathAlgebra.arrowSummandProjectionBasis`: the projections of the arrows `i ⟶ j`, as a
  basis of the graded maps from the first term of the resolution of `Sᵢ` to `Sⱼ{1}`.
* `TauCeti.PathAlgebra.gradedArrowExtClassBasis`: the Yoneda classes of the arrows `i ⟶ j`, as a
  basis of `Ext¹(Sᵢ, Sⱼ{1})`.

## References

* I. Assem, D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I*, Chapter III, Sections 2--3, for the projective resolution of a vertex simple and
  the count of arrows by `Ext¹`.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

open CategoryTheory CategoryTheory.Abelian

universe t u v w

variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

attribute [local instance] integerGradedAlgebra

/-- Projection onto the summand of the specified arrow, followed by the shifted vertex quotient. -/
def arrowSummandProjection {i j : Q} (a : i ⟶ j) :
    gradedArrowSum k Q i ⟶ (gradedVertexSimple k Q j).shiftObj 1 :=
  let projection : gradedArrowSum k Q i ⟶ gradedArrowSummand k Q i ⟨j, a⟩ :=
    GradedModuleCat.ofHom
      (DirectSum.component (pathAlgebra k Q) _ (fun b => gradedArrowSummand k Q i b) ⟨j, a⟩) <|
      LinearMap.isHomogeneous_def.2 fun _ _ hx => by
        rw [add_zero, ← DirectSum.apply_eq_component]
        exact (GradedModuleCat.mem_coproductCofan_pt_piece_iff (gradedArrowSummand k Q i)).mp hx
          ⟨j, a⟩
  projection ≫ (GradedModuleCat.shiftFunctor 1).map (gradedVertexProjectiveToSimple k Q j)

/-- The projection followed by the vertex quotient applies the quotient map to the arrow
coordinate. -/
@[simp]
theorem arrowSummandProjection_hom_apply {i j : Q} (a : i ⟶ j) (x : gradedArrowSum k Q i) :
    (arrowSummandProjection k a).hom x = (gradedVertexProjectiveToSimple k Q j).hom (x ⟨j, a⟩) := by
  simp only [arrowSummandProjection, GradedModuleCat.hom_comp, LinearMap.comp_apply,
    GradedModuleCat.hom_shiftFunctor_map, ← DirectSum.apply_eq_component]

/-- On the summand indexed by the chosen arrow, the projection is the shifted vertex quotient. -/
theorem arrowSummandProjection_hom_apply_of {i j : Q} [DecidableEq ((l : Q) × (i ⟶ l))]
    (a : i ⟶ j) (x : gradedArrowSummand k Q i ⟨j, a⟩) :
    (arrowSummandProjection k a).hom
      (DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨j, a⟩ x) =
        (gradedVertexProjectiveToSimple k Q j).hom x := by
  rw [arrowSummandProjection_hom_apply, DirectSum.of_eq_same]

/-- Every element of the shifted vertex head is the image of an element of the arrow summand. -/
theorem arrowSummandProjection_surjective {i j : Q} (a : i ⟶ j) :
    Function.Surjective (arrowSummandProjection k a).hom := by
  classical
  intro y
  obtain ⟨x, hx⟩ := (GradedModuleCat.epi_iff_surjective
    (gradedVertexProjectiveToSimple k Q j)).mp inferInstance y
  exact ⟨DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨j, a⟩ x,
    (arrowSummandProjection_hom_apply_of k a x).trans hx⟩

/-- The projection for `a` sends the generator of its own summand to the generator of `Sⱼ{1}`. -/
theorem arrowSummandProjection_hom_apply_of_gradedVertexProjectiveGenerator {i j : Q}
    [DecidableEq ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    (arrowSummandProjection k a).hom
      (DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨j, a⟩
        (gradedVertexProjectiveGenerator k Q j)) = gradedVertexSimpleGenerator k Q j := by
  rw [arrowSummandProjection_hom_apply_of,
    gradedVertexProjectiveToSimple_hom_gradedVertexProjectiveGenerator]

/-- The projection for `a` kills the summands of the other arrows. -/
theorem arrowSummandProjection_hom_apply_of_ne {i j : Q} [DecidableEq ((l : Q) × (i ⟶ l))]
    (a : i ⟶ j) {b : (l : Q) × (i ⟶ l)} (hb : b ≠ ⟨j, a⟩) (x : gradedArrowSummand k Q i b) :
    (arrowSummandProjection k a).hom
      (DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) b x) = 0 := by
  rw [arrowSummandProjection_hom_apply, DirectSum.of_eq_of_ne _ _ _ hb.symm, map_zero]

section Basis

variable (i j : Q)

/-- The coordinates of a graded map `⨁_{a : i ⟶ l} (kQ eₗ){1} ⟶ Sⱼ{1}`: its values on the
generators of the summands of the arrows `i ⟶ j`, as multiples of the generator of `Sⱼ`.

The shift `Sⱼ{1}` changes only the grading, so its elements are those of `Sⱼ`, with the same module
structure. -/
private def arrowSumHomCoord :
    (gradedArrowSum k Q i ⟶ (gradedVertexSimple k Q j).shiftObj 1) →ₗ[k] ((i ⟶ j) → k) :=
  letI := Classical.decEq ((l : Q) × (i ⟶ l))
  -- Lemmas about `Sⱼ` are applied to elements of `Sⱼ{1}` by `exact`, here and in the proofs below:
  -- `rw` does not see through the shift.
  { toFun f a := gradedVertexSimpleEquiv k Q j
      (f.hom (DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨j, a⟩
        (gradedVertexProjectiveGenerator k Q j)))
    map_add' f g := funext fun a => by
      rw [GradedModuleCat.hom_add, LinearMap.add_apply]
      exact map_add _ _ _
    map_smul' c f := funext fun a => by
      rw [GradedModuleCat.hom_smul, LinearMap.smul_apply]
      exact map_smul _ _ _ }

variable {i j}

private theorem arrowSumHomCoord_apply [DecidableEq ((l : Q) × (i ⟶ l))]
    (f : gradedArrowSum k Q i ⟶ (gradedVertexSimple k Q j).shiftObj 1) (a : i ⟶ j) :
    arrowSumHomCoord k i j f a = gradedVertexSimpleEquiv k Q j
      (f.hom (DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨j, a⟩
        (gradedVertexProjectiveGenerator k Q j))) := by
  -- `arrowSumHomCoord` is built with the classical decidable equality on the arrows out of `i`.
  obtain rfl := Subsingleton.elim ‹DecidableEq ((l : Q) × (i ⟶ l))› (Classical.decEq _)
  rfl

private theorem arrowSumHomCoord_arrowSummandProjection [DecidableEq (i ⟶ j)] (a : i ⟶ j) :
    arrowSumHomCoord k i j (arrowSummandProjection k a) = Pi.single a 1 := by
  classical
  funext b
  rw [arrowSumHomCoord_apply]
  rcases eq_or_ne b a with rfl | hb
  · rw [Pi.single_eq_same, arrowSummandProjection_hom_apply_of_gradedVertexProjectiveGenerator,
      gradedVertexSimpleEquiv_gradedVertexSimpleGenerator]
  · rw [Pi.single_eq_of_ne hb,
      arrowSummandProjection_hom_apply_of_ne k a (b := ⟨j, b⟩) (by simpa using hb)]
    exact map_zero _ -- the zero of `Sⱼ{1}` is that of `Sⱼ`

private theorem bijective_arrowSumHomCoord [Finite (i ⟶ j)] :
    Function.Bijective (arrowSumHomCoord k i j) := by
  classical
  have := Fintype.ofFinite (i ⟶ j)
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => gradedArrowSum_hom_ext fun ⟨l, b⟩ => ?_,
    fun c => ⟨∑ a, c a • arrowSummandProjection k a, ?_⟩⟩
  · rw [GradedModuleCat.hom_zero, LinearMap.zero_apply]
    rcases eq_or_ne l j with rfl | hl
    · have h := congrFun hf b
      rw [arrowSumHomCoord_apply, Pi.zero_apply] at h
      -- The value of `f` is an element of `Sⱼ{1}`, hence of `Sⱼ`.
      exact (LinearEquiv.map_eq_zero_iff _).1 h
    · -- The generator of the summand of `b : i ⟶ l` is fixed by `eₗ`, which kills `Sⱼ`, and
      -- hence `Sⱼ{1}`.
      have h : (vertexIdempotent k l : pathAlgebra k Q) •
          DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨l, b⟩
            (gradedVertexProjectiveGenerator k Q l) =
          DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨l, b⟩
            (gradedVertexProjectiveGenerator k Q l) := by
        rw [← DirectSum.of_smul, vertexIdempotent_smul_gradedVertexProjectiveGenerator]
      rw [← h, map_smul]
      exact vertexIdempotent_smul_gradedVertexSimple_of_ne k Q hl _
  · simp only [map_sum, map_smul, arrowSumHomCoord_arrowSummandProjection]
    exact (pi_eq_sum_univ' c).symm

variable (i j) in
/-- **The projections of the arrows `i ⟶ j` form a basis** of the graded maps from the first term
`⨁_{a : i ⟶ l} (kQ eₗ){1}` of the first-arrow resolution to `Sⱼ{1}`. -/
def arrowSummandProjectionBasis [Finite (i ⟶ j)] :
    Module.Basis (i ⟶ j) k (gradedArrowSum k Q i ⟶ (gradedVertexSimple k Q j).shiftObj 1) :=
  .ofEquivFun (LinearEquiv.ofBijective _ (bijective_arrowSumHomCoord k))

/-- The basis vector of an arrow is its projection. -/
@[simp]
theorem arrowSummandProjectionBasis_apply [Finite (i ⟶ j)] (a : i ⟶ j) :
    arrowSummandProjectionBasis k i j a = arrowSummandProjection k a := by
  classical
  rw [arrowSummandProjectionBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq,
    LinearEquiv.ofBijective_apply, arrowSumHomCoord_arrowSummandProjection]

/-- The coordinate of a graded map at an arrow `a : i ⟶ j` is the coordinate in `Sⱼ` of its value on
the generator of the summand of `a`. -/
@[simp]
theorem arrowSummandProjectionBasis_repr_apply [Finite (i ⟶ j)]
    [DecidableEq ((l : Q) × (i ⟶ l))]
    (f : gradedArrowSum k Q i ⟶ (gradedVertexSimple k Q j).shiftObj 1) (a : i ⟶ j) :
    (arrowSummandProjectionBasis k i j).repr f a = gradedVertexSimpleEquiv k Q j
      (f.hom (DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨j, a⟩
        (gradedVertexProjectiveGenerator k Q j))) := by
  rw [arrowSummandProjectionBasis, Module.Basis.ofEquivFun_repr_apply,
    LinearEquiv.ofBijective_apply, arrowSumHomCoord_apply]

end Basis

/-- Every graded map out of the first resolution term `⨁_{a : i ⟶ l} (kQ eₗ){1}` is a cocycle, since
the second term is zero. -/
theorem d_comp_gradedVertexResolutionFirst_comp {i : Q} [Finite ((l : Q) × (i ⟶ l))]
    {M : GradedModuleCat.{max u v w} (integerGrade k Q)} (f : gradedArrowSum k Q i ⟶ M) :
    (gradedVertexSimpleProjectiveResolution k Q i).toProjectiveResolution.complex.d 2 1 ≫
      (gradedVertexResolutionFirst k Q i ≫ f) = 0 := by
  rw [GradedProjectiveResolution.toProjectiveResolution_complex_d,
    gradedVertexSimpleProjectiveResolution_differential_succ]
  simp

variable [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))]

/-- The degree-one class extracted from the first-arrow resolution by projecting onto
the shifted summand corresponding to `a` and then taking its head. -/
def gradedArrowExtClass {i j : Q} [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    Ext.{t} (gradedVertexSimple k Q i) ((gradedVertexSimple k Q j).shiftObj 1) 1 :=
  (gradedVertexSimpleProjectiveResolution k Q i).toProjectiveResolution.extMk
    (gradedVertexResolutionFirst k Q i ≫ arrowSummandProjection k a) 2 rfl
    (d_comp_gradedVertexResolutionFirst_comp k _)

/-- The arrow class is represented by the arrow projection on the first resolution term. -/
theorem gradedArrowExtClass_eq_extMk {i j : Q} [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    gradedArrowExtClass k a =
      (gradedVertexSimpleProjectiveResolution k Q i).toProjectiveResolution.extMk
        (gradedVertexResolutionFirst k Q i ≫ arrowSummandProjection k a) 2 rfl
        (d_comp_gradedVertexResolutionFirst_comp k _) :=
  (rfl)

section Basis

variable (i j : Q) [Finite ((l : Q) × (i ⟶ l))]

/-- **`Ext¹(Sᵢ, Sⱼ{1})` is read off the first-arrow resolution**: the graded maps from its first
term `⨁_{a : i ⟶ l} (kQ eₗ){1}` to `Sⱼ{1}` are all cocycles, and only the zero map is a
coboundary. -/
def gradedArrowSumHomEquivExt :
    (gradedArrowSum k Q i ⟶ (gradedVertexSimple k Q j).shiftObj 1) ≃ₗ[k]
      Ext.{t} (gradedVertexSimple k Q i) ((gradedVertexSimple k Q j).shiftObj 1) 1 :=
  -- `extLinearEquivShiftObj` at `0` is stated for the shift by `(0 : ℕ) + 1` and for `Ext` in
  -- degree `0 + 1`; both numbers evaluate to `1`.
  (Linear.homCongr k (eqToIso (gradedVertexSimpleProjectiveResolution_termObj_one k Q i).symm)
    (Iso.refl _)).trans
    ((isLinear_gradedVertexSimpleProjectiveResolution k Q i).extLinearEquivShiftObj
      (fun _ hp => gradedVertexSimple_piece_eq_bot k Q j hp) 0)

variable {i j}

/-- The class of a graded map out of the first resolution term is represented by that map. -/
theorem gradedArrowSumHomEquivExt_apply
    (f : gradedArrowSum k Q i ⟶ (gradedVertexSimple k Q j).shiftObj 1) :
    gradedArrowSumHomEquivExt k i j f =
      (gradedVertexSimpleProjectiveResolution k Q i).toProjectiveResolution.extMk
        (gradedVertexResolutionFirst k Q i ≫ f) 2 rfl
        (d_comp_gradedVertexResolutionFirst_comp k f) := by
  simp only [gradedArrowSumHomEquivExt, LinearEquiv.trans_apply, Linear.homCongr_apply,
    gradedVertexResolutionFirst_def, Category.assoc, Iso.refl_hom, Category.comp_id, eqToIso.inv]
  -- The lemma is stated for the shift by `(0 : ℕ) + 1`, so it applies up to evaluating this number.
  exact GradedProjectiveResolution.IsLinear.extLinearEquivShiftObj_apply ..

/-- The arrow class is the class of the arrow projection. -/
@[simp]
theorem gradedArrowSumHomEquivExt_arrowSummandProjection (a : i ⟶ j) :
    gradedArrowSumHomEquivExt k i j (arrowSummandProjection k a) = gradedArrowExtClass k a := by
  rw [gradedArrowSumHomEquivExt_apply, gradedArrowExtClass_eq_extMk]

variable (i j) in
/-- **The arrow classes form a basis of `Ext¹(Sᵢ, Sⱼ{1})`**, indexed by the arrows `i ⟶ j`. -/
def gradedArrowExtClassBasis :
    Module.Basis (i ⟶ j) k
      (Ext.{t} (gradedVertexSimple k Q i) ((gradedVertexSimple k Q j).shiftObj 1) 1) :=
  have : Finite (i ⟶ j) :=
    .of_injective (fun a => (⟨j, a⟩ : (l : Q) × (i ⟶ l))) sigma_mk_injective
  (arrowSummandProjectionBasis k i j).map (gradedArrowSumHomEquivExt k i j)

/-- The basis vector of an arrow is its Yoneda class. -/
@[simp]
theorem gradedArrowExtClassBasis_apply (a : i ⟶ j) :
    gradedArrowExtClassBasis k i j a = gradedArrowExtClass k a := by
  simp [gradedArrowExtClassBasis]

end Basis

/-- An arrow determines a nonzero homogeneous Yoneda class over a nontrivial coefficient ring. -/
theorem gradedArrowExtClass_ne_zero [Nontrivial k] {i j : Q}
    [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    gradedArrowExtClass k a ≠ 0 := by
  rw [← gradedArrowExtClassBasis_apply]
  exact (gradedArrowExtClassBasis k i j).ne_zero a

/-- In the full path algebra the Yoneda product for `i ⟶ j ⟶ l` is zero. In composition order
the factor for `a` is applied first and the factor for `b` is shifted to start at `Sⱼ{1}`. -/
theorem gradedArrowExtClass_comp_mapExactFunctor_eq_zero {i j l : Q}
    [Finite ((m : Q) × (i ⟶ m))] [Finite ((m : Q) × (j ⟶ m))]
    (a : i ⟶ j) (b : j ⟶ l) :
    (gradedArrowExtClass k a).comp ((gradedArrowExtClass k b).mapExactFunctor
      (GradedModuleCat.shift (integerGrade k Q)).functor) (show 1 + 1 = 2 by rfl) = 0 := by
  let := hasProjectiveDimensionLT_two_gradedVertexSimple k Q i
  exact Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl

end TauCeti.PathAlgebra
