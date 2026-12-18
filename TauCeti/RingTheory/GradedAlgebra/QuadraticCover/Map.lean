/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.QuadraticCover.Grading
public import TauCeti.RingTheory.GradedAlgebra.QuadraticCover.LowDegree

/-!
# Functoriality of the quadratic cover

A graded algebra homomorphism acts on the base and generators of the quadratic cover.
The degree-zero algebra can change. To descend the map, evaluate each source relation in
the target cover. This gives a word of length two whose evaluation vanishes in the target
algebra. Injectivity in length two suffices, even if neither algebra is quadratic.

The induced graded homomorphisms preserve identities and composition, and the canonical
evaluations form a natural transformation. This extends Positselski’s quadratic approximation
(see `QuadraticCover/Grading`) to integer gradings and maps with arbitrary degree-zero components.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite RelativeQuadraticAlgebra

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

section Ext

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

/-- Graded maps from a quadratic cover agree if they agree on the base and generators. -/
theorem quadraticCover_hom_ext {B : Type*} [Semiring B] [Algebra k B]
    (H : InternalGrading k B ℤ) [GradedAlgebra H.piece]
    {g g' : G.quadraticCoverLengthGrading.piece →ₐᵍ[k] H.piece}
    (hb : ∀ s, g (G.quadraticCoverBase s) = g' (G.quadraticCoverBase s))
    (hv : ∀ v, g (G.quadraticCoverGenerator v) = g' (G.quadraticCoverGenerator v)) :
    g = g' := by
  -- A k-algebra over a ring already has additive inverses. The construction extends
  -- the given semiring definitionally, so the algebra and grading instances used by
  -- the two maps are unchanged when applying the ring-valued extensionality lemma.
  let : Ring B := Algebra.semiringToRing k
  have he : g.toAlgHom = g'.toAlgHom := hom_ext G.degreeTwoRelations hb hv
  exact GradedAlgHom.ext (fun x => DFunLike.congr_fun he x)

end Ext

variable {k A B C : Type*} [CommRing k] [Ring A] [Ring B] [Ring C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  (G : InternalGrading k A ℤ) (H : InternalGrading k B ℤ)
  [GradedAlgebra G.piece] [GradedAlgebra H.piece]
  (f : G.piece →ₐᵍ[k] H.piece)

private def onBase : G.piece 0 →ₐ[k] H.quadraticCover :=
  H.quadraticCoverBase.comp
    ((f.toAlgHom.comp (SetLike.GradeZero.subalgebra G.piece).val).codRestrict
      (SetLike.GradeZero.subalgebra H.piece) (fun s => f.map_mem s.prop))

private def onGenerators : G.piece 1 →ₗ[k] H.quadraticCover :=
  H.quadraticCoverGenerator.comp
    (f.toAlgHom.toLinearMap.restrict (fun _ hx => f.map_mem hx))

private theorem onBase_apply (s : G.piece 0) :
    onBase G H f s = H.quadraticCoverBase ⟨f s, f.map_mem s.prop⟩ := by
  refine (AlgHom.comp_apply H.quadraticCoverBase _ s).trans ?_
  apply congrArg H.quadraticCoverBase
  apply Subtype.ext
  refine (AlgHom.coe_codRestrict _ _ _ s).trans ?_
  refine (AlgHom.comp_apply f.toAlgHom (SetLike.GradeZero.subalgebra G.piece).val s).trans ?_
  exact congrFun (GradedAlgHom.coe_toAlgHom f) s.val

private theorem onGenerators_apply (v : G.piece 1) :
    onGenerators G H f v = H.quadraticCoverGenerator ⟨f v, f.map_mem v.prop⟩ := by
  refine (LinearMap.comp_apply H.quadraticCoverGenerator _ v).trans ?_
  apply congrArg H.quadraticCoverGenerator
  apply Subtype.ext
  refine (LinearMap.coe_restrict_apply _ v).trans ?_
  rw [AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom]

private theorem onGenerators_smul (s : G.piece 0) (v : G.piece 1) :
    onGenerators G H f (s • v) = onBase G H f s * onGenerators G H f v := by
  rw [onGenerators_apply, onBase_apply, onGenerators_apply, ← ι_smul]
  apply congrArg H.quadraticCoverGenerator
  apply Subtype.ext
  simp only [coe_pieceLeftModule_smul, map_mul]

private theorem onGenerators_op_smul (s : G.piece 0) (v : G.piece 1) :
    onGenerators G H f (op s • v) = onGenerators G H f v * onBase G H f s := by
  rw [onGenerators_apply, onGenerators_apply, onBase_apply, ← ι_op_smul]
  apply congrArg H.quadraticCoverGenerator
  apply Subtype.ext
  simp only [coe_pieceRightModule_smul, map_mul]

local notation "E₂" => eval₂ (onBase G H f) (onGenerators G H f)
  (onGenerators_smul G H f) (onGenerators_op_smul G H f)

private theorem range_eval₂_le :
    LinearMap.range E₂ ≤ lengthPiece H.degreeTwoRelations 2 := by
  rintro _ ⟨z, rfl⟩
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    rw [eval₂_tmul, onGenerators_apply, onGenerators_apply]
    exact ι_mul_ι_mem_lengthPiece_two H.degreeTwoRelations _ _
  | ha x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

private theorem eval₂_map :
    H.quadraticCoverEval.toLinearMap.comp E₂ =
      f.toAlgHom.toLinearMap.comp ((G.piece (1 + 1)).subtype.comp (G.firstLetterMul 1)) := by
  rw [← G.eval₂_eq_firstLetterMul]
  apply comp_eval₂_eq_comp_eval₂
  intro v
  rw [onGenerators_apply, H.quadraticCoverEval_generator, GradedAlgHom.coe_toAlgHom,
    Submodule.subtype_apply]

private theorem map_kills_relations (z : G.firstLetterStrand 1) (hz : z ∈ G.degreeTwoRelations) :
    E₂ z = 0 := by
  apply H.quadraticCoverEval_injOn_two (range_eval₂_le G H f ⟨z, rfl⟩) (Submodule.zero_mem _)
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.subtype_apply,
    (G.mem_degreeTwoRelations_iff z).mp hz, Submodule.coe_zero, map_zero] using
    LinearMap.congr_fun (eval₂_map G H f) z

private def coverHom : G.quadraticCover →ₐ[k] H.quadraticCover :=
  lift G.degreeTwoRelations (onBase G H f) (onGenerators G H f)
    (onGenerators_smul G H f) (onGenerators_op_smul G H f) (map_kills_relations G H f)

private theorem coverHom_base (s : G.piece 0) :
    coverHom G H f (G.quadraticCoverBase s) = H.quadraticCoverBase ⟨f s, f.map_mem s.prop⟩ := by
  rw [coverHom, lift_base, onBase_apply]

private theorem coverHom_generator (v : G.piece 1) :
    coverHom G H f (G.quadraticCoverGenerator v) =
      H.quadraticCoverGenerator ⟨f v, f.map_mem v.prop⟩ := by
  rw [coverHom, lift_ι, onGenerators_apply]

/-- The graded map on quadratic covers induced by a graded algebra homomorphism. -/
def quadraticCoverMap :
    G.quadraticCoverLengthGrading.piece →ₐᵍ[k] H.quadraticCoverLengthGrading.piece where
  toAlgHom := coverHom G H f
  map_mem := by
    refine G.map_mem_of_mem_quadraticCoverLengthGrading H.quadraticCoverLengthGrading.piece
      (coverHom G H f) ?_ ?_
    · intro s
      rw [coverHom_base]
      exact H.quadraticCoverBase_mem _
    · intro v
      rw [coverHom_generator]
      exact H.quadraticCoverGenerator_mem _

/-- On the base, the induced map restricts the original homomorphism to degree zero. -/
@[simp] theorem quadraticCoverMap_base (s : G.piece 0) :
    G.quadraticCoverMap H f (G.quadraticCoverBase s) =
      H.quadraticCoverBase ⟨f s, f.map_mem s.prop⟩ :=
  coverHom_base G H f s

/-- On generators, the induced map restricts the original homomorphism to degree one. -/
@[simp] theorem quadraticCoverMap_generator (v : G.piece 1) :
    G.quadraticCoverMap H f (G.quadraticCoverGenerator v) =
      H.quadraticCoverGenerator ⟨f v, f.map_mem v.prop⟩ :=
  coverHom_generator G H f v

/-- Taking quadratic covers preserves the identity. -/
@[simp] theorem quadraticCoverMap_id :
    G.quadraticCoverMap G (GradedAlgHom.id k G.piece) =
      GradedAlgHom.id k G.quadraticCoverLengthGrading.piece := by
  apply G.quadraticCover_hom_ext G.quadraticCoverLengthGrading
  · intro s
    rw [quadraticCoverMap_base]
    refine Eq.trans (congrArg G.quadraticCoverBase (Subtype.ext ?_))
      (congrFun (GradedAlgHom.coe_id k G.quadraticCoverLengthGrading.piece)
        (G.quadraticCoverBase s)).symm
    exact congrFun (GradedAlgHom.coe_id k G.piece) s.val
  · intro v
    rw [quadraticCoverMap_generator]
    refine Eq.trans (congrArg G.quadraticCoverGenerator (Subtype.ext ?_))
      (congrFun (GradedAlgHom.coe_id k G.quadraticCoverLengthGrading.piece)
        (G.quadraticCoverGenerator v)).symm
    exact congrFun (GradedAlgHom.coe_id k G.piece) v.val

/-- Taking quadratic covers preserves composition. -/
@[simp] theorem quadraticCoverMap_comp (K : InternalGrading k C ℤ) [GradedAlgebra K.piece]
    (g : H.piece →ₐᵍ[k] K.piece) :
    G.quadraticCoverMap K (g.comp f) =
      (H.quadraticCoverMap K g).comp (G.quadraticCoverMap H f) := by
  apply G.quadraticCover_hom_ext K.quadraticCoverLengthGrading <;>
    intro x <;> simp only [GradedAlgHom.comp_apply, quadraticCoverMap_base,
      quadraticCoverMap_generator]

/-- Evaluation commutes with the induced graded map on covers. -/
theorem gradedQuadraticCoverEval_comp_quadraticCoverMap :
    H.gradedQuadraticCoverEval.comp (G.quadraticCoverMap H f) =
      f.comp G.gradedQuadraticCoverEval := by
  apply G.quadraticCover_hom_ext H <;> intro x <;>
    simp only [GradedAlgHom.comp_apply, quadraticCoverMap_base, quadraticCoverMap_generator,
      gradedQuadraticCoverEval_apply, quadraticCoverEval_base, quadraticCoverEval_generator]

/-- Evaluating a mapped element of the quadratic cover agrees with mapping its evaluation. -/
@[simp] theorem quadraticCoverEval_quadraticCoverMap (x : G.quadraticCover) :
    H.quadraticCoverEval (G.quadraticCoverMap H f x) = f (G.quadraticCoverEval x) := by
  simpa only [GradedAlgHom.comp_apply, gradedQuadraticCoverEval_apply] using
    DFunLike.congr_fun (G.gradedQuadraticCoverEval_comp_quadraticCoverMap H f) x

end TauCeti.InternalGrading
