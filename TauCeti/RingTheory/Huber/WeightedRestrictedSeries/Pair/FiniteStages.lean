/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Pair.Polydisc
public import TauCeti.RingTheory.Huber.StronglyNoetherian

import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Finite stages of a Huber pair over a coefficient pair

For a morphism `z : S → U` of Huber pairs with complete Hausdorff target, the finite subsets of
`U.plus` index a system of quotients of relative closed unit polydiscs. This gives stages for
approximation over a fixed coefficient pair, even when `U.plus` is unbounded.

* `Pair.Hom.finiteStage` is the quotient by the kernel of evaluation at the elements of a finite
  subset. Its map `Pair.Hom.finiteStageEval` into `U` is injective.
* `Pair.Hom.finiteStageMap` gives the transition for an inclusion. The maps preserve evaluation,
  identities and composition.
* `Pair.Hom.iUnion_range_finiteStageEval_plus` identifies the union of the images of the stage
  plus rings with `U.plus`.
* `Pair.Hom.isTateRing_finiteStage` and `Pair.Hom.isStronglyNoetherian_finiteStage` pass the
  respective properties of the coefficient ring to every stage.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.6, proof of Lemma 2.6.2, for the finite subsets and kernel quotients over ℤ((z)).
  Here the coefficient map is given and the plus ring is that of `Pair.quotient`.
-/

public section

namespace TauCeti.Huber.Pair.Hom

variable {A C : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsHuberRing C]
  [CompleteSpace C] [T0Space C] {U : Pair C}

/-- Over a Tate coefficient ring every finite stage is Tate. -/
theorem isTateRing_finiteStage [IsTateRing A] {S : Pair A} (z : Hom S U)
    (F : Finset U.plus) :
    IsTateRing (restrictedMvPowerSeriesCompletion F.card A ⧸
      RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom) :=
  IsTateRing.of_continuous (((S.polydisc F.card).quotientHom
    (RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom)).comp
      (S.weightedCompletionHom isWeightFamily_one_weight)).continuous_toRingHom

variable [IsHuberRing A] {S : Pair A} (z : Hom S U)

/-- The finite stage over `z` indexed by `F` is the quotient of the relative polydisc by the
kernel of evaluation at the enumeration of `F` given by `Finset.equivFin`. -/
-- The abbreviation lets the quotient API infer the stage ring from the evaluation kernel.
noncomputable abbrev finiteStage (F : Finset U.plus) :=
  (S.polydisc F.card).quotient
    (RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom)

/-- Evaluation at the elements of `F` descends to the finite stage. -/
noncomputable def finiteStageEval (F : Finset U.plus) : Hom (z.finiteStage F) U :=
  (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).quotientLift _ le_rfl

/-- Precomposing the finite stage evaluation with the quotient map recovers evaluation on the
polydisc. -/
@[simp]
theorem finiteStageEval_comp_quotientHom (F : Finset U.plus) :
    (z.finiteStageEval F).comp ((S.polydisc F.card).quotientHom
      (RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom)) =
      polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val :=
  quotientLift_comp_quotientHom _ _ _

/-- The finite stage evaluation is injective. -/
theorem finiteStageEval_injective (F : Finset U.plus) :
    Function.Injective (z.finiteStageEval F) := by
  rw [← coe_toRingHom, finiteStageEval, toRingHom_quotientLift]
  exact RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl

variable {F G H : Finset U.plus}

/-- Rename the coordinates of the polydisc for `F` by their indices in `G`. -/
private noncomputable def finiteStageRename (S : Pair A) (h : F ⊆ G) :
    Hom (S.polydisc F.card) (S.polydisc G.card) :=
  polydisc.evalHom (S.weightedCompletionHom isWeightFamily_one_weight) fun i ↦
    ⟨polydiscVar G.card A (G.equivFin ⟨_, h (F.equivFin.symm i).property⟩),
      polydiscVar_mem_polydiscPlus S _ _⟩

/-- Renaming along an inclusion preserves evaluation at the indexed elements of the target. -/
private theorem evalHom_comp_finiteStageRename (h : F ⊆ G) :
    (polydisc.evalHom z fun i ↦ (G.equivFin.symm i).val).comp (finiteStageRename S h) =
      polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val := by
  apply polydisc.hom_ext
  · rw [comp_assoc, finiteStageRename, polydisc.evalHom_comp_weightedCompletionHom,
      polydisc.evalHom_comp_weightedCompletionHom, polydisc.evalHom_comp_weightedCompletionHom]
  · intro i
    simp only [toRingHom_comp, RingHom.comp_apply, finiteStageRename,
      polydisc.toRingHom_evalHom_polydiscVar, Equiv.symm_apply_apply]

/-- For `F ⊆ G`, send each coordinate of the stage for `F` to the coordinate of the stage for
`G` indexed by the same element of `U.plus`. -/
noncomputable def finiteStageMap (h : F ⊆ G) : Hom (z.finiteStage F) (z.finiteStage G) := by
  refine (finiteStageRename S h).mapQuotient ?_
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker]
  rw [← RingHom.comp_apply, ← toRingHom_comp, evalHom_comp_finiteStageRename]
  exact RingHom.mem_ker.mp hx

/-- The transition for `F ⊆ G` preserves evaluation in `U`. -/
@[simp]
theorem finiteStageEval_comp_finiteStageMap (h : F ⊆ G) :
    (z.finiteStageEval G).comp (z.finiteStageMap h) = z.finiteStageEval F := by
  apply quotientLift_unique
  rw [comp_assoc, finiteStageMap, mapQuotient_comp_quotientHom, ← comp_assoc,
    finiteStageEval_comp_quotientHom, evalHom_comp_finiteStageRename]

/-- The transition for a reflexive inclusion is the identity. -/
@[simp]
theorem finiteStageMap_refl (h : F ⊆ F) : z.finiteStageMap h = Hom.id (z.finiteStage F) := by
  apply DFunLike.ext
  intro x
  apply z.finiteStageEval_injective F
  simpa only [coe_comp, Function.comp_apply] using DFunLike.congr_fun
    ((finiteStageEval_comp_finiteStageMap z h).trans (comp_id _).symm) x

/-- The transitions for two successive inclusions compose to the transition for their composite. -/
@[simp]
theorem finiteStageMap_comp (h : F ⊆ G) (k : G ⊆ H) :
    (z.finiteStageMap k).comp (z.finiteStageMap h) = z.finiteStageMap (h.trans k) := by
  apply DFunLike.ext
  intro x
  apply z.finiteStageEval_injective H
  have he : (z.finiteStageEval H).comp ((z.finiteStageMap k).comp (z.finiteStageMap h)) =
      (z.finiteStageEval H).comp (z.finiteStageMap (h.trans k)) := by
    rw [← comp_assoc, finiteStageEval_comp_finiteStageMap, finiteStageEval_comp_finiteStageMap,
      finiteStageEval_comp_finiteStageMap]
  simpa only [coe_comp, Function.comp_apply] using DFunLike.congr_fun he x

/-- Every transition for an inclusion is injective. -/
theorem finiteStageMap_injective (h : F ⊆ G) : Function.Injective (z.finiteStageMap h) := by
  apply Function.Injective.of_comp (f := z.finiteStageEval G)
  rw [← coe_comp, finiteStageEval_comp_finiteStageMap]
  exact z.finiteStageEval_injective F

/-- Every element of `F` is in the image of the plus ring of the stage for `F`. -/
theorem mem_range_finiteStageEval_plus {a : U.plus} (ha : a ∈ F) :
    (a : C) ∈ (z.finiteStageEval F) '' (z.finiteStage F).plus := by
  let i := F.equivFin ⟨a, ha⟩
  let q := (S.polydisc F.card).quotientHom
    (RingHom.ker (polydisc.evalHom z fun j ↦ (F.equivFin.symm j).val).toRingHom)
  refine ⟨q (polydiscVar F.card A i), q.map_mem_plus _ (polydiscVar_mem_polydiscPlus S _ _), ?_⟩
  rw [← Function.comp_apply (f := z.finiteStageEval F) (g := q), ← coe_comp]
  rw [finiteStageEval_comp_quotientHom, ← coe_toRingHom, polydisc.toRingHom_evalHom_polydiscVar]
  exact congrArg (fun b : F ↦ (b.val : C)) (F.equivFin.symm_apply_apply ⟨a, ha⟩)

/-- The images of the stage plus rings exhaust the target plus ring. -/
theorem iUnion_range_finiteStageEval_plus :
    (⋃ F : Finset U.plus, (z.finiteStageEval F) '' (z.finiteStage F).plus) = (U.plus : Set C) := by
  ext a
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨F, x, hx, rfl⟩
    exact (z.finiteStageEval F).map_mem_plus x hx
  · intro ha
    exact ⟨{⟨a, ha⟩}, z.mem_range_finiteStageEval_plus (Finset.mem_singleton_self _)⟩

/-- Over a strongly noetherian coefficient ring every finite stage is strongly noetherian. -/
theorem isStronglyNoetherian_finiteStage [IsStronglyNoetherian A] (F : Finset U.plus) :
    IsStronglyNoetherian (restrictedMvPowerSeriesCompletion F.card A ⧸
      RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom) :=
  IsStronglyNoetherian.quotient _
    (RingHom.isClosed_ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).continuous_toRingHom)

end TauCeti.Huber.Pair.Hom
