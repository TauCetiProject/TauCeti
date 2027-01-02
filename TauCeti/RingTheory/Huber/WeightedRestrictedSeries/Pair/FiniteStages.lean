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
  subset, and `Pair.Hom.finiteStageRing` is its underlying ring, which is complete and Hausdorff.
  Its map `Pair.Hom.finiteStageEval` into `U` is injective.
* `Pair.Hom.finiteStageHom` is the coefficient morphism. The coordinate `Pair.Hom.finiteStageVar`
  of an element of the indexing set evaluates to that element.
* `Pair.Hom.finiteStageMap` gives the transition for an inclusion. The maps preserve coefficients,
  coordinates, evaluation, identities and composition.
* `Pair.Hom.finiteStageVar_mem_image_polydiscPlus` places each coordinate in the image of the
  polydisc plus ring.
* `Pair.Hom.finiteStageMap_eq_finiteStageHom_mul_finiteStageVar_of_finiteStageEval_eq` lifts a
  factorization `z(c) a` of an evaluated element to each stage that contains `a`.
* `Pair.Hom.iUnion_image_finiteStageEval_plus` identifies the union of the images of the stage
  plus rings with `U.plus`.
* `Pair.Hom.iUnion_range_finiteStageEval` shows that the images of the stages exhaust the target if
  the coefficient ring has a pseudouniformizer.
* Over a strongly noetherian coefficient ring, the quotient by the kernel of evaluation at
  any tuple in `U.plus` is strongly noetherian. This includes all the finite stages.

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

variable [IsHuberRing A] {S : Pair A} (z : Hom S U)

/-- The quotient by the kernel of evaluation at a tuple of integral elements is strongly
noetherian if the coefficient ring is strongly noetherian. -/
instance [IsStronglyNoetherian A] {n : ℕ} (t : Fin n → U.plus) :
    IsStronglyNoetherian (restrictedMvPowerSeriesCompletion n A ⧸
      RingHom.ker (polydisc.evalHom z t).toRingHom) :=
  IsStronglyNoetherian.quotient _
    (RingHom.isClosed_ker (polydisc.evalHom z t).continuous_toRingHom)

/-- The quotient by the kernel of evaluation at a tuple of integral elements is Hausdorff. -/
instance {n : ℕ} (t : Fin n → U.plus) :
    T2Space (restrictedMvPowerSeriesCompletion n A ⧸
      RingHom.ker (polydisc.evalHom z t).toRingHom) :=
  have : T1Space (restrictedMvPowerSeriesCompletion n A ⧸
      RingHom.ker (polydisc.evalHom z t).toRingHom) :=
    (Ideal.Quotient.t1Space_iff _).mpr
      (RingHom.isClosed_ker (polydisc.evalHom z t).continuous_toRingHom)
  inferInstance

/-- The finite stage over `z` indexed by `F` is the quotient of the relative polydisc by the
kernel of evaluation at the enumeration of `F` given by `Finset.equivFin`. -/
-- The abbreviation lets the quotient API infer the stage ring from the evaluation kernel.
noncomputable abbrev finiteStage (F : Finset U.plus) :=
  (S.polydisc F.card).quotient
    (RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom)

/-- The underlying ring of the finite stage `z.finiteStage F`. -/
-- The abbreviation lets the ring, topology and completeness instances of the quotient apply.
noncomputable abbrev finiteStageRing (F : Finset U.plus) : Type _ :=
  restrictedMvPowerSeriesCompletion F.card A ⧸
    RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom

/-- The finite stages are complete. -/
theorem completeSpace_finiteStageRing (F : Finset U.plus) :
    @CompleteSpace (z.finiteStageRing F) (IsTopologicalAddGroup.rightUniformSpace _) :=
  QuotientAddGroup.completeSpace_right _ _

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
  rw [finiteStageEval]
  exact quotientLift_ker_injective _

/-- The coefficient morphism into the finite stage indexed by `F`. -/
noncomputable def finiteStageHom (F : Finset U.plus) : Hom S (z.finiteStage F) :=
  ((S.polydisc F.card).quotientHom _).comp (S.weightedCompletionHom isWeightFamily_one_weight)

/-- The coefficient map is the polydisc structure map followed by the quotient map. -/
theorem finiteStageHom_def (F : Finset U.plus) :
    z.finiteStageHom F = ((S.polydisc F.card).quotientHom
      (RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom)).comp
        (S.weightedCompletionHom isWeightFamily_one_weight) := (rfl)

/-- Evaluation on coefficients recovers the given map `z`. -/
@[simp]
theorem finiteStageEval_comp_finiteStageHom (F : Finset U.plus) :
    (z.finiteStageEval F).comp (z.finiteStageHom F) = z := by
  rw [finiteStageHom_def, ← comp_assoc, finiteStageEval_comp_quotientHom,
    polydisc.evalHom_comp_weightedCompletionHom]

/-- Evaluation sends the class of variable `i` to the corresponding element of `F`. -/
@[simp]
theorem finiteStageEval_mk_polydiscVar (F : Finset U.plus) (i : Fin F.card) :
    (z.finiteStageEval F).toRingHom (Ideal.Quotient.mk _ (polydiscVar F.card A i)) =
      ((F.equivFin.symm i).val : C) := by
  rw [finiteStageEval, toRingHom_quotientLift, Ideal.Quotient.lift_mk,
    polydisc.toRingHom_evalHom_polydiscVar]

/-- The coordinate of the stage indexed by `F` corresponding to `a ∈ F`. -/
noncomputable def finiteStageVar (F : Finset U.plus) (a : F) : z.finiteStageRing F :=
  Ideal.Quotient.mk _ (polydiscVar F.card A (F.equivFin a))

/-- The coordinate labelled by `a` is the class of the variable at `F.equivFin a`. -/
theorem finiteStageVar_def (F : Finset U.plus) (a : F) :
    z.finiteStageVar F a = Ideal.Quotient.mk _ (polydiscVar F.card A (F.equivFin a)) := (rfl)

/-- Each stage coordinate belongs to the plus ring of the stage. -/
-- Simplify membership before `Pair.quotient_plus` expands the plus ring.
@[simp↓]
theorem finiteStageVar_mem_plus (F : Finset U.plus) (a : F) :
    z.finiteStageVar F a ∈ (z.finiteStage F).plus := by
  rw [finiteStageVar_def, ← toRingHom_quotientHom (S.polydisc F.card)]
  exact map_mem_plus _ _ (polydiscVar_mem_polydiscPlus S _ _)

/-- Each stage coordinate is the class of an element of the plus ring of the polydisc. -/
theorem finiteStageVar_mem_image_polydiscPlus (F : Finset U.plus) (a : F) :
    z.finiteStageVar F a ∈ Ideal.Quotient.mk
      (RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom) ''
        S.polydiscPlus F.card :=
  ⟨polydiscVar F.card A (F.equivFin a), polydiscVar_mem_polydiscPlus S _ _,
    (z.finiteStageVar_def F a).symm⟩

/-- The coordinate labelled by `a` evaluates to its label in the target ring. -/
@[simp]
theorem finiteStageEval_finiteStageVar (F : Finset U.plus) (a : F) :
    (z.finiteStageEval F).toRingHom (z.finiteStageVar F a) = (a.val : C) := by
  rw [finiteStageVar_def, finiteStageEval_mk_polydiscVar, Equiv.symm_apply_apply]

variable {F G H : Finset U.plus}

/-- For `F ⊆ G`, send each coordinate of the stage for `F` to the coordinate of the stage for
`G` indexed by the same element of `U.plus`. -/
noncomputable def finiteStageMap (h : F ⊆ G) : Hom (z.finiteStage F) (z.finiteStage G) := by
  refine (polydisc.renameHom S fun i : Fin F.card ↦
    G.equivFin ⟨_, h (F.equivFin.symm i).property⟩).mapQuotient ?_
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, ← toRingHom_comp,
    polydisc.evalHom_comp_renameHom]
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using RingHom.mem_ker.mp hx

/-- The transition for `F ⊆ G` descends from renaming the polydisc variables. -/
@[simp]
theorem finiteStageMap_comp_quotientHom (h : F ⊆ G) :
    (z.finiteStageMap h).comp ((S.polydisc F.card).quotientHom
      (RingHom.ker (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom)) =
    ((S.polydisc G.card).quotientHom
      (RingHom.ker (polydisc.evalHom z fun i ↦ (G.equivFin.symm i).val).toRingHom)).comp
      (polydisc.renameHom S fun i : Fin F.card ↦
        G.equivFin ⟨_, h (F.equivFin.symm i).property⟩) := by
  rw [finiteStageMap, mapQuotient_comp_quotientHom]

/-- The transition for `F ⊆ G` preserves evaluation in `U`. -/
@[simp]
theorem finiteStageEval_comp_finiteStageMap (h : F ⊆ G) :
    (z.finiteStageEval G).comp (z.finiteStageMap h) = z.finiteStageEval F := by
  apply quotientLift_unique
  rw [comp_assoc, finiteStageMap_comp_quotientHom, ← comp_assoc,
    finiteStageEval_comp_quotientHom, polydisc.evalHom_comp_renameHom]
  simp only [Function.comp_def, Equiv.symm_apply_apply]

/-- The transition sends the class of variable `i` to its reindexed class in `G`. -/
@[simp]
theorem finiteStageMap_mk_polydiscVar (h : F ⊆ G) (i : Fin F.card) :
    (z.finiteStageMap h).toRingHom (Ideal.Quotient.mk _ (polydiscVar F.card A i)) =
      Ideal.Quotient.mk _ (polydiscVar G.card A
        (G.equivFin ⟨_, h (F.equivFin.symm i).property⟩)) := by
  rw [finiteStageMap, toRingHom_mapQuotient, Ideal.quotientMap_mk,
    polydisc.toRingHom_renameHom_polydiscVar]

/-- The transition preserves the label of each coordinate. -/
@[simp]
theorem finiteStageMap_finiteStageVar (h : F ⊆ G) (a : F) :
    (z.finiteStageMap h).toRingHom (z.finiteStageVar F a) =
      z.finiteStageVar G ⟨a.val, h a.property⟩ := by
  simp only [finiteStageVar_def, finiteStageMap_mk_polydiscVar, Equiv.symm_apply_apply]

/-- The transition for `F ⊆ G` commutes with the maps from the coefficient pair. -/
@[simp]
theorem finiteStageMap_comp_finiteStageHom (h : F ⊆ G) :
    (z.finiteStageMap h).comp (z.finiteStageHom F) = z.finiteStageHom G := by
  apply (cancel_left (z.finiteStageEval_injective G)).mp
  rw [← comp_assoc, finiteStageEval_comp_finiteStageMap, finiteStageEval_comp_finiteStageHom,
    finiteStageEval_comp_finiteStageHom]

/-- The transition for a reflexive inclusion is the identity. -/
@[simp]
theorem finiteStageMap_self (h : F ⊆ F) : z.finiteStageMap h = Hom.id (z.finiteStage F) := by
  apply (cancel_left (z.finiteStageEval_injective F)).mp
  rw [finiteStageEval_comp_finiteStageMap, comp_id]

/-- The transitions for two successive inclusions compose to the transition for their composite. -/
@[simp]
theorem finiteStageMap_comp_finiteStageMap (h : F ⊆ G) (k : G ⊆ H) :
    (z.finiteStageMap k).comp (z.finiteStageMap h) = z.finiteStageMap (h.trans k) := by
  apply (cancel_left (z.finiteStageEval_injective H)).mp
  simp only [← comp_assoc, finiteStageEval_comp_finiteStageMap]

/-- Every transition for an inclusion is injective. -/
theorem finiteStageMap_injective (h : F ⊆ G) : Function.Injective (z.finiteStageMap h) := by
  apply Function.Injective.of_comp (f := z.finiteStageEval G)
  rw [← coe_comp, finiteStageEval_comp_finiteStageMap]
  exact z.finiteStageEval_injective F

/-- Let `F ⊆ G`, `a ∈ G` and `c : A`. If the evaluation of `x` in the stage for `F` equals
`z(c) a`, the transition of `x` to the stage for `G` is the coefficient image of `c` times the
coordinate of `a`. -/
theorem finiteStageMap_eq_finiteStageHom_mul_finiteStageVar_of_finiteStageEval_eq
    (h : F ⊆ G) (a : G) (c : A) (x : z.finiteStageRing F)
    (hx : (z.finiteStageEval F).toRingHom x = z.toRingHom c * (a.val : C)) :
    (z.finiteStageMap h).toRingHom x =
      (z.finiteStageHom G).toRingHom c * z.finiteStageVar G a := by
  apply z.finiteStageEval_injective G
  rw [← coe_toRingHom, map_mul, finiteStageEval_finiteStageVar]
  simp only [← RingHom.comp_apply, ← toRingHom_comp, finiteStageEval_comp_finiteStageMap,
    finiteStageEval_comp_finiteStageHom]
  exact hx

/-- Every element of `F` is in the image of the plus ring of the stage for `F`. -/
theorem mem_image_finiteStageEval_plus {a : U.plus} (ha : a ∈ F) :
    (a : C) ∈ (z.finiteStageEval F) '' (z.finiteStage F).plus := by
  refine ⟨z.finiteStageVar F ⟨a, ha⟩, z.finiteStageVar_mem_plus F _, ?_⟩
  rw [← coe_toRingHom, finiteStageEval_finiteStageVar]

/-- The images of the stage plus rings exhaust the target plus ring. -/
theorem iUnion_image_finiteStageEval_plus :
    (⋃ F : Finset U.plus, (z.finiteStageEval F) '' (z.finiteStage F).plus) = (U.plus : Set C) := by
  ext a
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨F, x, hx, rfl⟩
    exact (z.finiteStageEval F).map_mem_plus x hx
  · intro ha
    exact ⟨{⟨a, ha⟩}, z.mem_image_finiteStageEval_plus (Finset.mem_singleton_self _)⟩

/-- If the coefficient ring has a pseudouniformizer, every element of the target is the
evaluation of an element of a finite stage. -/
theorem iUnion_range_finiteStageEval {π : A} (hπ : IsPseudoUniformizer π) :
    (⋃ F : Finset U.plus, Set.range (z.finiteStageEval F)) = Set.univ := by
  refine Set.eq_univ_of_forall fun c ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨u, rfl⟩ := hπ.isUnit
  -- a power of the image of `u` moves `c` into the open subring `U.plus`
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    (hπ.map z.continuous_toRingHom).isTopologicallyNilpotent
    (U.isRingOfIntegralElements.isOpen.mem_nhds U.plus.zero_mem) c
  obtain ⟨a, ha⟩ : ∃ a : U.plus, (a : C) = c * z.toRingHom u ^ n := ⟨⟨_, hn⟩, rfl⟩
  have hu : z.toRingHom u ^ n * z.toRingHom ((u ^ n)⁻¹ : Aˣ) = 1 := by
    rw [← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv, map_one]
  have hc (b : A) : (z.finiteStageEval {a}).toRingHom ((z.finiteStageHom {a}).toRingHom b) =
      z.toRingHom b := by
    rw [← RingHom.comp_apply, ← toRingHom_comp, finiteStageEval_comp_finiteStageHom]
  refine ⟨{a}, z.finiteStageVar {a} ⟨a, Finset.mem_singleton_self a⟩ *
    (z.finiteStageHom {a}).toRingHom ((u ^ n)⁻¹ : Aˣ), ?_⟩
  rw [← coe_toRingHom, map_mul, finiteStageEval_finiteStageVar, hc]
  -- the image of `u ^ n` cancels
  rw [ha, mul_assoc, hu, mul_one]

end TauCeti.Huber.Pair.Hom
