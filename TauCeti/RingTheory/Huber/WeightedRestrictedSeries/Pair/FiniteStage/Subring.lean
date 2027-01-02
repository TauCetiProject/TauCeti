/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Pair.FiniteStage.Basic

/-!
# Rings of definition of the finite stages

Let `z : S → U` be a morphism of Huber pairs with complete Hausdorff target and let `A₀` be a
subring of the target ring. The finite stage of `z` indexed by a finite subset `F` of `U.plus` is
a quotient of a relative closed unit polydisc. Its subring `Pair.Hom.finiteStageSubring` consists
of the elements in the image of the plus ring of the polydisc whose evaluation lies in `A₀`.

If `S.plus` is bounded and `A₀` is open, this subring is open and bounded, so it is a ring of
definition of the stage, even when `U.plus` is unbounded. For a ring of definition `A₀` of the
target, it plays the role of the unit ball of the stage norm of Kedlaya–Liu.

## Main results

* `Pair.Hom.isOpen_finiteStageSubring`: the subring is open if `A₀` is open.
* `Pair.Hom.isBounded_finiteStageSubring`: the subring is bounded if `S.plus` is bounded.
* `Pair.Hom.finiteStageMap_mem_finiteStageSubring`: the transitions preserve these subrings.
* `Pair.Hom.iUnion_image_finiteStageSubring`: the union of their images is `A₀ ∩ U.plus`.
* `Pair.Hom.exists_finiteStageMap_eq_mul`: if the evaluation of `x` is the image of a coefficient
  `c` times an element of `A₀` that lies in `U.plus`, then at a later stage `x` is the image of `c`
  times an element of the subring.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.6, Definition 2.6.1 and Lemma 2.6.2.
-/

public section

namespace TauCeti.Huber.Pair.Hom

variable {A C : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsHuberRing C]
  [CompleteSpace C] [T0Space C] {U : Pair C} [IsHuberRing A] {S : Pair A} (z : Hom S U)
  {F G : Finset U.plus} (A₀ : Subring C)

/-- The elements of the finite stage indexed by `F` that lie in the image of the plus ring of the
polydisc and whose evaluation lies in the subring `A₀`. -/
noncomputable def finiteStageSubring (F : Finset U.plus) :
    Subring (z.finiteStageRing F) :=
  (S.polydiscPlus F.card).map (Ideal.Quotient.mk _) ⊓ A₀.comap (z.finiteStageEval F).toRingHom

/-- The subring of a finite stage attached to `A₀` is the intersection of the image of the plus ring
of the polydisc with the preimage of `A₀` under evaluation. -/
theorem finiteStageSubring_def (F : Finset U.plus) :
    z.finiteStageSubring A₀ F =
      (S.polydiscPlus F.card).map (Ideal.Quotient.mk _) ⊓
        A₀.comap (z.finiteStageEval F).toRingHom := (rfl)

/-- Membership in the subring of a finite stage attached to `A₀`. -/
theorem mem_finiteStageSubring {x : z.finiteStageRing F} :
    x ∈ z.finiteStageSubring A₀ F ↔
      x ∈ Ideal.Quotient.mk (RingHom.ker
        (polydisc.evalHom z fun i ↦ (F.equivFin.symm i).val).toRingHom) '' S.polydiscPlus F.card ∧
        (z.finiteStageEval F).toRingHom x ∈ A₀ := by
  simp only [finiteStageSubring_def, Subring.mem_inf, Subring.mem_map, Subring.mem_comap,
    Set.mem_image, SetLike.mem_coe]

/-- The subring of a finite stage attached to an open subring is open. -/
theorem isOpen_finiteStageSubring (hA₀ : IsOpen (A₀ : Set C)) :
    IsOpen (z.finiteStageSubring A₀ F : Set (z.finiteStageRing F)) := by
  rw [finiteStageSubring_def, Subring.coe_inf, Subring.coe_map, Subring.coe_comap]
  exact (QuotientRing.isOpenMap_coe _ _ (S.polydisc F.card).isRingOfIntegralElements.isOpen).inter
    (hA₀.preimage (z.finiteStageEval F).continuous_toRingHom)

/-- The subring of a finite stage is bounded if the plus ring of the coefficient pair is bounded.
The plus ring of the target can be unbounded. -/
theorem isBounded_finiteStageSubring (hS : IsBounded (S.plus : Set A)) :
    IsBounded (z.finiteStageSubring A₀ F : Set (z.finiteStageRing F)) := by
  let q : restrictedMvPowerSeriesCompletion F.card A →+* z.finiteStageRing F :=
    Ideal.Quotient.mk _
  have hq : Continuous q := continuous_quotient_mk'
  have ho : IsOpenMap q := QuotientRing.isOpenMap_coe _
  exact ((S.isBounded_polydiscPlus hS F.card).image_of_isOpenMap hq.continuousAt ho).subset
    fun _ hx ↦ ((z.mem_finiteStageSubring A₀).mp hx).1

/-- The coefficient map sends `a ∈ S.plus` into the subring of a finite stage attached to `A₀`
if `z` sends `a` into `A₀`. -/
theorem finiteStageHom_mem_finiteStageSubring {a : A} (ha : a ∈ S.plus)
    (hz : z.toRingHom a ∈ A₀) :
    (z.finiteStageHom F).toRingHom a ∈ z.finiteStageSubring A₀ F := by
  refine (z.mem_finiteStageSubring A₀).mpr
    ⟨⟨_, (S.weightedCompletionHom isWeightFamily_one_weight).map_mem_plus a ha, ?_⟩, ?_⟩
  · rw [finiteStageHom_def, toRingHom_comp, toRingHom_quotientHom, RingHom.comp_apply]
  · rwa [← RingHom.comp_apply, ← toRingHom_comp, finiteStageEval_comp_finiteStageHom]

/-- The coordinate labelled by `a` lies in the subring of the stage attached to `A₀` exactly
when `a` lies in `A₀`. -/
@[simp]
theorem finiteStageVar_mem_finiteStageSubring {a : F} :
    z.finiteStageVar F a ∈ z.finiteStageSubring A₀ F ↔ (a.val : C) ∈ A₀ := by
  rw [mem_finiteStageSubring, finiteStageEval_finiteStageVar,
    and_iff_right (z.finiteStageVar_mem_image_polydiscPlus F a)]

/-- The transition for `F ⊆ G` preserves the subrings attached to `A₀`. -/
theorem finiteStageMap_mem_finiteStageSubring (h : F ⊆ G)
    {x : z.finiteStageRing F}
    (hx : x ∈ z.finiteStageSubring A₀ F) :
    (z.finiteStageMap h).toRingHom x ∈ z.finiteStageSubring A₀ G := by
  obtain ⟨⟨f, hf, rfl⟩, hx⟩ := (z.mem_finiteStageSubring A₀).mp hx
  refine (z.mem_finiteStageSubring A₀).mpr ⟨⟨_, (polydisc.renameHom S fun i : Fin F.card ↦
    G.equivFin ⟨_, h (F.equivFin.symm i).property⟩).map_mem_plus f hf, ?_⟩, ?_⟩
  · simpa only [toRingHom_comp, toRingHom_quotientHom, RingHom.comp_apply] using
      (congrArg (fun k ↦ k.toRingHom f) (z.finiteStageMap_comp_quotientHom h)).symm
  · rwa [← RingHom.comp_apply, ← toRingHom_comp, finiteStageEval_comp_finiteStageMap]

/-- The union of the images of the subrings of the finite stages attached to `A₀` is the
intersection of `A₀` with `U.plus`. -/
theorem iUnion_image_finiteStageSubring :
    (⋃ F : Finset U.plus,
      z.finiteStageEval F '' (z.finiteStageSubring A₀ F : Set (z.finiteStageRing F))) =
      (A₀ : Set C) ∩ U.plus := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun F ↦ ?_)
    fun a ⟨ha, hplus⟩ ↦ Set.mem_iUnion.mpr ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨f, hf, rfl⟩, hx⟩ := (z.mem_finiteStageSubring A₀).mp hx
    refine ⟨hx, (z.finiteStageEval F).map_mem_plus _ ?_⟩
    rw [← toRingHom_quotientHom (S.polydisc F.card)]
    exact map_mem_plus _ _ hf
  · let a' : U.plus := ⟨a, hplus⟩
    let b : ({a'} : Finset U.plus) := ⟨a', Finset.mem_singleton_self a'⟩
    exact ⟨{a'}, z.finiteStageVar {a'} b, (z.finiteStageVar_mem_finiteStageSubring A₀).mpr ha,
      z.finiteStageEval_finiteStageVar {a'} b⟩

/-- If the evaluation of `x` is `z(c) b` for an element `b` of both `U.plus` and `A₀`, then at a
later stage the transition of `x` is the coefficient image of `c` times an element of the subring
attached to `A₀`. -/
theorem exists_finiteStageMap_eq_mul (x : z.finiteStageRing F) (c : A) {b : C}
    (hbplus : b ∈ U.plus) (hb : b ∈ A₀)
    (hx : (z.finiteStageEval F).toRingHom x = z.toRingHom c * b) :
    ∃ G, ∃ h : F ⊆ G, ∃ y ∈ z.finiteStageSubring A₀ G,
      (z.finiteStageMap h).toRingHom x = (z.finiteStageHom G).toRingHom c * y := by
  classical
  let a : (insert ⟨b, hbplus⟩ F : Finset U.plus) := ⟨⟨b, hbplus⟩, Finset.mem_insert_self _ F⟩
  exact ⟨_, Finset.subset_insert _ F, z.finiteStageVar _ a,
    (z.finiteStageVar_mem_finiteStageSubring A₀).mpr hb,
    z.finiteStageMap_eq_finiteStageHom_mul_finiteStageVar_of_finiteStageEval_eq _ a c x hx⟩

end TauCeti.Huber.Pair.Hom
