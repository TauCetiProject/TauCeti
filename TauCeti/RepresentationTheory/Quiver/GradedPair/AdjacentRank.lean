/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.GenericLocus
public import TauCeti.RepresentationTheory.Quiver.Multisegment.EndpointPoset
import TauCeti.Data.Fintype.Fiber
import TauCeti.RepresentationTheory.Quiver.GradedPair.BlockCoordinates

/-!
# Generic ranks across an adjacent cut

For the standard raising pair of a multisegment, the generic rank of the commuting lowering
arrow from degree `a + 1` to degree `a` is the endpoint matching number of the adjacent cut.
The square cut matrix pads missing rows and columns with zeros. Its allowed positions are
exactly the strict endpoint comparisons of cut occurrences, and each allowed position has its
own independent centralizer coefficient.

Combining the rank identity with the matching and width identity gives the weighted
inclusion-chain formula for the adjacent generic rank.

## References

* C. Mœglin, J.-L. Waldspurger, *Sur l'involution de Zelevinski*, J. reine angew. Math. 372
  (1986), 136–177, Lemma II.4.
* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math.
  Extra Vol. ICM 1998, III, 409–417, Theorem 1.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, Proposition 3.7.
-/

public noncomputable section

open Module

namespace TauCeti.Multisegment

private abbrev CutIndex (m : Multisegment) (a : ℤ) :=
  {i : Fin m.card // a ∈ occurrenceInterval m i ∨ a + 1 ∈ occurrenceInterval m i}

private theorem exists_cutIndexEquiv (m : Multisegment) (a : ℤ) :
    ∃ e : Fin (cutPart m a).card ≃ CutIndex m a,
      ∀ i, occurrenceInterval m (e i).val = occurrenceInterval (cutPart m a) i := by
  classical
  have hmap : Finset.univ.val.map (fun i : CutIndex m a ↦ occurrenceInterval m i.val) =
      cutPart m a := by
    have h := Finset.univ_val_map_subtype_restrict (occurrenceInterval m)
      (fun i ↦ a ∈ occurrenceInterval m i ∨ a + 1 ∈ occurrenceInterval m i)
    rw [Finset.filter_val] at h
    have hfilter := Multiset.filter_map (fun s : IntInterval ↦ a ∈ s ∨ a + 1 ∈ s)
      (occurrenceInterval m) Finset.univ.val
    rw [map_univ_occurrenceInterval] at hfilter
    refine h.trans (hfilter.symm.trans (Multiset.ext.mpr fun s ↦ ?_))
    rw [count_cutPart, Multiset.count_filter]
  obtain ⟨e, he⟩ := Function.exists_equiv_of_occCount_eq
    (u := occurrenceInterval (cutPart m a))
    (v := fun i : CutIndex m a ↦ occurrenceInterval m i.val)
    (fun s ↦ by simp only [Function.occCount_eq_count_map_univ, hmap, map_univ_occurrenceInterval])
  exact ⟨e, congrFun he⟩

variable {m : Multisegment} {a : ℤ}

/-- At the cut, increasing endpoints force the target and source degrees to be present. -/
private theorem endpointBefore_cut_iff {i j : CutIndex m a} :
    endpointBefore m i.val j.val ↔
      (occurrenceInterval m i.val).Precedes (occurrenceInterval m j.val) ∧
      a + 1 ∈ occurrenceInterval m j.val ∧ a ∈ occurrenceInterval m i.val := by
  have hi := i.property
  have hj := j.property
  simp only [endpointBefore_def, IntInterval.precedes_def, NonemptyInterval.mem_def] at *
  omega

private def cutCoordinates (e : Fin (cutPart m a).card ≃ CutIndex m a) :
    (standardSpace m).Carrier →ₗ[ℂ] (Fin (cutPart m a).card → ℂ) :=
  LinearMap.pi fun i ↦ standardCoord m (e i).val a

private theorem cutCoordinates_injOn (e : Fin (cutPart m a).card ≃ CutIndex m a) :
    Set.InjOn (cutCoordinates e) ((standardSpace m).grade a : Set (standardSpace m).Carrier) := by
  intro v hv w hw h
  apply ext_standardCoord
  intro i b
  by_cases hb : b = a
  · subst b
    by_cases ha : a ∈ occurrenceInterval m i
    · obtain ⟨j, hj⟩ := e.surjective ⟨i, Or.inl ha⟩
      simpa only [cutCoordinates, LinearMap.pi_apply, hj] using congrFun h j
    · simp [ha]
  · rw [standardCoord_eq_zero_of_mem_grade hv hb, standardCoord_eq_zero_of_mem_grade hw hb]

private def cutMatrix (e : Fin (cutPart m a).card ≃ CutIndex m a)
    (L : (standardPair m .up).centralizer) : Matrix (Fin (cutPart m a).card)
      (Fin (cutPart m a).card) ℂ :=
  fun i j ↦ cutCoordinates e
    ((L : Module.End ℂ (standardSpace m).Carrier) (standardVector m (e j).val (a + 1))) i

private theorem cutMatrix_rank (e : Fin (cutPart m a).card ≃ CutIndex m a)
    (L : (standardPair m .up).centralizer) :
    (cutMatrix e L).rank = ((standardPair m .up).oppositePair L).pathRank (a + 1) 1 := by
  let f := (L : Module.End ℂ (standardSpace m).Carrier)
  let U := ((standardSpace m).grade (a + 1)).map f
  have hU : U ≤ (standardSpace m).grade a := by
    rintro _ ⟨v, hv, rfl⟩
    have h := (GradedPair.isHomogeneous_of_mem_centralizer L.property).map_mem hv
    simpa only [StepDirection.step_up, add_neg_cancel_right] using h
  have hinj : Function.Injective ((cutCoordinates e).domRestrict U) := fun v w h ↦
    Subtype.ext (cutCoordinates_injOn e (hU v.property) (hU w.property) h)
  have hrank := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_domRestrict] at hrank
  -- The columns span the image of the source grade in cut coordinates.
  have hspan : U.map (cutCoordinates e) = LinearMap.range (cutMatrix e L).mulVecLin := by
    dsimp only [U]
    rw [Matrix.range_mulVecLin, ← Submodule.map_comp, grade_standardSpace, Submodule.map_span,
      ← Set.range_comp]
    apply Submodule.span_eq_span
    · rintro _ ⟨j, rfl⟩
      by_cases hj : a + 1 ∈ occurrenceInterval m j
      · obtain ⟨k, hk⟩ := e.surjective ⟨j, Or.inr hj⟩
        refine Submodule.subset_span ⟨k, funext fun i ↦ ?_⟩
        simp only [Matrix.col, Matrix.transpose_apply, cutMatrix, hk]
        rfl
      · simp [standardVector_of_notMem hj]
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨(e j).val, rfl⟩
  rw [hspan, Matrix.finrank_range_mulVecLin] at hrank
  rw [GradedPair.pathRank_def, pow_one, GradedPair.operator_oppositePair]
  exact hrank

open Classical in
private theorem cutMatrix_apply (e : Fin (cutPart m a).card ≃ CutIndex m a)
    (L : (standardPair m .up).centralizer) (i j : Fin (cutPart m a).card) :
    cutMatrix e L i j = if h : endpointBefore m (e i).val (e j).val then
      centralizerCoeffEquiv m L ⟨((e i).val, (e j).val), (endpointBefore_cut_iff.mp h).1⟩
      else 0 := by
  simp only [cutMatrix, cutCoordinates, LinearMap.pi_apply]
  have h := standardCoord_apply_standardVector_eq L.property (e i).val (e j).val (a + 1)
  rw [add_sub_cancel_right] at h
  by_cases hbefore : endpointBefore m (e i).val (e j).val
  · rw [dite_eq_left hbefore, centralizerCoeffEquiv_apply]
    simpa only [ite_eq_left (endpointBefore_cut_iff.mp hbefore)] using h
  · rw [dite_eq_right hbefore]
    simpa only [ite_eq_right (mt endpointBefore_cut_iff.mpr hbefore)] using h

private theorem exists_cutMatrix_eq (e : Fin (cutPart m a).card ≃ CutIndex m a)
    {A : Matrix (Fin (cutPart m a).card) (Fin (cutPart m a).card) ℂ}
    (hA : ∀ i j, A i j ≠ 0 → endpointBefore m (e i).val (e j).val) :
    ∃ L : (standardPair m .up).centralizer, cutMatrix e L = A := by
  let place : {p : Fin (cutPart m a).card × Fin (cutPart m a).card //
      endpointBefore m (e p.1).val (e p.2).val} → PrecedesPair m :=
    fun p ↦ ⟨((e p.val.1).val, (e p.val.2).val), (endpointBefore_cut_iff.mp p.property).1⟩
  have hinj : Function.Injective place := by
    intro p q hpq
    have h := congrArg Subtype.val hpq
    exact Subtype.ext (Prod.ext
      (e.injective (Subtype.ext (congrArg Prod.fst h)))
      (e.injective (Subtype.ext (congrArg Prod.snd h))))
  let coeff := Function.extend place (fun p ↦ A p.val.1 p.val.2) (fun _ ↦ 0)
  refine ⟨(centralizerCoeffEquiv m).symm coeff, Matrix.ext fun i j ↦ ?_⟩
  rw [cutMatrix_apply]
  split_ifs with h
  · rw [LinearEquiv.apply_symm_apply]
    exact hinj.extend_apply _ _ ⟨(i, j), h⟩
  · exact (not_ne_iff.mp (mt (hA i j) h)).symm

/-- The generic rank of the commuting lowering arrow from degree `a + 1` to degree `a` of the
standard raising pair equals the endpoint matching number of the adjacent cut. -/
theorem genericPathRank_standardPair_up_adjacent (m : Multisegment) (a : ℤ) :
    (standardPair m .up).genericPathRank (a + 1) 1 = matchingNumber (cutPart m a) := by
  classical
  obtain ⟨e, he⟩ := exists_cutIndexEquiv m a
  have horder (i j) : endpointBefore m (e i).val (e j).val ↔
      endpointBefore (cutPart m a) i j := by
    simp only [endpointBefore_def, he]
  refine le_antisymm ((GradedPair.genericPathRank_le_iff _ _ _ _).2 fun L ↦ ?_) ?_
  · rw [← cutMatrix_rank e L]
    apply rank_le_matchingNumber
    intro i j hij
    refine (horder i j).mp ?_
    by_contra h
    exact hij (by rw [cutMatrix_apply, dite_eq_right h])
  · obtain ⟨A, hA, hmax⟩ := exists_rank_eq_matchingNumber ℂ (cutPart m a)
    obtain ⟨L, hL⟩ := exists_cutMatrix_eq e (fun i j h ↦ (horder i j).mpr (hA i j h))
    rw [← hmax, ← hL, cutMatrix_rank]
    exact (standardPair m .up).pathRank_le_genericPathRank L (a + 1) 1

/-- The adjacent Knight–Zelevinsky rank formula: the generic lowering rank plus the maximum
multiplicity-weighted inclusion-chain size equals the number of occurrences in the cut. -/
theorem genericPathRank_standardPair_up_adjacent_add_chainWeight (m : Multisegment) (a : ℤ) :
    (standardPair m .up).genericPathRank (a + 1) 1 + chainWeight m a = (cutPart m a).card := by
  rw [genericPathRank_standardPair_up_adjacent, matchingNumber_cutPart_add_chainWeight]

end TauCeti.Multisegment
