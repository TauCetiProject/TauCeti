/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.BlockCoordinates
public import TauCeti.RepresentationTheory.Quiver.GradedPair.GenericLocus
public import TauCeti.RepresentationTheory.Quiver.Multisegment.EndpointPoset
import TauCeti.Data.Fintype.Fiber

/-!
# Adjacent generic ranks of commuting lowering operators

Let `N` be the standard raising operator of a multisegment `m`, and let `L` range over the
lowering operators of degree `-1` commuting with `N`. This file computes the generic rank of the
component `L : V_{a + 1} → V_a` between two adjacent grades: it is the matching number of the
strict endpoint order on the occurrences of the adjacent cut `cutPart m a`, the occurrences of
`m` containing `a` or `a + 1`. By Dilworth's theorem in the form
`TauCeti.Multisegment.matchingNumber_cutPart_add_chainWeight`, the generic rank is therefore the
number of cut occurrences minus the weighted inclusion-chain maximum `chainWeight m a`.

In the standard bases, the component of `L` from grade `a + 1` to grade `a` is a matrix indexed by
the cut occurrences. By the block coordinates of `TauCeti.Multisegment.centralizerCoeffEquiv`,
its entry at a target occurrence `i` and a source occurrence `j` is the independent coefficient of
the ordered pair `(i, j)` when the interval of `i` precedes that of `j`, contains `a`, and the
interval of `j` contains `a + 1`, and zero otherwise. On the cut, an edge `i → j` of the strict
endpoint order automatically satisfies these three conditions, so the possible supports are
exactly the matrices supported on the endpoint order. Their largest rank is the matching number
(`TauCeti.Multisegment.rank_le_matchingNumber` and
`TauCeti.Multisegment.exists_rank_eq_matchingNumber`).

Only the single arrow between adjacent grades enters: a coordinate can recur in a power of `L`,
so nothing is claimed here about longer paths.

## Main results

* `TauCeti.Multisegment.pathRank_oppositePair_standardPair_up_le_matchingNumber`: every commuting
  lowering operator has rank at most `matchingNumber (cutPart m a)` from grade `a + 1` to grade
  `a`.
* `TauCeti.Multisegment.genericPathRank_standardPair_up_eq_matchingNumber`: the generic rank of
  this component is `matchingNumber (cutPart m a)`.
* `TauCeti.Multisegment.genericPathRank_standardPair_up_add_chainWeight`: the generic rank plus
  the weighted inclusion-chain maximum `chainWeight m a` is the number of occurrences of
  `cutPart m a`.

## References

* C. Mœglin, J.-L. Waldspurger, *Sur l'involution de Zelevinski*, J. reine angew. Math. 372
  (1986), 136–177, Lemme II.4, pp. 160–161.
* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math.
  Extra Vol. ICM 1998, III, 409–417, §3, Theorem 1.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, Proposition 3.7.
-/

public section

open Module

namespace TauCeti.Multisegment

variable {m : Multisegment}

/-! ### Labels of the adjacent cut -/

/-- On the adjacent cut, an edge of the strict endpoint order is an allowed block: if two
intervals meeting `{a, a + 1}` have strictly increasing endpoints, then the first precedes the
second, contains `a`, and the second contains `a + 1`. -/
private theorem precedes_and_mem_of_endpoint {s t : IntInterval} {a : ℤ}
    (hs : a ∈ s ∨ a + 1 ∈ s) (ht : a ∈ t ∨ a + 1 ∈ t) (h₁ : s.fst < t.fst) (h₂ : s.snd < t.snd) :
    s.Precedes t ∧ a ∈ s ∧ a + 1 ∈ t := by
  simp only [IntInterval.precedes_def, NonemptyInterval.mem_def] at hs ht ⊢
  omega

/-- The occurrence labels of `m` whose intervals meet `{a, a + 1}` carry the multiset
`cutPart m a`, so they are matched with the labels of `cutPart m a` preserving intervals. -/
private theorem exists_cutLabelEquiv (m : Multisegment) (a : ℤ) :
    ∃ σ : Fin (cutPart m a).card ≃
        {i : Fin m.card // a ∈ occurrenceInterval m i ∨ a + 1 ∈ occurrenceInterval m i},
      ∀ x, occurrenceInterval m (σ x) = occurrenceInterval (cutPart m a) x := by
  classical
  obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_map_univ_eq
    (u := occurrenceInterval (cutPart m a))
    (v := fun i : {i : Fin m.card // a ∈ occurrenceInterval m i ∨ a + 1 ∈ occurrenceInterval m i}
      ↦ occurrenceInterval m i) (by
      rw [map_univ_occurrenceInterval,
        show cutPart m a = m.filter fun s ↦ a ∈ s ∨ a + 1 ∈ s from
          Multiset.ext.2 fun s ↦ by rw [count_cutPart, Multiset.count_filter]]
      conv_lhs => rw [← map_univ_occurrenceInterval m]
      rw [Multiset.filter_map, ← Finset.filter_val, ← Finset.subtype_map, Finset.subtype_univ,
        Finset.map_val, Multiset.map_map]
      rfl)
  exact ⟨σ, fun x ↦ congrFun hσ x⟩

variable (m) in
/-- A matching of the labels of `cutPart m a` with the labels of `m` meeting `{a, a + 1}`,
preserving intervals. -/
private noncomputable def cutLabelEquiv (a : ℤ) : Fin (cutPart m a).card ≃
    {i : Fin m.card // a ∈ occurrenceInterval m i ∨ a + 1 ∈ occurrenceInterval m i} :=
  Classical.choose (exists_cutLabelEquiv m a)

private theorem occurrenceInterval_cutLabelEquiv (a : ℤ) (x : Fin (cutPart m a).card) :
    occurrenceInterval m (cutLabelEquiv m a x) = occurrenceInterval (cutPart m a) x :=
  Classical.choose_spec (exists_cutLabelEquiv m a) x

/-! ### The adjacent component in block coordinates -/

/-- The matrix entry of a commuting lowering operator from the standard vector of `(j, a + 1)` to
the label `(i, a)` is the block coefficient of `(i, j)` when the interval of `i` precedes that of
`j` and the two labels are valid, and zero otherwise. -/
private theorem standardCoord_apply_standardVector_add_one (L : (standardPair m .up).centralizer)
    (i j : Fin m.card) (a : ℤ) :
    standardCoord m i a ((L : Module.End ℂ (standardSpace m).Carrier) (standardVector m j (a + 1)))
      = if h : (occurrenceInterval m i).Precedes (occurrenceInterval m j) ∧
          a ∈ occurrenceInterval m i ∧ a + 1 ∈ occurrenceInterval m j then
          centralizerCoeffEquiv m L ⟨(i, j), h.1⟩ else 0 := by
  by_cases hj : a + 1 ∈ occurrenceInterval m j
  · by_cases hi : a ∈ occurrenceInterval m i
    · have h := standardCoord_apply_standardVector_of_mem_centralizer L hj
        (by rwa [add_sub_cancel_right])
      rw [add_sub_cancel_right] at h
      rw [h]
      by_cases hp : (occurrenceInterval m i).Precedes (occurrenceInterval m j)
      · rw [dite_eq_left hp, dite_eq_left ⟨hp, hi, hj⟩]
      · rw [dite_eq_right hp, dite_eq_right fun h' ↦ hp h'.1]
    · rw [standardCoord_of_notMem hi, LinearMap.zero_apply, dite_eq_right fun h' ↦ hi h'.2.1]
  · rw [standardVector_of_notMem hj, map_zero, map_zero, dite_eq_right fun h' ↦ hj h'.2.2]

variable (m) in
/-- The component from grade `a + 1` to grade `a` of a commuting lowering operator, as a matrix
indexed by the labels of `cutPart m a` through `cutLabelEquiv`. -/
private noncomputable def cutMatrix (L : (standardPair m .up).centralizer) (a : ℤ) :
    Matrix (Fin (cutPart m a).card) (Fin (cutPart m a).card) ℂ :=
  Matrix.of fun x y ↦ standardCoord m (cutLabelEquiv m a x) a
    ((L : Module.End ℂ (standardSpace m).Carrier) (standardVector m (cutLabelEquiv m a y) (a + 1)))

/-- A vector of degree `a` is recovered from its coordinates at the labels of the adjacent cut. -/
private theorem sum_standardCoord_smul_standardVector {a : ℤ} {v : (standardSpace m).Carrier}
    (hv : v ∈ (standardSpace m).grade a) :
    ∑ x, standardCoord m (cutLabelEquiv m a x) a v • standardVector m (cutLabelEquiv m a x) a =
      v := by
  classical
  refine ext_standardCoord fun k b ↦ ?_
  simp only [map_sum, map_smul, standardCoord_standardVector, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hb : a = b ∧ b ∈ occurrenceInterval m k
  · obtain ⟨rfl, hk⟩ := hb
    -- The label `k` contains `a`, so it is a cut label; only its term survives.
    let x₀ := (cutLabelEquiv m a).symm ⟨k, Or.inl hk⟩
    have hx₀ : (cutLabelEquiv m a x₀ : Fin m.card) = k := by simp [x₀]
    rw [Fintype.sum_eq_single x₀ fun x hx ↦ ite_eq_right fun h ↦ hx ((cutLabelEquiv m a).injective
      (Subtype.ext (h.1.trans hx₀.symm))), ite_eq_left ⟨hx₀, rfl, hk⟩, hx₀]
  · rw [Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hb h.2]
    by_cases hab : a = b
    · subst hab
      rw [standardCoord_of_notMem fun h ↦ hb ⟨rfl, h⟩, LinearMap.zero_apply]
    · exact (standardCoord_eq_zero_of_mem_grade hv (Ne.symm hab) k).symm

/-- The path rank of a commuting lowering operator from grade `a + 1` is the rank of its matrix on
the labels of the adjacent cut. -/
private theorem pathRank_oppositePair_eq_rank_cutMatrix (L : (standardPair m .up).centralizer)
    (a : ℤ) :
    ((standardPair m .up).oppositePair L).pathRank (a + 1) 1 = (cutMatrix m L a).rank := by
  classical
  let σ := cutLabelEquiv m a
  let Ψ := Fintype.linearCombination ℂ fun y ↦ standardVector m (σ y) (a + 1)
  let Φ : (standardSpace m).Carrier →ₗ[ℂ] Fin (cutPart m a).card → ℂ :=
    LinearMap.pi fun x ↦ standardCoord m (σ x) a
  let Ψ' := Fintype.linearCombination ℂ fun x ↦ standardVector m (σ x) a
  -- The source grade is spanned by the standard vectors of the cut labels containing `a + 1`.
  have hΨ : LinearMap.range Ψ = (standardSpace m).grade (a + 1) := by
    rw [Fintype.range_linearCombination, grade_standardSpace]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨j, rfl⟩
      by_cases hj : a + 1 ∈ occurrenceInterval m j
      · refine Submodule.subset_span ⟨σ.symm ⟨j, Or.inr hj⟩, ?_⟩
        simp
      · simp [standardVector_of_notMem hj]
  -- The image lies in grade `a`, where `Ψ' ∘ Φ` is the identity.
  have hW : LinearMap.range (L.val ∘ₗ Ψ) ≤ (standardSpace m).grade a := by
    rw [LinearMap.range_comp, hΨ, Submodule.map_le_iff_le_comap]
    intro v hv
    have := (GradedPair.isHomogeneous_of_mem_centralizer L.property).map_mem hv
    rwa [StepDirection.step_up, add_neg_cancel_right] at this
  have hid : ∀ w ∈ (standardSpace m).grade a, Ψ' (Φ w) = w := fun w hw ↦ by
    simpa [Ψ', Φ, Fintype.linearCombination_apply] using sum_standardCoord_smul_standardVector hw
  have hrecon : (LinearMap.range (L.val ∘ₗ Ψ)).map (Ψ' ∘ₗ Φ) = LinearMap.range (L.val ∘ₗ Ψ) := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨v, hv, hid v (hW hv)⟩⟩
    rintro ⟨w, hw, rfl⟩
    rw [LinearMap.comp_apply, hid w (hW hw)]
    exact hw
  -- In coordinates the component is multiplication by `cutMatrix m L a`.
  have hmat : Φ ∘ₗ L.val ∘ₗ Ψ = (cutMatrix m L a).mulVecLin := by
    refine LinearMap.pi_ext' fun y ↦ LinearMap.ext_ring (funext fun x ↦ ?_)
    simp [Φ, Ψ, cutMatrix, Matrix.mulVec, dotProduct, Pi.single_apply, σ]
  rw [GradedPair.pathRank_def, GradedPair.operator_oppositePair, pow_one, ← hΨ,
    ← LinearMap.range_comp, ← Matrix.finrank_range_mulVecLin, ← hmat,
    LinearMap.range_comp (L.val ∘ₗ Ψ) Φ]
  refine le_antisymm ?_ (Submodule.finrank_map_le _ _)
  conv_lhs => rw [← hrecon, Submodule.map_comp]
  exact Submodule.finrank_map_le _ _

/-! ### The adjacent generic rank -/

/-- Every lowering operator commuting with the standard raising operator of `m` has rank at most
the matching number of the adjacent cut `cutPart m a` from grade `a + 1` to grade `a`. -/
theorem pathRank_oppositePair_standardPair_up_le_matchingNumber
    (L : (standardPair m .up).centralizer) (a : ℤ) :
    ((standardPair m .up).oppositePair L).pathRank (a + 1) 1 ≤ matchingNumber (cutPart m a) := by
  rw [pathRank_oppositePair_eq_rank_cutMatrix]
  refine rank_le_matchingNumber fun x y hxy ↦ ?_
  rw [cutMatrix, Matrix.of_apply, standardCoord_apply_standardVector_add_one] at hxy
  rw [dite_ne_right_iff] at hxy
  obtain ⟨⟨hp, -, -⟩, -⟩ := hxy
  rw [IntInterval.precedes_def, occurrenceInterval_cutLabelEquiv,
    occurrenceInterval_cutLabelEquiv] at hp
  exact endpointBefore_def.2 ⟨hp.1, hp.2.2⟩

/-- Some lowering operator commuting with the standard raising operator of `m` has rank exactly
the matching number of the adjacent cut `cutPart m a` from grade `a + 1` to grade `a`. -/
private theorem exists_pathRank_oppositePair_standardPair_up_eq_matchingNumber (a : ℤ) :
    ∃ L : (standardPair m .up).centralizer,
      ((standardPair m .up).oppositePair L).pathRank (a + 1) 1 = matchingNumber (cutPart m a) := by
  classical
  obtain ⟨A, hA, hrank⟩ := exists_rank_eq_matchingNumber ℂ (cutPart m a)
  -- Put the entries of `A` on the allowed pairs of cut labels, and zero elsewhere.
  let f : PrecedesPair m → ℂ := fun p ↦
    if h : (a ∈ occurrenceInterval m p.val.1 ∨ a + 1 ∈ occurrenceInterval m p.val.1) ∧
        (a ∈ occurrenceInterval m p.val.2 ∨ a + 1 ∈ occurrenceInterval m p.val.2) then
      A ((cutLabelEquiv m a).symm ⟨p.val.1, h.1⟩) ((cutLabelEquiv m a).symm ⟨p.val.2, h.2⟩)
    else 0
  refine ⟨(centralizerCoeffEquiv m).symm f, ?_⟩
  rw [pathRank_oppositePair_eq_rank_cutMatrix, ← hrank]
  congr 1
  ext x y
  rw [cutMatrix, Matrix.of_apply, standardCoord_apply_standardVector_add_one,
    LinearEquiv.apply_symm_apply]
  have hx := (cutLabelEquiv m a x).property
  have hy := (cutLabelEquiv m a y).property
  split_ifs with h
  · simp [f, hx, hy]
  · -- A nonzero entry of `A` is an endpoint edge, hence an allowed pair of the cut.
    by_contra hne
    have hxy := hA x y (Ne.symm hne)
    rw [endpointBefore_def, ← occurrenceInterval_cutLabelEquiv,
      ← occurrenceInterval_cutLabelEquiv] at hxy
    exact h (precedes_and_mem_of_endpoint hx hy hxy.1 hxy.2)

/-- **Adjacent generic rank.** The generic rank from grade `a + 1` to grade `a` of the lowering
operators commuting with the standard raising operator of `m` is the matching number of the strict
endpoint order on the adjacent cut `cutPart m a`. -/
theorem genericPathRank_standardPair_up_eq_matchingNumber (a : ℤ) :
    (standardPair m .up).genericPathRank (a + 1) 1 = matchingNumber (cutPart m a) := by
  refine le_antisymm (((standardPair m .up).genericPathRank_le_iff _ _ _).2 fun L ↦
    pathRank_oppositePair_standardPair_up_le_matchingNumber L a) ?_
  obtain ⟨L, hL⟩ := exists_pathRank_oppositePair_standardPair_up_eq_matchingNumber (m := m) a
  exact hL ▸ (standardPair m .up).pathRank_le_genericPathRank L (a + 1) 1

/-- The generic rank from grade `a + 1` to grade `a` of the lowering operators commuting with the
standard raising operator of `m`, plus the weighted inclusion-chain maximum `chainWeight m a`, is
the number of occurrences of `m` containing `a` or `a + 1`. -/
theorem genericPathRank_standardPair_up_add_chainWeight (a : ℤ) :
    (standardPair m .up).genericPathRank (a + 1) 1 + chainWeight m a = (cutPart m a).card := by
  rw [genericPathRank_standardPair_up_eq_matchingNumber, matchingNumber_cutPart_add_chainWeight]

end TauCeti.Multisegment
