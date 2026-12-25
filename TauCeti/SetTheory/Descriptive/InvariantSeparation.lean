/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.BorelColoring
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Invariant Lusin separation and invariant independent supersets

Lusin's separation theorem (`MeasureTheory.AnalyticSet.measurablySeparable`) separates two
disjoint analytic sets by a Borel set. This file proves its invariant form: for an equivalence
relation `E` with analytic graph, two analytic sets no point of which is `E`-equivalent to a point
of the other are separated by an `E`-invariant Borel set. A set `C` is `E`-invariant when it equals
its saturation `Quotient.mk E ⁻¹' (Quotient.mk E '' C)`, and the `E`-invariant Borel sets are
exactly the preimages of the measurable sets of Mathlib's quotient σ-algebra on `Quotient E`. So
the invariant form is Lusin separation in `Quotient E`: the images of the two sets are measurably
separable there.

The separator is built by alternating Lusin separation with saturation. Separate the saturation
of `A` from the saturation of `B` by a Borel set, then the saturation of that Borel set (analytic,
as a Borel set has analytic saturation under an analytic relation) from the saturation of `B`, and
so on; the union of these countably many Borel sets is Borel, and it is invariant because each
stage contains the saturation of the previous one.

The same alternation with saturation gives invariant independent supersets. For `E ≤ F`, the
`E`-saturation of a set independent for `F ∖ E` is still independent for `F ∖ E`, so alternating
the Kechris–Solecki–Todorcevic lemma (`SetRel.exists_measurableSet_isIndependent_superset`) with
`E`-saturation puts an analytic independent set inside an `E`-invariant Borel independent set.

Countable families of measurable sets of `Quotient E` separating its points are how the classes of
`E` are separated by invariant Borel sets, so this is the input for showing that an equivalence
relation is smooth by separating its classes, for instance that a closed equivalence relation on a
Polish space is smooth.

## Main results

* `Setoid.measurablySeparable_image_quotientMk`: for `E` with analytic graph on a Hausdorff space
  whose σ-algebra contains the Borel sets, the images in `Quotient E` of two analytic sets with
  disjoint images are measurably separable.
* `Setoid.exists_invariant_measurableSet_separating`: the same separation stated in the space: an
  `E`-invariant measurable set (Borel, for the Borel σ-algebra) contains `A` and misses `B`.
* `Setoid.exists_invariant_measurableSet_isIndependent_superset`: for `E ≤ F`, `E` bi-analytic and
  `F` analytic, an analytic set independent for `F ∖ E` lies in an `E`-invariant measurable set
  (Borel, for the Borel σ-algebra) independent for `F ∖ E`.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Theorem 14.7 (the Lusin separation theorem).
* S. Gao, *Invariant Descriptive Set Theory*, CRC Press, 2009 (separation by invariant Borel
  sets for analytic equivalence relations, by alternating separation and saturation).
* B. D. Miller, *Lecture III: the Harrington–Kechris–Louveau theorem* (2009), p. 1, Propositions 1
  and 2 (invariant separation and invariant independent supersets).
-/

public section

open MeasureTheory Set

namespace Setoid

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Alternating a step with saturation.** If every set with analytic saturation and property
`P` has its saturation inside a Borel set with property `P`, then an analytic set with property `P`
lies in the first of an increasing sequence of Borel sets with property `P` whose union is
invariant. -/
private theorem exists_saturating_chain [MeasurableSpace X] [BorelSpace X] {E : Setoid X}
    (hE : AnalyticSet {p : X × X | E p.1 p.2}) {P : Set X → Prop} {A : Set X} (hA : AnalyticSet A)
    (hPA : P A) (step : ∀ S, AnalyticSet (Quotient.mk E ⁻¹' (Quotient.mk E '' S)) → P S →
      ∃ T, MeasurableSet T ∧ Quotient.mk E ⁻¹' (Quotient.mk E '' S) ⊆ T ∧ P T) :
    ∃ T : ℕ → Set X, (∀ n, MeasurableSet (T n) ∧ P (T n)) ∧ A ⊆ T 0 ∧ Monotone T ∧
      Quotient.mk E ⁻¹' (Quotient.mk E '' ⋃ n, T n) = ⋃ n, T n := by
  -- Iterate the step on Borel sets, starting from `A`; Borel sets have analytic saturations.
  obtain ⟨T₀, hT₀, hAT₀, hT₀P⟩ := step A (hE.preimage_image_quotientMk hA) hPA
  choose next hnext hsub hP using fun T : {T : Set X // MeasurableSet T ∧ P T} ↦
    step T.val (hE.preimage_image_quotientMk_measurableSet T.property.1) T.property.2
  let f := fun T ↦ (⟨next T, hnext T, hP T⟩ : {T : Set X // MeasurableSet T ∧ P T})
  let T n := (f^[n] ⟨T₀, hT₀, hT₀P⟩).val
  have hTsucc (n : ℕ) : Quotient.mk E ⁻¹' (Quotient.mk E '' T n) ⊆ T (n + 1) := by
    simp only [T, Function.iterate_succ_apply']
    exact hsub _
  refine ⟨T, fun n ↦ (f^[n] ⟨T₀, hT₀, hT₀P⟩).property,
    (subset_preimage_image _ A).trans hAT₀,
    monotone_nat_of_le_succ fun n ↦ (subset_preimage_image _ _).trans (hTsucc n), ?_⟩
  -- The union of the stages is invariant, as each stage contains the saturation of the last.
  refine (subset_preimage_image _ _).antisymm' ?_
  rw [image_iUnion, preimage_iUnion]
  exact iUnion_subset fun n ↦ (hTsucc n).trans (subset_iUnion T (n + 1))

/-- Invariant Lusin separation in the quotient, for the Borel σ-algebra itself. The construction
needs the stages to be Borel, so that their saturations are analytic. -/
private theorem measurablySeparable_image_quotientMk_of_borelSpace [MeasurableSpace X]
    [BorelSpace X] (E : Setoid X)
    (hE : AnalyticSet {p : X × X | E p.1 p.2}) {A B : Set X} (hA : AnalyticSet A)
    (hB : AnalyticSet B) (hAB : Disjoint (Quotient.mk E '' A) (Quotient.mk E '' B)) :
    MeasurablySeparable (Quotient.mk E '' A) (Quotient.mk E '' B) := by
  -- One step: a set with analytic saturation, whose classes avoid those of `B`, has its
  -- saturation inside a Borel set whose classes still avoid those of `B`.
  obtain ⟨T, hT, hAT, -, hsat⟩ := exists_saturating_chain
      (P := fun S ↦ Disjoint (Quotient.mk E '' S) (Quotient.mk E '' B)) hE hA hAB
      fun S hS hSB ↦ by
    obtain ⟨T, hST, hTB, hT⟩ :=
      hS.measurablySeparable (hE.preimage_image_quotientMk hB) (hSB.preimage _)
    exact ⟨T, hT, hST, disjoint_image_left.2 hTB.symm⟩
  refine ⟨Quotient.mk E '' ⋃ n, T n, image_mono (hAT.trans (subset_iUnion T 0)), ?_, ?_⟩
  · rw [image_iUnion]
    exact disjoint_iUnion_right.2 fun n ↦ (hT n).2.symm
  · rw [measurableSet_quotient, Quotient.mk''_eq_mk, hsat]
    exact MeasurableSet.iUnion fun n ↦ (hT n).1

omit [TopologicalSpace X] [T2Space X] in
/-- The saturation of a set independent for `F ∖ E` is still independent for `F ∖ E`, when
`E ≤ F`: `E`-equivalent points have the same `F`-relations and the same `E`-relations. -/
private theorem isIndependent_preimage_image_quotientMk {E F : Setoid X} (hEF : E ≤ F)
    {A : Set X} (hA : SetRel.IsIndependent {p : X × X | F p.1 p.2 ∧ ¬ E p.1 p.2} A) :
    SetRel.IsIndependent {p : X × X | F p.1 p.2 ∧ ¬ E p.1 p.2}
      (Quotient.mk E ⁻¹' (Quotient.mk E '' A)) := by
  rw [SetRel.isIndependent_iff] at hA ⊢
  rintro x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩ ⟨hFxy, hExy⟩
  have hxa : E a x := Quotient.exact hxa
  have hyb : E b y := Quotient.exact hyb
  refine hA ha hb ⟨F.trans (hEF hxa) (F.trans hFxy (F.symm (hEF hyb))), fun hab => hExy ?_⟩
  exact E.trans (E.symm hxa) (E.trans hab hyb)

/-- Invariant independent supersets, for the Borel σ-algebra itself. -/
private theorem exists_invariant_measurableSet_isIndependent_superset_of_borelSpace
    [MeasurableSpace X] [BorelSpace X] (E F : Setoid X) (hE : AnalyticSet {p : X × X | E p.1 p.2})
    (hEc : AnalyticSet {p : X × X | ¬ E p.1 p.2}) (hF : AnalyticSet {p : X × X | F p.1 p.2})
    (hEF : E ≤ F) {A : Set X} (hA : AnalyticSet A)
    (hind : SetRel.IsIndependent {p : X × X | F p.1 p.2 ∧ ¬ E p.1 p.2} A) :
    ∃ B, MeasurableSet B ∧ Quotient.mk E ⁻¹' (Quotient.mk E '' B) = B ∧ A ⊆ B ∧
      SetRel.IsIndependent {p : X × X | F p.1 p.2 ∧ ¬ E p.1 p.2} B := by
  set G : SetRel X X := {p : X × X | F p.1 p.2 ∧ ¬ E p.1 p.2}
  have hG : AnalyticSet G := hF.inter hEc
  -- One step: a set with analytic saturation, independent for `G`, has its saturation inside a
  -- Borel set independent for `G`.
  obtain ⟨T, hT, hAT, hmono, hsat⟩ := exists_saturating_chain (P := G.IsIndependent) hE hA hind
    fun S hS hSG ↦
    SetRel.exists_measurableSet_isIndependent_superset hG hS
      (isIndependent_preimage_image_quotientMk hEF hSG)
  refine ⟨⋃ n, T n, MeasurableSet.iUnion fun n ↦ (hT n).1, hsat, hAT.trans (subset_iUnion T 0), ?_⟩
  -- The stages increase, so the square of the union is the union of their squares.
  rw [SetRel.isIndependent_iff_disjoint_prod, ← iUnion_prod_of_monotone hmono hmono,
    disjoint_iUnion_left]
  exact fun n ↦ SetRel.isIndependent_iff_disjoint_prod.1 (hT n).2

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Invariant Lusin separation**, in the quotient. Let `E` be an equivalence relation with
analytic graph on a Hausdorff space whose σ-algebra contains the Borel sets. If `A` and `B` are
analytic sets and no class of `E` meets both, then their images in `Quotient E` are separated by a
measurable set of Mathlib's quotient σ-algebra. -/
theorem measurablySeparable_image_quotientMk (E : Setoid X)
    (hE : AnalyticSet {p : X × X | E p.1 p.2}) {A B : Set X} (hA : AnalyticSet A)
    (hB : AnalyticSet B) (hAB : Disjoint (Quotient.mk E '' A) (Quotient.mk E '' B)) :
    MeasurablySeparable (Quotient.mk E '' A) (Quotient.mk E '' B) := by
  -- Separate for the Borel σ-algebra, which is coarser than the ambient one.
  obtain ⟨C, hAC, hBC, hC⟩ := @measurablySeparable_image_quotientMk_of_borelSpace X _ _
    (borel X) (@BorelSpace.mk _ _ (borel X) rfl) E hE A B hA hB hAB
  exact ⟨C, hAC, hBC, MeasurableSpace.map_mono OpensMeasurableSpace.borel_le _ hC⟩

/-- **Invariant Lusin separation.** Let `E` be an equivalence relation with analytic graph on a
Hausdorff space whose σ-algebra contains the Borel sets. If `A` and `B` are analytic sets and no
class of `E` meets both, then some `E`-invariant measurable set contains `A` and is disjoint from
`B`. In particular, for the Borel σ-algebra, disjoint `E`-invariant analytic sets are separated by
an `E`-invariant Borel set. -/
theorem exists_invariant_measurableSet_separating (E : Setoid X)
    (hE : AnalyticSet {p : X × X | E p.1 p.2}) {A B : Set X} (hA : AnalyticSet A)
    (hB : AnalyticSet B) (hAB : Disjoint (Quotient.mk E '' A) (Quotient.mk E '' B)) :
    ∃ C, MeasurableSet C ∧ Quotient.mk E ⁻¹' (Quotient.mk E '' C) = C ∧ A ⊆ C ∧
      Disjoint C B := by
  obtain ⟨C, hAC, hBC, hC⟩ := E.measurablySeparable_image_quotientMk hE hA hB hAB
  refine ⟨Quotient.mk E ⁻¹' C, ?_, by rw [image_preimage_eq C Quotient.mk_surjective],
    image_subset_iff.1 hAC, (disjoint_image_left.1 hBC).symm⟩
  rwa [measurableSet_quotient, Quotient.mk''_eq_mk] at hC

/-- **Invariant independent supersets** (Miller, Proposition 2). Let `E ≤ F` be equivalence
relations on a Hausdorff space whose σ-algebra contains the Borel sets, with `E` bi-analytic and
`F` analytic. An analytic set independent for `F ∖ E` lies in an `E`-invariant measurable set
independent for `F ∖ E`; for the Borel σ-algebra, an `E`-invariant Borel set. -/
theorem exists_invariant_measurableSet_isIndependent_superset (E F : Setoid X)
    (hE : AnalyticSet {p : X × X | E p.1 p.2}) (hEc : AnalyticSet {p : X × X | ¬ E p.1 p.2})
    (hF : AnalyticSet {p : X × X | F p.1 p.2}) (hEF : E ≤ F) {A : Set X} (hA : AnalyticSet A)
    (hind : SetRel.IsIndependent {p : X × X | F p.1 p.2 ∧ ¬ E p.1 p.2} A) :
    ∃ B, MeasurableSet B ∧ Quotient.mk E ⁻¹' (Quotient.mk E '' B) = B ∧ A ⊆ B ∧
      SetRel.IsIndependent {p : X × X | F p.1 p.2 ∧ ¬ E p.1 p.2} B := by
  -- Build the set for the Borel σ-algebra, which is coarser than the ambient one.
  obtain ⟨B, hB, hBinv, hAB, hBind⟩ :=
    @exists_invariant_measurableSet_isIndependent_superset_of_borelSpace X _ _ (borel X)
      (@BorelSpace.mk _ _ (borel X) rfl) E F hE hEc hF hEF A hA hind
  exact ⟨B, OpensMeasurableSpace.borel_le _ hB, hBinv, hAB, hBind⟩

end Setoid
