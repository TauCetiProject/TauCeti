/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Baire.Lemmas
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# The Montgomery–Novikov theorem

Let `X` be a measurable space and `Y` a second countable topological space with its Borel
σ-algebra. For measurable sets `s ⊆ X × Y` and `U ⊆ Y`, the set of `x` whose section
`(x, ·) ⁻¹' s` meets `U` in a set that is not meagre in `Y` is measurable: the category quantifier
"for non-meagrely many `y ∈ U`" preserves Borel sets. Taking `U = univ`, the sets of `x` whose
section is meagre, or comeagre, are measurable. No Baire hypothesis on `Y` and no topology on `X` is
needed.

The proof is an induction over the product σ-algebra, for all open `U` at once; a measurable `U`
is then absorbed into `s`, since `U ∩ (x, ·) ⁻¹' s` is the section of `s ∩ univ ×ˢ U`. For a
rectangle the section is either empty or the second factor, and a countable union of sets is
non-meagre exactly when one of them is. The complement step is the localization of the Baire
property: if `t` has the Baire property and `b` is a countable basis of `Y`, then `U \ t` is not
meagre exactly when some non-meagre basic open `V ⊆ U` meets `t` in a meagre set
(`BaireMeasurableSet.not_isMeagre_inter_compl_iff`). Every section of a Borel set is Borel, hence
has the Baire property, so the complement of `s` is handled by a countable union over the
basis (`TauCeti.setOf_not_isMeagre_inter_compl_eq_biUnion`).

These category quantifiers are the Vaught transforms of the theory of Borel actions of Polish
groups (`Set.vaughtTransform`).

## Main results

* `BaireMeasurableSet.not_isMeagre_inter_compl_iff`: localization of the Baire property over a
  countable basis.
* `TauCeti.setOf_not_isMeagre_inter_compl_eq_biUnion`: the same localization for a family of sets
  with the Baire property, as an identity of sets of parameters.
* `MeasurableSet.setOf_not_isMeagre_inter_prodMk_left`: **the Montgomery–Novikov theorem**.
* `MeasurableSet.setOf_isMeagre_prodMk_left`, `MeasurableSet.setOf_mem_residual_prodMk_left`: the
  sets of points whose section is meagre, or comeagre, are measurable.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995, Theorem 16.1.
* H. Becker and A. S. Kechris, *The descriptive set theory of Polish group actions*, London
  Mathematical Society Lecture Note Series 232, Cambridge University Press, 1996.
-/

public section

open Set Filter Topology TopologicalSpace MeasurableSpace

variable {X Y : Type*} [TopologicalSpace Y]

/-- **Localization of the Baire property.** Let `b` be a countable basis of `Y`, `t` a set with
the Baire property and `U` an open set. Then `U \ t` is not meagre exactly when some non-meagre
basic open set `V ⊆ U` meets `t` in a meagre set. -/
theorem BaireMeasurableSet.not_isMeagre_inter_compl_iff {t U : Set Y} (ht : BaireMeasurableSet t)
    (hU : IsOpen U) {b : Set (Set Y)} (hb : IsTopologicalBasis b) (hbc : b.Countable) :
    ¬ IsMeagre (U ∩ tᶜ) ↔ ∃ V ∈ b, V ⊆ U ∧ ¬ IsMeagre V ∧ IsMeagre (V ∩ t) := by
  refine ⟨fun h => ?_, fun ⟨V, _, hVU, hV, hVt⟩ h => hV ?_⟩
  swap
  · -- `V` is covered by the meagre sets `V ∩ t` and `U \ t`.
    refine (hVt.union h).mono fun y hy => ?_
    by_cases hyt : y ∈ t
    exacts [Or.inl ⟨hy, hyt⟩, Or.inr ⟨hVU hy, hyt⟩]
  obtain ⟨O, hO, htO⟩ := ht.residualEq_isOpen
  -- Up to a meagre set, `U \ t` is the open set `W = U \ closure O`, so `W` is not meagre.
  have hOc := (closure_residualEq hO.isLocallyClosed).mem_iff
  have hW : ¬ IsMeagre (U \ closure O) := fun hm => h <| by
    filter_upwards [hm, htO.mem_iff, hOc] with y hy hyt hyc
    exact fun ⟨hyU, hyt'⟩ => hy ⟨hyU, fun hy' => hyt' (hyt.2 (hyc.1 hy'))⟩
  -- The open set `W` is the countable union of the basic open sets it contains.
  rw [hb.open_eq_sUnion' (hU.sdiff isClosed_closure), sUnion_eq_biUnion] at hW
  obtain ⟨V, ⟨hVb, hVW⟩, hV⟩ := exists_of_not_isMeagre_biUnion (hbc.mono (sep_subset _ _)) hW
  refine ⟨V, hVb, fun y hy => (hVW hy).1, hV, ?_⟩
  filter_upwards [htO.mem_iff] with y hyt
  exact fun ⟨hyV, hyt'⟩ => (hVW hyV).2 (subset_closure (hyt.1 hyt'))

namespace TauCeti

/-- **Localization of the Baire property for a family of sets.** Let `b` be a countable basis of
`Y`, `U` an open set and `f x` a set with the Baire property for each `x`. Then `U \ f x` is not
meagre exactly when, for some non-meagre basic open set `V ⊆ U`, the set `V ∩ f x` is meagre. -/
theorem setOf_not_isMeagre_inter_compl_eq_biUnion {f : X → Set Y}
    (hf : ∀ x, BaireMeasurableSet (f x)) {U : Set Y} (hU : IsOpen U) {b : Set (Set Y)}
    (hb : IsTopologicalBasis b) (hbc : b.Countable) :
    {x | ¬ IsMeagre (U ∩ (f x)ᶜ)} =
      ⋃ V ∈ {V ∈ b | V ⊆ U ∧ ¬ IsMeagre V}, {x | ¬ IsMeagre (V ∩ f x)}ᶜ := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, not_not, exists_prop, and_assoc]
  exact (hf x).not_isMeagre_inter_compl_iff hU hb hbc

end TauCeti

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- The Montgomery–Novikov theorem for an open set `U`, proved by induction over the product
σ-algebra; `MeasurableSet.setOf_not_isMeagre_inter_prodMk_left` extends it to measurable `U`. -/
private theorem MeasurableSet.setOf_not_isMeagre_inter_prodMk_left_of_isOpen {s : Set (X × Y)}
    (hs : MeasurableSet s) {U : Set Y} (hU : IsOpen U) :
    MeasurableSet {x | ¬ IsMeagre (U ∩ (x, ·) ⁻¹' s)} := by
  induction s, hs using
    induction_on_inter (generateFrom_prod (α := X) (β := Y)).symm isPiSystem_prod
    generalizing U with
  | empty =>
    simpa only [preimage_empty, inter_empty, IsMeagre.empty, not_true_eq_false] using
      MeasurableSet.const (α := X) False
  | basic t ht =>
    obtain ⟨A, hA, T, -, rfl⟩ := ht
    -- The section of a rectangle `A ×ˢ T` is `T` over `A` and empty elsewhere.
    convert hA.inter (MeasurableSet.const (¬ IsMeagre (U ∩ T))) using 1
    ext x
    by_cases hx : x ∈ A
    · simp only [mem_ofPred_eq, mem_inter_iff, hx, mk_preimage_prod_right hx, true_and]
    · simp only [mem_ofPred_eq, mem_inter_iff, hx, mk_preimage_prod_right_eq_empty hx, inter_empty,
        IsMeagre.empty, not_true_eq_false, false_and]
  | compl t htm ih =>
    -- Localize over the countable basis: `U` meets the complement of the section non-meagrely
    -- exactly when some non-meagre basic `V ⊆ U` meets the section meagrely.
    have hb := isBasis_countableBasis Y
    simp only [preimage_compl]
    rw [TauCeti.setOf_not_isMeagre_inter_compl_eq_biUnion
      (f := fun x => (x, ·) ⁻¹' t) (fun _ => (measurable_prodMk_left htm).baireMeasurableSet) hU hb
      (countable_countableBasis Y)]
    exact .biUnion ((countable_countableBasis Y).mono (sep_subset _ _)) fun V hV =>
      (ih (hb.isOpen hV.1)).compl
  | iUnion f _ _ ih =>
    simpa only [preimage_iUnion, inter_iUnion, TauCeti.isMeagre_iUnion_iff, not_forall,
      ofPred_exists] using MeasurableSet.iUnion fun i => ih i hU

/-- **The Montgomery–Novikov theorem.** For measurable sets `s ⊆ X × Y` and `U ⊆ Y`, with `Y`
second countable and Borel, the set of `x` whose section `(x, ·) ⁻¹' s` meets `U` in a set that is
not meagre in `Y` is measurable. -/
theorem MeasurableSet.setOf_not_isMeagre_inter_prodMk_left {s : Set (X × Y)} (hs : MeasurableSet s)
    {U : Set Y} (hU : MeasurableSet U) : MeasurableSet {x | ¬ IsMeagre (U ∩ (x, ·) ⁻¹' s)} := by
  -- `U ∩ (x, ·) ⁻¹' s` is the section of `s ∩ univ ×ˢ U` at `x`.
  have hsec (x : X) : U ∩ (x, ·) ⁻¹' s = univ ∩ (x, ·) ⁻¹' (s ∩ univ ×ˢ U) := by
    ext y
    simp [and_comm]
  simpa only [hsec] using
    (hs.inter (MeasurableSet.univ.prod hU)).setOf_not_isMeagre_inter_prodMk_left_of_isOpen
      isOpen_univ

/-- For a measurable set `s ⊆ X × Y`, with `Y` second countable and Borel, the set of `x` whose
section `(x, ·) ⁻¹' s` is meagre is measurable. -/
theorem MeasurableSet.setOf_isMeagre_prodMk_left {s : Set (X × Y)} (hs : MeasurableSet s) :
    MeasurableSet {x | IsMeagre ((x, ·) ⁻¹' s)} := by
  simpa only [univ_inter, not_not, compl_ofPred] using
    (hs.setOf_not_isMeagre_inter_prodMk_left .univ).compl

/-- For a measurable set `s ⊆ X × Y`, with `Y` second countable and Borel, the set of `x` whose
section `(x, ·) ⁻¹' s` is comeagre is measurable. -/
theorem MeasurableSet.setOf_mem_residual_prodMk_left {s : Set (X × Y)} (hs : MeasurableSet s) :
    MeasurableSet {x | (x, ·) ⁻¹' s ∈ residual Y} := by
  simpa only [preimage_compl, IsMeagre, compl_compl] using hs.compl.setOf_isMeagre_prodMk_left
