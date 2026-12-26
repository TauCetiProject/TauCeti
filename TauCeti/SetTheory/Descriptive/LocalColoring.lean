/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.BorelReducibility
public import TauCeti.SetTheory.Descriptive.InvariantSeparation
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Smoothness from a local coloring

A bi-analytic equivalence relation `E` below a smooth relation `F` is smooth when the relation
`F ∖ E`, of pairs related by `F` but not by `E`, has a countable Borel coloring. This is the
second paragraph of Miller's proof of the Harrington–Kechris–Louveau theorem (Theorem 13). Each
color class `c⁻¹{n}` is independent for `F ∖ E`, so it lies in an `E`-invariant Borel set `Bₙ`
still independent for `F ∖ E` (`Setoid.exists_invariant_measurableSet_isIndependent_superset`).
Two points related by `F` and lying in the same sets `Bₙ` are then related by `E`, so `E` is the
intersection of `F` with the kernel of the Borel map `x ↦ (n ↦ decide (x ∈ Bₙ))`, and an
intersection of a smooth relation with such a kernel is smooth (`Setoid.IsSmooth.inf_ker`).

## Main results

* `Setoid.isSmooth_of_hasCountableBorelColoring`: a bi-analytic equivalence relation below a smooth
  one is smooth when the difference has a countable Borel coloring.

## References

* B. D. Miller, *Lecture III: the Harrington–Kechris–Louveau theorem* (2009), p. 7, the proof
  of Theorem 13.
-/

public section

open Set MeasureTheory

namespace Setoid

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **Smoothness from a local coloring** (Miller, proof of Theorem 13, second paragraph). If a
bi-analytic equivalence relation `E` lies below a smooth `F`, and `F ∖ E` has a countable Borel
coloring, then `E` is smooth. -/
theorem isSmooth_of_hasCountableBorelColoring (E : Setoid X)
    (hE : AnalyticSet {p : X × X | E p.1 p.2}) (hEc : AnalyticSet {p : X × X | ¬ E p.1 p.2})
    {F : Setoid X} (hEF : E ≤ F) (hF : F.IsSmooth)
    (hc : SetRel.HasCountableBorelColoring {p : X × X | F p.1 p.2 ∧ ¬ E p.1 p.2}) :
    E.IsSmooth := by
  rcases isEmpty_or_nonempty X with hX | hX
  · -- on the empty space all relations agree
    rwa [show E = F from Setoid.ext fun x => isEmptyElim x]
  -- `X` is a continuous image of Baire space, so its measurable sets and those of the product
  -- σ-algebra of `X × X` are analytic
  obtain ⟨f, hf, hfs⟩ := MeasureTheory.exists_nat_nat_continuous_surjective_of_analyticSet
    (R := fun x y => E x y) E.refl hE
  have hFa : AnalyticSet {p : X × X | F p.1 p.2} :=
    hF.measurableSet_setOf.analyticSet_of_continuous_surjective_prod hf hfs hf hfs
  obtain ⟨c, hcm, hcG⟩ := SetRel.hasCountableBorelColoring_iff.1 hc
  -- each color class is independent for `F ∖ E`, so it lies in an invariant Borel independent set
  have hind (n : ℕ) :
      SetRel.IsIndependent {p : X × X | F p.1 p.2 ∧ ¬ E p.1 p.2} (c ⁻¹' {n}) :=
    SetRel.isIndependent_iff.2 fun x hx y hy hxy => hcG hxy (hx.trans hy.symm)
  choose B hBm hBinv hcB hBind using fun n =>
    E.exists_invariant_measurableSet_isIndependent_superset F hE hEc hFa hEF
      ((measurableSet_singleton n).preimage hcm |>.analyticSet_of_continuous_surjective hf
        hf.measurable hfs) (hind n)
  obtain ⟨F', hEF', _, hs, hrel⟩ := hF.exists_refinement_of_invariant hEF hBm hBinv
  have hEq : E = F' := by
    refine le_antisymm hEF' ?_
    intro x y hxy
    obtain ⟨hFxy, hmem⟩ := (hrel x y).1 hxy
    -- Both points lie in the independent set for the color of `x`.
    have hx : x ∈ B (c x) := hcB (c x) rfl
    by_contra hne
    exact SetRel.isIndependent_iff.1 (hBind (c x)) hx ((hmem (c x)).1 hx) ⟨hFxy, hne⟩
  exact hEq.symm ▸ hs

end Setoid
