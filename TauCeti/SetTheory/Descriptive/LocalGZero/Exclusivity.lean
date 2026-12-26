/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.HJGraph
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Exclusivity of the local G₀ dichotomy

Miller's local G₀ dichotomy, for an equivalence relation `E` and a graph `G` on `X` and dense sets
`I` of words and `J` of pairs of words, has two alternatives: some smooth `F ≥ E` makes
`{p ∈ G | F p.1 p.2}` countably Borel colorable, or a continuous map of Cantor space sends the
edges of `orientedGS I` into `G` and those of `orientedHJ J` into `E`. This file proves that the
two alternatives cannot hold together.

Let `f` reduce `F` to equality on Cantor space, `φ` be the map of the second alternative and `c` a
coloring. The map `f ∘ φ` is constant along the edges of `orientedHJ J`, so it is constant on a
comeagre Borel set `D` (Miller's Proposition 3). Some color class of `c ∘ φ` meets `D` in a
non-meagre set, which then contains both ends of an edge of `orientedGS I`. Its image under `φ` is
a pair of `G`, related by `F` because `f ∘ φ` is constant on `D`, whose ends have the same color.

The argument uses only measurability of `φ`, and no topology on `X`.

## Main results

* `TauCeti.not_hasCountableBorelColoring_of_orientedGS_hom_of_orientedHJ_hom`: if a measurable
  map sends the edges of `orientedGS I` into `G` and those of `orientedHJ J` into a smooth `F`,
  then `{p ∈ G | F p.1 p.2}` has no countable Borel coloring.
* `TauCeti.local_g0_dichotomy_exclusive`: the two alternatives of the local G₀ dichotomy are
  mutually exclusive.

## References

* B. D. Miller, *Lecture III: the Harrington–Kechris–Louveau theorem* (2009), pp. 2–3, the proof
  of Theorem 5.
-/

public section

open Filter Set

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {I : Set (List Bool)} {J : Set (List Bool × List Bool)}

/-- Let `I` be a dense set of words and `J` a set of pairs of words such that every pair of words
extends coordinatewise to a member of `J`. If a measurable map `φ` of Cantor space sends the edges
of `orientedGS I` into `G` and those of `orientedHJ J` into a smooth equivalence relation `F`, then
the pairs of `G` related by `F` have no countable Borel coloring. -/
theorem not_hasCountableBorelColoring_of_orientedGS_hom_of_orientedHJ_hom (hI : DenseWords I)
    (hJ : ∀ r : List Bool × List Bool, ∃ s ∈ J, r.1 <+: s.1 ∧ r.2 <+: s.2) {G : SetRel X X}
    {F : Setoid X} (hF : F.IsSmooth) {φ : (ℕ → Bool) → X} (hφ : Measurable φ)
    (hφG : ∀ ⦃y z⦄, (y, z) ∈ orientedGS I → (φ y, φ z) ∈ G)
    (hφF : ∀ ⦃y z⦄, (y, z) ∈ orientedHJ J → F (φ y) (φ z)) :
    ¬ SetRel.HasCountableBorelColoring {p ∈ G | F p.1 p.2} := by
  intro hcol
  obtain ⟨f, hf, hfF⟩ := Setoid.isSmooth_iff.1 hF
  obtain ⟨c, hc, hcG⟩ := SetRel.hasCountableBorelColoring_iff.1 hcol
  -- `f ∘ φ` is constant along the edges of `orientedHJ J`, so it has a comeagre fibre `D`.
  obtain ⟨v, hv⟩ := exists_eventuallyEq_const_of_forall_orientedHJ hJ (hf.comp hφ)
    fun _ _ h ↦ (hfF _ _).1 (hφF h)
  -- Some color class of `c ∘ φ` meets `D` in a non-meagre set.
  obtain ⟨n, hn⟩ : ∃ n, ¬ IsMeagre ((f ∘ φ) ⁻¹' {v} ∩ (c ∘ φ) ⁻¹' {n}) := by
    by_contra! h
    refine not_isMeagre_of_mem_residual (mem_of_superset hv fun x hx ↦ ?_) (isMeagre_iUnion h)
    exact mem_iUnion.2 ⟨c (φ x), hx, rfl⟩
  -- That set contains both ends of an edge of `orientedGS I`.
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mem_orientedGS_of_not_isMeagre hI
    (((hf.comp hφ) (measurableSet_singleton v)).inter
      ((hc.comp hφ) (measurableSet_singleton n))).baireMeasurableSet hn
  exact hcG ⟨hφG hab, (hfF _ _).2 (ha.1.trans hb.1.symm)⟩ (ha.2.trans hb.2.symm)

/-- **Exclusivity of the local G₀ dichotomy** (Miller, Theorem 5). Let `I` be a dense set of words
and `J` a set of pairs of words such that every pair of words extends coordinatewise to a member
of `J`. For an equivalence relation `E` and a relation `G` on `X`, it is impossible both that some
smooth `F ≥ E` makes the pairs of `G` related by `F` countably Borel colorable and that a
continuous map of Cantor space sends the edges of `orientedGS I` into `G` and those of
`orientedHJ J` into `E`. -/
theorem local_g0_dichotomy_exclusive [TopologicalSpace X] [BorelSpace X]
    (hI : DenseWords I) (hJ : ∀ r : List Bool × List Bool, ∃ s ∈ J, r.1 <+: s.1 ∧ r.2 <+: s.2)
    (E : Setoid X) (G : SetRel X X) :
    ¬ ((∃ F : Setoid X, E ≤ F ∧ F.IsSmooth ∧ SetRel.HasCountableBorelColoring {p ∈ G | F p.1 p.2}) ∧
      ∃ φ : (ℕ → Bool) → X, Continuous φ ∧
        (∀ ⦃y z⦄, (y, z) ∈ orientedGS I → (φ y, φ z) ∈ G) ∧
        ∀ ⦃y z⦄, (y, z) ∈ orientedHJ J → E (φ y) (φ z)) := by
  rintro ⟨⟨F, hEF, hF, hcol⟩, φ, hφ, hφG, hφE⟩
  exact not_hasCountableBorelColoring_of_orientedGS_hom_of_orientedHJ_hom hI hJ hF hφ.measurable
    hφG (fun _ _ h ↦ hEF (hφE h)) hcol

end TauCeti
