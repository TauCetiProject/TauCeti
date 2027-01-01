/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Analytic topological rings

A commutative topological semiring `A` is *analytic* (`TauCeti.IsAnalyticRing A`) when its
topologically nilpotent elements, those `t` with `tⁿ → 0`, generate the unit ideal. Since the unit
ideal is finitely generated, finitely many topologically nilpotent elements then suffice
(`TauCeti.isAnalyticRing_iff_exists_finset`).

For a Banach ring this is Scholze's notion of an analytic Banach ring: by
`TauCeti.isAnalyticRing_iff_forall_exists_one_lt_norm_residueField` it holds exactly when every
completed residue field of the Berkovich spectrum is nondiscrete. For a Huber ring it is the
usual notion of an analytic Huber ring. A ring with a topologically nilpotent unit is
analytic, and analyticity passes along continuous ring homomorphisms
(`TauCeti.IsAnalyticRing.map`). A nonzero ring with the discrete topology is not analytic, since
there the topologically nilpotent elements are the nilpotent ones
(`TauCeti.not_isAnalyticRing_of_discreteTopology`); with the previous fact, an analytic ring admits
no continuous ring homomorphism to a nonzero discrete ring, such as a field with its trivial norm.

## Main definitions and results

* `TauCeti.IsAnalyticRing`: the topologically nilpotent elements generate the unit ideal.
* `TauCeti.isAnalyticRing_iff_exists_finset`: finitely many of them generate it.
* `TauCeti.isAnalyticRing_iff_forall_ideal`: the unit ideal is the only ideal containing every
  topologically nilpotent element.
* `IsTopologicallyNilpotent.isAnalyticRing_of_isUnit`: a ring with a topologically nilpotent unit
  is analytic.
* `TauCeti.IsAnalyticRing.map`: analyticity passes along continuous ring homomorphisms.
* `TauCeti.not_isAnalyticRing_of_discreteTopology`: a nonzero discrete ring is not analytic.

## References

* P. Scholze, *Berkovich motives*, preprint, 2024, Definition 2.17,
  <https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf>.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 2.3.9.
-/

public section

namespace TauCeti

variable (A : Type*) [CommSemiring A] [TopologicalSpace A]

/-- A commutative topological semiring is *analytic* when its topologically nilpotent elements
generate the unit ideal. -/
def IsAnalyticRing : Prop :=
  Ideal.span {t : A | IsTopologicallyNilpotent t} = ⊤

variable {A}

/-- Unfolding lemma for `TauCeti.IsAnalyticRing`. -/
theorem isAnalyticRing_iff :
    IsAnalyticRing A ↔ Ideal.span {t : A | IsTopologicallyNilpotent t} = ⊤ :=
  Iff.rfl

/-- A ring is analytic if and only if finitely many topologically nilpotent elements generate the
unit ideal. -/
theorem isAnalyticRing_iff_exists_finset :
    IsAnalyticRing A ↔
      ∃ s : Finset A, (∀ t ∈ s, IsTopologicallyNilpotent t) ∧ Ideal.span (s : Set A) = ⊤ :=
  (Ideal.span_eq_top_iff_finite _).trans <| by simp only [Set.subset_def, Set.mem_ofPred_eq,
    Finset.mem_coe]

/-- A ring is analytic if and only if the only ideal containing every topologically nilpotent
element is the unit ideal. -/
theorem isAnalyticRing_iff_forall_ideal :
    IsAnalyticRing A ↔
      ∀ I : Ideal A, (∀ t, IsTopologicallyNilpotent t → t ∈ I) → I = ⊤ := by
  refine ⟨fun h I hI ↦ top_le_iff.1 (h ▸ Ideal.span_le.2 hI), fun h ↦ h _ fun t ht ↦ ?_⟩
  exact Ideal.subset_span ht

/-- A ring with a topologically nilpotent unit is analytic. -/
theorem _root_.IsTopologicallyNilpotent.isAnalyticRing_of_isUnit {t : A}
    (ht : IsTopologicallyNilpotent t) (hu : IsUnit t) : IsAnalyticRing A :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ht) hu

namespace IsAnalyticRing

/-- The zero ring is analytic. -/
theorem of_subsingleton [Subsingleton A] : IsAnalyticRing A :=
  Subsingleton.elim _ _

/-- Analyticity passes along continuous ring homomorphisms. -/
theorem map {B : Type*} [CommSemiring B] [TopologicalSpace B] (h : IsAnalyticRing A) (f : A →+* B)
    (hf : Continuous f) : IsAnalyticRing B := by
  rw [isAnalyticRing_iff, eq_top_iff, ← Ideal.map_top f, ← h, Ideal.map_span]
  exact Ideal.span_mono <| Set.image_subset_iff.2 fun t ht ↦ ht.map hf

end IsAnalyticRing

/-- A nonzero ring with the discrete topology is not analytic. -/
theorem not_isAnalyticRing_of_discreteTopology [Nontrivial A] [DiscreteTopology A] :
    ¬IsAnalyticRing A := by
  intro h
  -- In the discrete topology a topologically nilpotent element has a vanishing power.
  have htop := isAnalyticRing_iff_forall_ideal.1 h (nilradical A) fun t ht ↦ by
    obtain ⟨n, hn⟩ := ht.exists_pow_mem_of_mem_nhds (isOpen_discrete {0} |>.mem_nhds rfl)
    exact ⟨n, hn⟩
  exact not_isNilpotent_one (mem_nilradical.1 (htop ▸ Submodule.mem_top))

end TauCeti
