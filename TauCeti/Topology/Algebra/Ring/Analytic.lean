/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

/-!
# Analytic topological rings

A topological commutative semiring `A` is *analytic* (`TauCeti.IsAnalyticRing`) when its
topologically nilpotent elements generate the unit ideal; equivalently, finitely many of them do
(`TauCeti.isAnalyticRing_iff_exists_finset`). This is the notion of an analytic Huber ring, and for
Banach rings it is Scholze's analyticity: the Banach rings in which no completed residue field of
the Berkovich spectrum is discrete. That characterization is proved in
`TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Analytic`.

A ring with a topologically nilpotent unit, such as a Tate ring, is analytic
(`IsTopologicallyNilpotent.isAnalyticRing_of_isUnit`), and so is the zero ring. Analyticity passes
along continuous ring homomorphisms (`TauCeti.IsAnalyticRing.of_ringHom`). Ideal-theoretically, a
ring is analytic exactly when no maximal ideal contains all topologically nilpotent elements
(`TauCeti.isAnalyticRing_iff_forall_isMaximal`).

## References

* P. Scholze, *Berkovich motives*, preprint, 2024, Definition 2.17,
  <https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf>.
* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes,
  Definition 1.1.2.
-/

public section

namespace TauCeti

variable {A B : Type*} [CommSemiring A] [TopologicalSpace A] [CommSemiring B] [TopologicalSpace B]

/-- A topological commutative semiring is *analytic* if its topologically nilpotent elements
generate the unit ideal. -/
class IsAnalyticRing (A : Type*) [CommSemiring A] [TopologicalSpace A] : Prop where
  /-- The topologically nilpotent elements generate the unit ideal. -/
  span_setOf_isTopologicallyNilpotent_eq_top :
    Ideal.span {a : A | IsTopologicallyNilpotent a} = ⊤

/-- Restatement of the definition of an analytic ring. -/
theorem isAnalyticRing_iff :
    IsAnalyticRing A ↔ Ideal.span {a : A | IsTopologicallyNilpotent a} = ⊤ :=
  ⟨fun h ↦ h.span_setOf_isTopologicallyNilpotent_eq_top, fun h ↦ ⟨h⟩⟩

/-- A ring is analytic exactly when finitely many topologically nilpotent elements generate the
unit ideal. -/
theorem isAnalyticRing_iff_exists_finset :
    IsAnalyticRing A ↔
      ∃ s : Finset A, (∀ a ∈ s, IsTopologicallyNilpotent a) ∧ Ideal.span (s : Set A) = ⊤ := by
  rw [isAnalyticRing_iff, Ideal.span_eq_top_iff_finite]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]

/-- A ring is analytic exactly when every maximal ideal misses some topologically nilpotent
element. -/
theorem isAnalyticRing_iff_forall_isMaximal :
    IsAnalyticRing A ↔
      ∀ m : Ideal A, m.IsMaximal → ∃ a, IsTopologicallyNilpotent a ∧ a ∉ m := by
  rw [isAnalyticRing_iff]
  refine ⟨fun h m hm ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hsub
    exact hm.ne_top (eq_top_iff.2 (h.symm.le.trans (Ideal.span_le.2 hsub)))
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨a, ha, ham⟩ := h m hm
    exact ham (hle (Ideal.subset_span ha))

/-- In an analytic ring, every proper ideal misses some topologically nilpotent element. -/
theorem IsAnalyticRing.exists_isTopologicallyNilpotent_notMem [IsAnalyticRing A] {I : Ideal A}
    (hI : I ≠ ⊤) : ∃ a, IsTopologicallyNilpotent a ∧ a ∉ I := by
  obtain ⟨m, hm, hle⟩ := I.exists_le_maximal hI
  obtain ⟨a, ha, ham⟩ := isAnalyticRing_iff_forall_isMaximal.1 ‹_› m hm
  exact ⟨a, ha, fun haI ↦ ham (hle haI)⟩

/-- The zero ring is analytic. -/
instance (priority := 100) IsAnalyticRing.of_subsingleton [Subsingleton A] : IsAnalyticRing A :=
  ⟨Subsingleton.elim _ _⟩

/-- A ring with a topologically nilpotent unit, such as a Tate ring, is analytic. -/
theorem _root_.IsTopologicallyNilpotent.isAnalyticRing_of_isUnit {u : A}
    (h : IsTopologicallyNilpotent u) (hu : IsUnit u) : IsAnalyticRing A :=
  ⟨eq_top_iff.2 ((Ideal.span_singleton_eq_top.2 hu).symm.le.trans
    (Ideal.span_mono (Set.singleton_subset_iff.2 h)))⟩

/-- The target of a continuous ring homomorphism out of an analytic ring is analytic. -/
theorem IsAnalyticRing.of_ringHom (f : A →+* B) (hf : Continuous f) [IsAnalyticRing A] :
    IsAnalyticRing B := by
  have h := congrArg (Ideal.map f)
    (IsAnalyticRing.span_setOf_isTopologicallyNilpotent_eq_top (A := A))
  rw [Ideal.map_span, Ideal.map_top] at h
  exact ⟨eq_top_iff.2 (h.symm.le.trans
    (Ideal.span_mono (Set.image_subset_iff.2 fun _ ha ↦ ha.map hf)))⟩

end TauCeti
