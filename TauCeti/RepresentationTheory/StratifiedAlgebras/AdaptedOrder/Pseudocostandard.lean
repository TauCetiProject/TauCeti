/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Costandard
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Pseudocostandard

/-!
# Pseudocostandards and adapted orders

A pseudocostandard excludes only strictly higher labels. The costandard also excludes
incomparable labels. For a family of injective envelopes the canonical inclusions are
isomorphisms exactly for adapted preorders. This gives the injective counterpart of
the pseudostandard criterion without a duality functor. Refining an adapted preorder
while preserving strict comparisons leaves the costandards unchanged inside their envelopes.

## References

* T. Conde, [On certain strongly quasihereditary algebras](https://teresaconde.xyz/files/thesis.pdf),
  Lemma 1.4.4, for refinement.
* A. Rodriguez Rasmussen, [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825v1),
  Definition 2.5 and Lemma 2.10, for the projective criterion.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

variable [r : Preorder I] {E : I → ModuleCat.{v} R} {D : LabelledCovers.{u, v} R I}
  {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))

/-- For an adapted preorder the comparison at a label is invertible given essential
embeddings there and at excluded labels and injectivity at strictly higher labels. -/
theorem IsAdapted.isIso_pseudocostandardComparison (h : IsAdapted D) (i : I)
    {u : D.L i ⟶ E i} (hu : IsEssentialMono u)
    (hess : ∀ j, ¬ j ≤ i → ∃ t : D.L j ⟶ E j, IsEssentialMono t)
    (hE : ∀ j, i < j → Injective (E j)) : IsIso (pseudocostandardComparison E i) := by
  refine (isIso_pseudocostandardComparison_iff E i).mpr
    (h.exists_comp_costandardι_eq_of_maximal hu ?_ _ hess)
  rintro k ⟨g, hg⟩
  refine D.mem_of_supportedOn_of_ne_zero (supportedOn_pseudocostandard i ?_ hE) g hg
  intro j hj
  obtain ⟨t, ht⟩ := hess j hj.not_ge
  exact ⟨t, ht.mono⟩

include hι in
/-- **Pseudocostandard criterion for adaptedness.** It suffices to compare the submodules
of the envelopes cut out by excluding strictly higher and all disallowed labels. -/
theorem isAdapted_iff_isIso_pseudocostandardComparison [∀ j, Injective (E j)] :
    IsAdapted D ↔ ∀ i, IsIso (pseudocostandardComparison E i) := by
  refine ⟨fun h i ↦ h.isIso_pseudocostandardComparison i (hι i)
      (fun j _ ↦ ⟨ι j, hι j⟩) (fun _ _ ↦ inferInstance), ?_⟩
  rw [isAdapted_def]
  intro h i j hij _ M p t hp ht
  have := hp.epi
  have := ht.mono
  have := (hι j).mono
  obtain ⟨a, ha⟩ := D.exists_ne_zero_of_epi p
  obtain ⟨b, hb⟩ := Injective.factors (ι j) t
  have : Mono b := ht.mono_of_mono_comp b (by rw [hb]; infer_instance)
  by_contra hn
  have hm : D.supportedOn {k | ¬ j < k} M := by
    refine (D.supportedOn_iff _ _).mpr fun k hk g ↦ ?_
    by_contra hg
    exact hn ⟨k, ⟨g, hg⟩, .inr (Classical.byContradiction hk)⟩
  obtain ⟨c, hc, -⟩ := (existsUnique_comp_pseudocostandardι_iff E j b).mpr
    (fun k hk f ↦ D.hom_eq_zero_of_supportedOn (hι k) hm (fun e ↦ e hk)
      (b ≫ f))
  obtain ⟨d, hd⟩ := (isIso_pseudocostandardComparison_iff E j).mp (h j)
  have he : a ≫ c ≫ d = 0 := (D.supportedOn_iff _ _).mp (supportedOn_costandard hι j)
    i hij _
  have : Mono c := mono_of_mono_fac hc
  have : Mono d := mono_of_mono_fac hd
  exact ha (zero_of_comp_mono (c ≫ d) he)

include hι in
/-- Refinement of an adapted preorder preserves the costandards inside their envelopes
provided every strict comparison remains strict. -/
theorem IsAdapted.exists_costandard_iso_of_le_of_lt_le [∀ i, Injective (E i)]
    (h : IsAdapted D) (s : Preorder I) (hle : r.le ≤ s.le) (hlt : r.lt ≤ s.lt) (i : I) :
    ∃ e : @costandard R _ I r.toLE E i ≅ @costandard R _ I s.toLE E i,
      e.hom ≫ @costandardι R _ I s.toLE E i = @costandardι R _ I r.toLE E i := by
  let := r
  refine exists_costandard_iso_of_supportedOn hι s.le i ?_ ?_
  · exact (D.supportedOn_le_supportedOn_iff _ _).mpr (fun j hj ↦ hle j i hj) _
      (supportedOn_costandard hι i)
  · obtain ⟨a, ha, -⟩ :=
      (existsUnique_comp_pseudocostandardι_iff E i (@costandardι R _ I s.toLE E i)).mpr
        (fun j hij f ↦ @costandardι_comp_eq_zero R _ I s.toLE E i j
          ((s.lt_iff_le_not_ge i j).mp (hlt i j hij)).2 f)
    have : Mono a := mono_of_mono_fac ha
    have := h.isIso_pseudocostandardComparison i (hι i)
      (fun j _ ↦ ⟨ι j, hι j⟩) (fun _ _ ↦ inferInstance)
    exact (D.supportedOn {j | j ≤ i}).prop_of_mono
      (a ≫ inv (pseudocostandardComparison E i)) (supportedOn_costandard hι i)

/-- The canonical identification inside the common envelope under strictness-preserving
refinement of an adapted preorder. -/
noncomputable def IsAdapted.costandardPreorderRefinementIso [∀ i, Injective (E i)]
    (hι : ∀ i, IsEssentialMono (ι i)) (h : IsAdapted D) (s : Preorder I)
    (hle : r.le ≤ s.le) (hlt : r.lt ≤ s.lt) (i : I) :
    @costandard R _ I r.toLE E i ≅ @costandard R _ I s.toLE E i :=
  (h.exists_costandard_iso_of_le_of_lt_le (r := r) hι s hle hlt i).choose

@[reassoc (attr := simp)]
theorem IsAdapted.costandardPreorderRefinementIso_hom_ι [∀ i, Injective (E i)]
    (hι : ∀ i, IsEssentialMono (ι i))
    (h : IsAdapted D) (s : Preorder I) (hle : r.le ≤ s.le) (hlt : r.lt ≤ s.lt) (i : I) :
    (h.costandardPreorderRefinementIso (r := r) hι s hle hlt i).hom ≫
        @costandardι R _ I s.toLE E i =
      @costandardι R _ I r.toLE E i :=
  (h.exists_costandard_iso_of_le_of_lt_le (r := r) hι s hle hlt i).choose_spec

end TauCeti.StratifiedAlgebras
