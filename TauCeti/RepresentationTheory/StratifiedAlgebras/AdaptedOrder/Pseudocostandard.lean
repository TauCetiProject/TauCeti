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

The proofs follow the projective results `isAdapted_iff_isIso_pseudostandardComparison`
and `IsAdapted.standardKernel_eq_of_le_of_lt_le` in `AdaptedOrder.Criterion`.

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
embeddings there and at incomparable labels. At strictly higher labels the injectives
need only contain the corresponding simples. -/
theorem IsAdapted.isIso_pseudocostandardComparison (h : IsAdapted D) (i : I)
    {u : D.L i ⟶ E i} (hu : IsEssentialMono u)
    (hess : ∀ j, ¬ j ≤ i → ¬ i ≤ j → ∃ t : D.L j ⟶ E j, IsEssentialMono t)
    (hmono : ∀ j, i < j → ∃ t : D.L j ⟶ E j, Mono t)
    (hE : ∀ j, i < j → Injective (E j)) : IsIso (pseudocostandardComparison E i) := by
  refine (isIso_pseudocostandardComparison_iff E i).mpr
    ⟨costandardLift E i (pseudocostandardι E i) ?_, costandardLift_ι ..⟩
  intro j hj f
  by_cases hij : i ≤ j
  · exact (Module.range_le_cotraceFamily_iff_comp_eq_zero
      (fun k : {k // i < k} ↦ E k) (E i) _ (pseudocostandardι E i)).mp
      (range_pseudocostandardι E i).le ⟨j, lt_of_le_not_ge hij hj⟩ f
  obtain ⟨t, ht⟩ := hess j hj hij
  refine h.comp_eq_zero_of_maximal hu ?_ _ hj ht f
  rintro k ⟨g, hg⟩
  exact D.mem_of_supportedOn_of_ne_zero (supportedOn_pseudocostandard i hmono hE) g hg

include hι in
/-- **Pseudocostandard criterion for adaptedness.** It suffices to compare the submodules
of the envelopes cut out by excluding strictly higher and all disallowed labels. -/
theorem isAdapted_iff_isIso_pseudocostandardComparison [∀ j, Injective (E j)] :
    IsAdapted D ↔ ∀ i, IsIso (pseudocostandardComparison E i) := by
  refine ⟨fun h i ↦ h.isIso_pseudocostandardComparison i (hι i)
      (fun j _ _ ↦ ⟨ι j, hι j⟩) (fun j _ ↦ ⟨ι j, (hι j).mono⟩) (fun _ _ ↦ inferInstance), ?_⟩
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

namespace IsAdapted

variable (h : IsAdapted D) (i : I) {u : D.L i ⟶ E i} (hu : IsEssentialMono u)
  (hess : ∀ j, ¬ j ≤ i → ¬ i ≤ j → ∃ t : D.L j ⟶ E j, IsEssentialMono t)
  (hmono : ∀ j, i < j → ∃ t : D.L j ⟶ E j, Mono t)
  (hE : ∀ j, i < j → Injective (E j))
  (s : Preorder I) (hle : r.le ≤ s.le) (hlt : r.lt ≤ s.lt)

include h hu hess hmono hE hle hlt in
/-- Suppose the ambient modules at `i` and at labels incomparable with `i` are essential
extensions of the corresponding simples. At labels strictly above `i`, suppose the ambient
modules are injective and contain their labelled simples. Refining an adapted preorder while
preserving strict comparisons then preserves the costandard at `i` inside `E i`. -/
theorem exists_costandard_iso_of_le_of_lt_le :
    ∃ e : @costandard R _ I r.toLE E i ≅ @costandard R _ I s.toLE E i,
      e.hom ≫ @costandardι R _ I s.toLE E i = @costandardι R _ I r.toLE E i := by
  let := r
  have := h.isIso_pseudocostandardComparison i hu hess hmono hE
  exact exists_costandard_iso_of_isIso_pseudocostandardComparison E i s.le
    (fun j ↦ hle j i) (fun j hij ↦ ((s.lt_iff_le_not_ge i j).mp (hlt i j hij)).2)

/-- The canonical identification of the two costandards inside `E i` under the hypotheses
of `IsAdapted.exists_costandard_iso_of_le_of_lt_le`. -/
noncomputable def costandardPreorderRefinementIso :
    @costandard R _ I r.toLE E i ≅ @costandard R _ I s.toLE E i :=
  (h.exists_costandard_iso_of_le_of_lt_le (r := r) i hu hess hmono hE s hle hlt).choose

/-- The refinement isomorphism commutes with the inclusions into the ambient module. -/
@[reassoc (attr := simp)]
theorem costandardPreorderRefinementIso_hom_ι :
    (h.costandardPreorderRefinementIso (r := r) i hu hess hmono hE s hle hlt).hom ≫
        @costandardι R _ I s.toLE E i =
      @costandardι R _ I r.toLE E i :=
  (h.exists_costandard_iso_of_le_of_lt_le (r := r) i hu hess hmono hE s hle hlt).choose_spec

end IsAdapted

end TauCeti.StratifiedAlgebras
