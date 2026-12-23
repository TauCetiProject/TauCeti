/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.OfLT
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Costandard
import TauCeti.CategoryTheory.Abelian.Projective.Cover

/-!
# Pseudocostandards and adapted orders

A pseudocostandard excludes only strictly higher labels. The costandard also excludes
incomparable labels. For a family of injective envelopes the canonical inclusions are
isomorphisms exactly for adapted preorders. This gives the injective counterpart of
the pseudostandard criterion without a duality functor.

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

section Strict

variable [LT I] (E : I → ModuleCat.{v} R) (i : I)

/-- The cotrace in the ambient module at `i` obtained by excluding strictly higher labels. -/
abbrev pseudocostandard : ModuleCat.{v} R :=
  @costandard R _ I (LE.ofLT I) E i

/-- Inclusion of the pseudocostandard into the ambient module. -/
abbrev pseudocostandardι : pseudocostandard E i ⟶ E i :=
  @costandardι R _ I (LE.ofLT I) E i

/-- Maps into the ambient module land in the pseudocostandard precisely when their
composites into all strictly higher ambient modules vanish. -/
theorem existsUnique_comp_pseudocostandardι_iff {M : ModuleCat.{v} R} (g : M ⟶ E i) :
    (∃! f : M ⟶ pseudocostandard E i, f ≫ pseudocostandardι E i = g) ↔
      ∀ j, i < j → ∀ f : E i ⟶ E j, g ≫ f = 0 := by
  simpa only [LE.ofLT_le_iff, not_not] using
    @existsUnique_comp_costandardι_iff R _ I (LE.ofLT I) E i M g

end Strict

variable [r : Preorder I] (E : I → ModuleCat.{v} R) (i : I)

/-- Every costandard lies in the corresponding pseudocostandard. -/
def pseudocostandardComparison : costandard E i ⟶ pseudocostandard E i :=
  @costandardLift R _ I (LE.ofLT I) E i _ (costandardι E i) fun _ hj f ↦
    costandardι_comp_eq_zero E i
      (fun h ↦ hj (LE.ofLT_le_iff.mpr (not_lt_of_ge h))) f

/-- The comparison identifies the two inclusions. -/
@[reassoc (attr := simp)]
theorem pseudocostandardComparison_ι :
    pseudocostandardComparison E i ≫ pseudocostandardι E i = costandardι E i :=
  @costandardLift_ι R _ I (LE.ofLT I) E i _ _ _

instance : Mono (pseudocostandardComparison E i) :=
  mono_of_mono_fac (pseudocostandardComparison_ι E i)

/-- The comparison is invertible exactly when the pseudocostandard inclusion
factors through the costandard. -/
theorem isIso_pseudocostandardComparison_iff :
    IsIso (pseudocostandardComparison E i) ↔
      ∃ g : pseudocostandard E i ⟶ costandard E i, g ≫ costandardι E i = pseudocostandardι E i := by
  constructor
  · intro h
    exact ⟨inv (pseudocostandardComparison E i), by
      rw [← pseudocostandardComparison_ι, IsIso.inv_hom_id_assoc]⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_, ?_⟩
    · rw [← cancel_mono (costandardι E i), Category.assoc, hg,
        pseudocostandardComparison_ι, Category.id_comp]
    · rw [← cancel_mono (pseudocostandardι E i), Category.assoc,
        pseudocostandardComparison_ι, hg, Category.id_comp]

variable {E i} {D : LabelledCovers.{u, v} R I} {ι : ∀ i, D.L i ⟶ E i}
  (hι : ∀ i, IsEssentialMono (ι i))

omit [Preorder I] in
/-- The pseudocostandard has no strictly higher labels. Only the ambient modules
at those higher labels need to be injective and to contain their simples. -/
theorem supportedOn_pseudocostandard [LT I] (i : I)
    (hu : ∀ j, i < j → ∃ u : D.L j ⟶ E j, Mono u)
    (hE : ∀ j, i < j → Injective (E j)) :
    D.supportedOn {j | ¬ i < j} (pseudocostandard E i) := by
  refine (D.supportedOn_iff _ _).mpr fun j hj f ↦ ?_
  by_contra hf
  have hij : i < j := Classical.byContradiction hj
  obtain ⟨u, hmono⟩ := hu j hij
  have := hE j hij
  obtain ⟨U, a, b, ha, hb⟩ :=
    ((D.cover j).isEssentialEpi.exists_mono_epi_iff_exists_ne_zero _).mpr ⟨f, hf⟩
  obtain ⟨g, hg⟩ := Injective.factors (b ≫ u) a
  have hz := @costandard_hom_eq_zero R _ I (LE.ofLT I) E i j
    (by simpa only [LE.ofLT_le_iff, not_not] using hij) _ g
  exact Simple.not_isZero _ (IsZero.of_epi_eq_zero b
    (zero_of_comp_mono u (by rw [← hg, hz, comp_zero])))

include hι in
/-- For an adapted preorder, each pseudocostandard is the costandard in the same hull. -/
theorem IsAdapted.isIso_pseudocostandardComparison [∀ j, Injective (E j)]
    (h : IsAdapted D) (i : I) : IsIso (pseudocostandardComparison E i) := by
  refine (isIso_pseudocostandardComparison_iff E i).mpr
    (h.exists_comp_costandardι_eq_of_maximal (hι i) ?_ _ (fun j _ ↦ ⟨ι j, hι j⟩))
  rintro k ⟨g, hg⟩ hik
  exact hg ((D.supportedOn_iff _ _).mp (supportedOn_pseudocostandard i
    (fun j _ ↦ ⟨ι j, (hι j).mono⟩) (fun _ _ ↦ inferInstance)) k (fun hk ↦ hk hik) g)

include hι in
/-- **Pseudocostandard criterion for adaptedness.** It suffices to compare the submodules
of the envelopes cut out by excluding strictly higher and all disallowed labels. -/
theorem isAdapted_iff_isIso_pseudocostandardComparison [∀ j, Injective (E j)] :
    IsAdapted D ↔ ∀ i, IsIso (pseudocostandardComparison E i) := by
  refine ⟨fun h ↦ h.isIso_pseudocostandardComparison hι, ?_⟩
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
  · refine (D.supportedOn_iff _ _).mpr fun j hj f ↦ ?_
    exact (D.supportedOn_iff _ _).mp (supportedOn_costandard hι i) j
      (fun e ↦ hj (hle j i e)) f
  · obtain ⟨a, ha, -⟩ :=
      (existsUnique_comp_pseudocostandardι_iff E i (@costandardι R _ I s.toLE E i)).mpr
        (fun j hij f ↦ @costandardι_comp_eq_zero R _ I s.toLE E i j
          ((s.lt_iff_le_not_ge i j).mp (hlt i j hij)).2 f)
    have : Mono a := mono_of_mono_fac ha
    have := h.isIso_pseudocostandardComparison hι i
    exact (D.supportedOn {j | j ≤ i}).prop_of_mono
      (a ≫ inv (pseudocostandardComparison E i)) (supportedOn_costandard hι i)

end TauCeti.StratifiedAlgebras
