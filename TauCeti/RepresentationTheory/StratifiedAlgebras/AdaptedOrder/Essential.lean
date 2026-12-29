/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Minimal
import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Pseudocostandard

/-!
# The essential order of an adapted order

Generate a relation from the supports of standards and costandards on individual
simple labels. A partial order contains it exactly when it is adapted with the same
labelled standards, and equivalently when it is adapted with the same labelled
costandards. Thus the essential order is the least such presentation. No finiteness
condition on the standard kernels is needed for this construction.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Proposition 2.9.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))

section Relation

variable [r : LE I] (D E)

/-- The reflexive transitive closure of the two support relations on simple labels.
Both occurrences at label j generate inequalities towards j. -/
def essentialLE : I → I → Prop :=
  Relation.ReflTransGen fun i j ↦
    (∃ f : D.P i ⟶ standardQuotient D.P j, f ≠ 0) ∨ ∃ f : D.P i ⟶ costandard E j, f ≠ 0

/-- Unfold the essential relation to introduce generating edges or induct on paths. -/
theorem essentialLE_def (i j : I) :
    essentialLE D E i j ↔ Relation.ReflTransGen (fun k l ↦
      (∃ f : D.P k ⟶ standardQuotient D.P l, f ≠ 0) ∨
      ∃ f : D.P k ⟶ costandard E l, f ≠ 0) i j := (Iff.rfl)

/-- It suffices to test a proposed upper bound on the two support families. -/
theorem essentialLE_le_iff (s : Preorder I) :
    essentialLE D E ≤ s.le ↔
      (∀ i, D.supportedOn {j | s.le j i} (standardQuotient D.P i)) ∧
      ∀ i, D.supportedOn {j | s.le j i} (costandard E i) := by
  constructor
  · intro h
    constructor
    · exact fun i ↦ (D.supportedOn_iff _ _).mpr fun j hj f ↦
        Classical.byContradiction fun hf ↦ hj (h j i (.single (.inl ⟨f, hf⟩)))
    · exact fun i ↦ (D.supportedOn_iff _ _).mpr fun j hj f ↦
        Classical.byContradiction fun hf ↦ hj (h j i (.single (.inr ⟨f, hf⟩)))
  · rintro ⟨h, h'⟩
    refine Relation.reflTransGen_le_of_le (r := s.le) ?_
    rintro j i (⟨f, hf⟩ | ⟨f, hf⟩)
    · exact D.mem_of_supportedOn_of_ne_zero (h i) f hf
    · exact D.mem_of_supportedOn_of_ne_zero (h' i) f hf

end Relation

variable [∀ i, Injective (E i)]

include hι in
/-- The presenting preorder bounds the generated relation, even without adaptedness. -/
theorem essentialLE_le [r : Preorder I] : essentialLE D E ≤ r.le :=
  (essentialLE_le_iff D E r).mpr ⟨supportedOn_standardQuotient D, supportedOn_costandard hι⟩

/-- The essential order from standards and costandards for matching covers and envelopes. -/
@[instance_reducible] def essentialOrder [r : PartialOrder I] : PartialOrder I where
  le := essentialLE D E
  lt i j := essentialLE D E i j ∧ ¬ essentialLE D E j i
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm i j hij hji := le_antisymm (essentialLE_le hι i j hij) (essentialLE_le hι j i hji)

/-- The underlying relation of the essential order. -/
@[simp]
theorem essentialOrder_le [r : PartialOrder I] :
    (essentialOrder (r := r) hι).le = essentialLE D E := (rfl)

include hι

-- In comparisons, r presents the original families and s is the proposed new order.
-- Local instances select which order supplies the families in each comparison.

/-- Any preorder bounding the two supports of an adapted presentation is adapted. -/
theorem IsAdapted.of_essentialLE_le [r : Preorder I] (h : IsAdapted D)
    (s : Preorder I) (hle : essentialLE (r := r.toLE) D E ≤ s.le) : (letI := s; IsAdapted D) := by
  let := s
  apply (isAdapted_iff_isIso_pseudocostandardComparison hι).mpr
  intro i
  have hs : D.supportedOn {j | j ≤ i} (pseudocostandard E i) := by
    refine (D.supportedOn_iff _ _).mpr fun j hj a ↦ ?_
    by_contra ha
    let b := pseudocostandardι E i
    obtain ⟨k, ⟨u, hu⟩, hv, hw⟩ :=
      letI := r
      h.exists_support_pair hι a b (fun e ↦ ha (zero_of_comp_mono _ e))
    -- The old supports force a label strictly above i in the new pseudocostandard.
    have hjk := hle j k (.single (.inr hv))
    have hik := hle i k (.single (.inl hw))
    have hk : ¬ i < k := D.mem_of_supportedOn_of_ne_zero
      (supportedOn_pseudocostandard (E := E) i (fun l _ ↦ ⟨ι l, (hι l).mono⟩)
        (fun _ _ ↦ inferInstance)) u hu
    exact hk (lt_of_le_not_ge hik (fun hki ↦ hj (s.le_trans _ _ _ hjk hki)))
  refine (isIso_pseudocostandardComparison_iff E i).mpr
    ⟨costandardLift E i (pseudocostandardι E i) ?_, costandardLift_ι ..⟩
  exact fun j hj f ↦ D.hom_eq_zero_of_supportedOn (hι j) hs hj (_ ≫ f)

namespace IsAdapted

variable [r : Preorder I] (h : IsAdapted D) in
include h in
/-- Every partial order containing the essential order preserves the costandards
as submodules of the chosen envelopes. In particular this holds for every refinement. -/
theorem exists_costandard_iso_of_essentialLE_le (s : PartialOrder I)
    (hle : essentialLE (r := r.toLE) D E ≤ s.le) (i : I) :
    ∃ e : (letI := r; costandard E i) ≅ (letI := s.toPreorder.toLE; costandard E i),
      e.hom ≫ (letI := s.toPreorder.toLE; costandardι E i) =
        (letI := r; costandardι E i) := by
  let := r
  obtain ⟨hΔ, hN⟩ := (essentialLE_le_iff D E s.toPreorder).mp hle
  exact exists_costandard_iso_of_supportedOn hι s.le i (hN i)
    (h.supportedOn_costandard_of_standardQuotient hι s hΔ i)

variable [r : PartialOrder I] (h : IsAdapted D)

include h

/-- The essential order is a lower bound precisely for adapted presentations
with the same labelled standards. -/
theorem essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient (s : PartialOrder I) :
    essentialLE (r := r.toPreorder.toLE) D E ≤ s.le ↔ (letI := s.toPreorder; IsAdapted D) ∧
      ∀ i, Nonempty ((letI := r; standardQuotient D.P i) ≅
        (letI := s.toPreorder.toLE; standardQuotient D.P i)) := by
  let := r
  constructor
  · intro hle
    obtain ⟨hΔ, hN⟩ := (essentialLE_le_iff D E s.toPreorder).mp hle
    refine ⟨h.of_essentialLE_le hι s.toPreorder hle, fun i ↦
      (nonempty_iso_standardQuotient_iff_standardKernel_eq D.P s.le i).mpr (le_antisymm ?_
        ((standardKernel_le_standardKernel_iff D s.le i).mpr (hΔ i)))⟩
    exact (letI := s.toPreorder.toLE; standardKernel_le_standardKernel_iff D r.le i).mpr
      (h.supportedOn_standardQuotient_of_costandard hι s hN i)
  · rintro ⟨hs, he⟩
    apply (essentialLE_le_iff D E s.toPreorder).mpr
    refine ⟨fun i ↦ (D.supportedOn _).prop_of_iso (he i).some.symm
      (letI := s.toPreorder.toLE; supportedOn_standardQuotient D i), ?_⟩
    exact supportedOn_costandard_of_standardQuotient (r := s.toPreorder) hι hs r
      fun i ↦ (D.supportedOn _).prop_of_iso (he i).some (supportedOn_standardQuotient D i)

/-- The same universal property expressed using only labelled costandards. -/
theorem essentialLE_le_iff_isAdapted_and_nonempty_iso_costandard (s : PartialOrder I) :
    essentialLE (r := r.toPreorder.toLE) D E ≤ s.le ↔ (letI := s.toPreorder; IsAdapted D) ∧
      ∀ i, Nonempty ((letI := r; costandard E i) ≅
        (letI := s.toPreorder.toLE; costandard E i)) := by
  let := r
  constructor
  · exact fun hle ↦ ⟨h.of_essentialLE_le hι s.toPreorder hle,
      fun i ↦ ⟨(h.exists_costandard_iso_of_essentialLE_le hι s hle i).choose⟩⟩
  · rintro ⟨hs, he⟩
    apply (essentialLE_le_iff D E s.toPreorder).mpr
    refine ⟨?_, fun i ↦ (D.supportedOn _).prop_of_iso (he i).some.symm
      (supportedOn_costandard (r := s.toPreorder.toLE) hι i)⟩
    exact supportedOn_standardQuotient_of_costandard (r := s.toPreorder) hι hs r
      fun i ↦ (D.supportedOn _).prop_of_iso (he i).some (supportedOn_costandard hι i)

/-- The essential order of an adapted presentation is adapted. -/
theorem isAdapted_essentialOrder :
    (letI := (essentialOrder hι).toPreorder; IsAdapted D) :=
  h.of_essentialLE_le hι (essentialOrder hι).toPreorder le_rfl

/-- The essential order is the least adapted partial order preserving the labelled
standard quotients up to isomorphism. -/
theorem isLeast_essentialOrder :
    IsLeast {t : I → I → Prop | ∃ s : PartialOrder I, t = s.le ∧
      (letI := s.toPreorder; IsAdapted D) ∧ ∀ i, Nonempty (
        (letI := r; standardQuotient D.P i) ≅
        (letI := s.toPreorder.toLE; standardQuotient D.P i))} (essentialOrder hι).le := by
  have he := h.essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient hι
  refine ⟨⟨essentialOrder hι, rfl, (he (essentialOrder hι)).mp le_rfl⟩, ?_⟩
  rintro t ⟨s, rfl, hs⟩
  exact (he s).mpr hs

/-- Passing to the essential order preserves each costandard inside its envelope. -/
theorem exists_costandard_iso_essentialOrder (i : I) :
    ∃ e : costandard E i ≅ (letI := (essentialOrder hι).toPreorder.toLE; costandard E i),
      e.hom ≫ (letI := (essentialOrder hι).toPreorder.toLE; costandardι E i) =
        costandardι E i :=
  h.exists_costandard_iso_of_essentialLE_le hι (essentialOrder hι) le_rfl i

/-- The support construction agrees with the projective construction when the
standard kernel lattices are coatomic, in particular over an Artin algebra. -/
theorem essentialOrder_eq_minimalOrder [∀ i, IsCoatomic (Submodule R (standardKernel D.P i))] :
    essentialOrder hι = h.minimalOrder := by
  have he (s : PartialOrder I) :
      essentialLE (r := r.toPreorder.toLE) D E ≤ s.le ↔
        (minimalPreorder (r := r.toPreorder.toLE) D).le ≤ s.le := by
    let := r
    exact (h.essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient hι s).trans
      (minimalPreorder_le_iff_isAdapted_and_nonempty_iso_standardQuotient (D := D) s).symm
  have h₁ := (he h.minimalOrder).mpr (by rw [← h.minimalOrder_toPreorder])
  have h₂ := (he (essentialOrder hι)).mp le_rfl
  rw [← h.minimalOrder_toPreorder] at h₂
  exact PartialOrder.ext fun i j ↦ ⟨h₁ i j, h₂ i j⟩

/-- Among adapted orders, equality of essential orders is equivalent to equality
of the labelled standards up to isomorphism. -/
theorem essentialOrder_eq_iff_nonempty_iso_standardQuotient (s : PartialOrder I)
    (hs : (letI := s.toPreorder; IsAdapted D)) :
    essentialOrder (r := r) hι = essentialOrder (r := s) hι ↔
      ∀ i, Nonempty ((letI := r; standardQuotient D.P i) ≅
        (letI := s.toPreorder.toLE; standardQuotient D.P i)) := by
  let := r
  constructor
  · intro e
    apply ((h.essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient hι s).mp ?_).2
    rw [← essentialOrder_le hι, e, essentialOrder_le (r := s) hι]
    exact essentialLE_le (r := s.toPreorder) hι
  · intro he
    have same (t : PartialOrder I) :
        essentialLE (r := r.toPreorder.toLE) D E ≤ t.le ↔
          essentialLE (r := s.toPreorder.toLE) D E ≤ t.le := by
      rw [essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient (r := r) hι h t,
        essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient (r := s) hι hs t]
      exact and_congr_right fun _ ↦ forall_congr' fun i ↦
        ⟨fun ⟨e⟩ ↦ ⟨(he i).some.symm ≪≫ e⟩, fun ⟨e⟩ ↦ ⟨(he i).some ≪≫ e⟩⟩
    have h₁ := (same (essentialOrder (r := s) hι)).mpr le_rfl
    have h₂ := (same (essentialOrder hι)).mp le_rfl
    exact PartialOrder.ext fun i j ↦ ⟨h₁ i j, h₂ i j⟩

/-- Taking the essential order of an adapted partial order is idempotent. -/
theorem essentialOrder_essentialOrder :
    essentialOrder (r := essentialOrder hι) hι = essentialOrder hι := by
  obtain ⟨hs, he⟩ := (h.essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient
    hι (essentialOrder hι)).mp (essentialOrder_le hι).ge
  exact ((h.essentialOrder_eq_iff_nonempty_iso_standardQuotient hι
    (essentialOrder hι) hs).mpr he).symm

/-- Among adapted orders, labelled costandards determine and are determined
by the essential order. -/
theorem essentialOrder_eq_iff_nonempty_iso_costandard (s : PartialOrder I)
    (hs : (letI := s.toPreorder; IsAdapted D)) :
    essentialOrder (r := r) hι = essentialOrder (r := s) hι ↔
      ∀ i, Nonempty ((letI := r; costandard E i) ≅
        (letI := s.toPreorder.toLE; costandard E i)) := by
  let := r
  rw [h.essentialOrder_eq_iff_nonempty_iso_standardQuotient hι s hs]
  exact (and_iff_right hs).symm.trans
    ((h.essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient hι s).symm.trans
      ((h.essentialLE_le_iff_isAdapted_and_nonempty_iso_costandard hι s).trans (and_iff_right hs)))

end IsAdapted

end TauCeti.StratifiedAlgebras
