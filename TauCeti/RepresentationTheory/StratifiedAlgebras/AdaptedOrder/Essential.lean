/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Minimal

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
    rintro j i (⟨f, hf⟩ | ⟨f, hf⟩) <;> by_contra e
    · exact hf ((D.supportedOn_iff _ _).mp (h i) j e f)
    · exact hf ((D.supportedOn_iff _ _).mp (h' i) j e f)

end Relation

variable [∀ i, Injective (E i)]

include hι in
/-- The presenting preorder bounds the generated relation, even without adaptedness. -/
theorem essentialLE_le [r : Preorder I] : essentialLE D E ≤ r.le :=
  (essentialLE_le_iff D E r).mpr ⟨supportedOn_standardQuotient D, supportedOn_costandard hι⟩

/-- The essential order from standards and costandards for matching covers and envelopes. -/
@[instance_reducible] def essentialOrder [PartialOrder I] : PartialOrder I where
  le := essentialLE D E
  lt i j := essentialLE D E i j ∧ ¬ essentialLE D E j i
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm i j hij hji := le_antisymm (essentialLE_le hι i j hij) (essentialLE_le hι j i hji)

/-- The underlying relation of the essential order. -/
@[simp]
theorem essentialOrder_le [PartialOrder I] : (essentialOrder hι).le = essentialLE D E := (rfl)

include hι

/-- Any preorder bounding the two supports of an adapted presentation is adapted. -/
theorem IsAdapted.of_essentialLE_le [r : Preorder I] (h : IsAdapted D)
    (s : Preorder I) (hle : @essentialLE R _ I D E r.toLE ≤ s.le) : @IsAdapted R _ I D s := by
  let := r
  apply (@isAdapted_def R _ I D s).mpr
  intro i j _ hji M p t hp ht
  have := hp.epi
  have := ht.mono
  have := (hι j).mono
  obtain ⟨a, ha⟩ := Projective.factors (D.projection i) p
  obtain ⟨b, hb⟩ := Injective.factors (ι j) t
  have : Mono b := ht.mono_of_mono_comp b (by rw [hb]; infer_instance)
  have hab : a ≫ b ≠ 0 := fun e ↦ D.projection_ne_zero i (by
    rw [← ha, zero_of_comp_mono _ e, zero_comp])
  obtain ⟨k, hk, hv, hw⟩ := h.exists_support_pair hι a b hab
  have hik := hle i k (.single (.inr hv))
  have hjk := hle j k (.single (.inl hw))
  exact ⟨k, hk, .inl ((s.lt_iff_le_not_ge i k).mpr
    ⟨hik, fun e ↦ hji (s.le_trans _ _ _ hjk e)⟩)⟩

namespace IsAdapted

variable [r : Preorder I] (h : IsAdapted D) in
include h in
/-- Every partial order containing the essential order preserves the costandards
as submodules of the chosen envelopes. In particular this holds for every refinement. -/
theorem exists_costandard_iso_of_essentialLE_le (s : PartialOrder I)
    (hle : @essentialLE R _ I D E r.toLE ≤ s.le) (i : I) :
    ∃ e : @costandard R _ I r.toLE E i ≅ @costandard R _ I s.toPreorder.toLE E i,
      e.hom ≫ @costandardι R _ I s.toPreorder.toLE E i =
        @costandardι R _ I r.toLE E i := by
  let := r
  obtain ⟨hΔ, hN⟩ := (essentialLE_le_iff D E s.toPreorder).mp hle
  exact exists_costandard_iso_of_supportedOn s.le i hι (hN i)
    (h.supportedOn_costandard_of_standardQuotient hι s hΔ i)

variable [r : PartialOrder I] (h : IsAdapted D)

include h

/-- The essential order is a lower bound precisely for adapted presentations
with the same labelled standards. -/
theorem essentialLE_le_iff_standardQuotient (s : PartialOrder I) :
    @essentialLE R _ I D E r.toPreorder.toLE ≤ s.le ↔ @IsAdapted R _ I D s.toPreorder ∧
      ∀ i, Nonempty (@standardQuotient R _ I r.toPreorder.toLE D.P i ≅
        @standardQuotient R _ I s.toPreorder.toLE D.P i) := by
  let := r
  constructor
  · intro hle
    obtain ⟨hΔ, hN⟩ := (essentialLE_le_iff D E s.toPreorder).mp hle
    refine ⟨h.of_essentialLE_le hι s.toPreorder hle, fun i ↦
      (nonempty_iso_standardQuotient_iff_standardKernel_eq D.P s.le i).mpr (le_antisymm ?_
        ((standardKernel_le_standardKernel_iff D s.le i).mpr (hΔ i)))⟩
    exact (@standardKernel_le_standardKernel_iff R _ I D s.toPreorder.toLE r.le i).mpr
      (h.supportedOn_standardQuotient_of_costandard hι s hN i)
  · rintro ⟨hs, he⟩
    apply (essentialLE_le_iff D E s.toPreorder).mpr
    refine ⟨fun i ↦ (D.supportedOn _).prop_of_iso (he i).some.symm
      (@supportedOn_standardQuotient R _ I D s.toPreorder.toLE i), ?_⟩
    exact @supportedOn_costandard_of_standardQuotient R _ I D E ι hι _ s.toPreorder hs r
      fun i ↦ (D.supportedOn _).prop_of_iso (he i).some (supportedOn_standardQuotient D i)

/-- The same universal property expressed using only labelled costandards. -/
theorem essentialLE_le_iff_costandard (s : PartialOrder I) :
    @essentialLE R _ I D E r.toPreorder.toLE ≤ s.le ↔ @IsAdapted R _ I D s.toPreorder ∧
      ∀ i, Nonempty (@costandard R _ I r.toPreorder.toLE E i ≅
        @costandard R _ I s.toPreorder.toLE E i) := by
  let := r
  constructor
  · exact fun hle ↦ ⟨h.of_essentialLE_le hι s.toPreorder hle,
      fun i ↦ ⟨(h.exists_costandard_iso_of_essentialLE_le hι s hle i).choose⟩⟩
  · rintro ⟨hs, he⟩
    apply (essentialLE_le_iff D E s.toPreorder).mpr
    refine ⟨?_, fun i ↦ (D.supportedOn _).prop_of_iso (he i).some.symm
      (@supportedOn_costandard R _ I D E ι hι s.toPreorder.toLE _ i)⟩
    exact @supportedOn_standardQuotient_of_costandard R _ I D E ι hι _ s.toPreorder hs r
      fun i ↦ (D.supportedOn _).prop_of_iso (he i).some (supportedOn_costandard hι i)

/-- The support construction agrees with the projective construction when the
standard kernel lattices are coatomic, in particular over an Artin algebra. -/
theorem essentialOrder_eq_minimalOrder [∀ i, IsCoatomic (Submodule R (standardKernel D.P i))] :
    essentialOrder hι = h.minimalOrder := by
  have he (s : PartialOrder I) :
      @essentialLE R _ I D E r.toPreorder.toLE ≤ s.le ↔
        (@minimalPreorder R _ I D r.toPreorder.toLE).le ≤ s.le := by
    let := r
    exact (h.essentialLE_le_iff_standardQuotient hι s).trans
      (minimalPreorder_le_iff_isAdapted_and_nonempty_iso_standardQuotient (D := D) s).symm
  have h₁ := (he h.minimalOrder).mpr (by rw [← h.minimalOrder_toPreorder])
  have h₂ := (he (essentialOrder hι)).mp le_rfl
  rw [← h.minimalOrder_toPreorder] at h₂
  exact PartialOrder.ext fun i j ↦ ⟨h₁ i j, h₂ i j⟩

/-- Among adapted orders, equality of essential orders is equivalent to equality
of the labelled standards up to isomorphism. -/
theorem essentialOrder_eq_iff_standardQuotient (s : PartialOrder I)
    (hs : @IsAdapted R _ I D s.toPreorder) :
    @essentialOrder R _ I D E ι hι _ r = @essentialOrder R _ I D E ι hι _ s ↔
      ∀ i, Nonempty (@standardQuotient R _ I r.toPreorder.toLE D.P i ≅
        @standardQuotient R _ I s.toPreorder.toLE D.P i) := by
  let := r
  constructor
  · intro e
    apply ((h.essentialLE_le_iff_standardQuotient hι s).mp ?_).2
    rw [← essentialOrder_le hι, e, @essentialOrder_le R _ I D E ι hι _ s]
    exact @essentialLE_le R _ I D E ι hι _ s.toPreorder
  · intro he
    have same (t : PartialOrder I) :
        @essentialLE R _ I D E r.toPreorder.toLE ≤ t.le ↔
          @essentialLE R _ I D E s.toPreorder.toLE ≤ t.le := by
      rw [@essentialLE_le_iff_standardQuotient R _ I D E ι hι _ r h t,
        @essentialLE_le_iff_standardQuotient R _ I D E ι hι _ s hs t]
      exact and_congr_right fun _ ↦ forall_congr' fun i ↦
        ⟨fun ⟨e⟩ ↦ ⟨(he i).some.symm ≪≫ e⟩, fun ⟨e⟩ ↦ ⟨(he i).some ≪≫ e⟩⟩
    have h₁ := (same (@essentialOrder R _ I D E ι hι _ s)).mpr le_rfl
    have h₂ := (same (essentialOrder hι)).mp le_rfl
    exact PartialOrder.ext fun i j ↦ ⟨h₁ i j, h₂ i j⟩

/-- Among adapted orders, labelled costandards determine and are determined
by the essential order. -/
theorem essentialOrder_eq_iff_costandard (s : PartialOrder I)
    (hs : @IsAdapted R _ I D s.toPreorder) :
    @essentialOrder R _ I D E ι hι _ r = @essentialOrder R _ I D E ι hι _ s ↔
      ∀ i, Nonempty (@costandard R _ I r.toPreorder.toLE E i ≅
        @costandard R _ I s.toPreorder.toLE E i) := by
  let := r
  rw [h.essentialOrder_eq_iff_standardQuotient hι s hs]
  exact (and_iff_right hs).symm.trans ((h.essentialLE_le_iff_standardQuotient hι s).symm.trans
    ((h.essentialLE_le_iff_costandard hι s).trans (and_iff_right hs)))

end IsAdapted

end TauCeti.StratifiedAlgebras
