/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Flags
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.SingletonStrata
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Criterion
import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Orthogonality

/-!
# Standard stratification and the essential order

Standard stratification passes to every adapted order with the same labelled standards.
The essential order is the least presentation of the structure. Its refinements
are exactly the standardly stratified orders with the same standard-filtered class.

For a standard stratification on a partial order with injective-envelope marks,
maps out of projective covers detect the same labels for proper and ordinary
costandards. Thus the essential relation on singleton strata agrees with the
one on individual labels.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Proposition 2.9 and Lemma 2.18 for the quasihereditary case.
* V. Mazorchuk and E. Persson Westin,
  *Essential orders on stratified algebras with duality and S-subcategories in 𝒪*,
  [preprint](https://arxiv.org/abs/2011.11492), J. Pure Appl. Algebra 226 (2022),
  §2.2, for the two support conditions.
* T. Conde and J. Külshammer, *Exact Borel subalgebras, idempotent quotients
  and idempotent subalgebras*, [Definition 2.5](https://doi.org/10.1007/s00209-026-04005-8),
  for the essential order on individual labels.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}

variable [r : PartialOrder I]

namespace IsStandardlyStratified

variable (h : IsStandardlyStratified D)
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}
  (hι : ∀ i, IsEssentialMono (ι i))
  [∀ i, Injective (E i)]

include h hι

/-- For a standard stratification on a partial order with injective-envelope marks,
the essential relation on singleton strata agrees with the one defined using
ordinary costandards. -/
theorem stratumEssentialLE_id : stratumEssentialLE D ι id = essentialLE D E :=
  stratumEssentialLE_id_of_same_support fun i j ↦
    h.isAdapted.exists_hom_properCostandard_ne_zero_iff j
      (fun _ ↦ (hι j).mono) (fun k _ ↦ ⟨ι k, hι k⟩) (fun _ _ ↦ inferInstance)
      (fun _ _ ↦ le_antisymm) (h.hasFiniteFlag_P i)

/-- A partial order refines the essential order exactly when it is standardly stratified
and gives the same standard-filtered class for the chosen exact structure. -/
theorem essentialLE_le_iff_isStandardlyStratified_and_hasFiniteFlag_standardObjects_eq
    (B : ExactStructure (ModuleCat.{v} R)) (s : PartialOrder I) :
    essentialLE (r := r.toPreorder.toLE) D E ≤ s.le ↔ (letI := s; IsStandardlyStratified D) ∧
      B.hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
      B.hasFiniteFlag (letI := s; standardObjects D.P Set.univ) := by
  let := r
  have : Std.Refl s.toPreorder.toLE.le := ⟨s.le_refl⟩
  rw [h.isAdapted.essentialLE_le_iff_isAdapted_and_nonempty_iso_standardQuotient hι s,
    hasFiniteFlag_standardObjects_eq_iff (r := r.toPreorder.toLE) D B s.toPreorder.toLE]
  simp only [Set.mem_univ, forall_const]
  exact ⟨fun ⟨hs, e⟩ ↦ ⟨h.of_isAdapted_of_nonempty_iso_standardQuotient s.toPreorder hs e, e⟩,
    fun ⟨hs, e⟩ ↦ ⟨IsPrestandardlyStratified.isAdapted (r := s.toPreorder) hs, e⟩⟩

/-- The essential order presents a standardly stratified structure itself. -/
theorem isStandardlyStratified_essentialOrder :
    letI := essentialOrder hι; IsStandardlyStratified D :=
  ((h.essentialLE_le_iff_isStandardlyStratified_and_hasFiniteFlag_standardObjects_eq hι
    (ExactStructure.abelian _) (essentialOrder hι)).mp (essentialOrder_le hι).ge).1

/-- The essential relation is least among standardly stratified presentations with
the same standard-filtered class, hence is the unique minimal one. -/
theorem isLeast_essentialOrder (B : ExactStructure (ModuleCat.{v} R)) :
    IsLeast {t : I → I → Prop | ∃ s : PartialOrder I, t = s.le ∧
      (letI := s; IsStandardlyStratified D) ∧
      B.hasFiniteFlag (letI := r; standardObjects D.P Set.univ) =
        B.hasFiniteFlag (letI := s; standardObjects D.P Set.univ)} (essentialOrder hι).le := by
  have he := h.essentialLE_le_iff_isStandardlyStratified_and_hasFiniteFlag_standardObjects_eq hι B
  refine ⟨⟨essentialOrder hι, rfl, (he _).mp (essentialOrder_le hι).ge⟩, ?_⟩
  rintro t ⟨s, rfl, hs⟩
  exact (essentialOrder_le (r := r) hι).le.trans ((he s).mpr hs)

end IsStandardlyStratified

end TauCeti.StratifiedAlgebras
