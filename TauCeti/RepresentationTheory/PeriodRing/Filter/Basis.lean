/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic

import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.RepresentationTheory.PeriodRing.FixedBasis

/-!
# Bases of filter-invariant periods

Connects filter-based admissibility (`Representation.periodComparisonFilter`) to `B`-bases of
`B ⊗[F] V` consisting of `l`-invariant periods (`Representation.periodInvariantsFilter`).

## Main results

* `Representation.eventually_periodAction_linearCombination_eq`: along `l`, `periodAction` acts on
  a `B`-linear combination of `l`-invariant periods via its coefficients.
* `Representation.exists_basis_mem_periodInvariantsFilter`,
  `Representation.periodComparisonFilter_surjective_iff_exists_basis`: under invariant-fraction
  divisibility along `l`, an `l`-admissible representation admits a `B`-basis of `l`-invariant
  periods, and conversely.
* `Representation.exists_basis_mem_periodInvariants`,
  `Representation.periodComparison_surjective_iff_exists_basis`: global specialization for a
  regular period ring (`TauCeti.IsRegularPeriodRing`).

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §5.2;
  J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), 113–184.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.eventually_tensorAction_eq`,
  `New.Period.IsAdmissible.exists_basis`).
-/

public section

open Filter Module Submodule TensorProduct
open scoped TensorProduct

namespace Representation

section Coordinates

variable {F G B E V ι : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B] [CommSemiring E] [Algebra E B]
  [SMulCommClass F E B] [SMulCommClass G E B] (ρ : Representation F G V) (l : Filter G)

/-- Along `l`, `periodAction` acts on a `B`-linear combination of `l`-invariant periods via its
coefficients. -/
theorem eventually_periodAction_linearCombination_eq {x : ι → B ⊗[F] V}
    (hx : ∀ i, x i ∈ ρ.periodInvariantsFilter B E l) (a : ι →₀ B) :
    ∀ᶠ g in l, ρ.periodAction B g (Finsupp.linearCombination B x a) =
      Finsupp.linearCombination B x
        (Finsupp.mapRange (MulSemiringAction.toRingHom G B g) (map_zero _) a) :=
  TauCeti.eventually_apply_linearCombination_eq (ρ.periodAction B)
    (fun i ↦ (mem_periodInvariantsFilter_iff ρ l).mp (hx i)) a

end Coordinates

section Basis

variable {F G B E V : Type*} [Field F] [CommRing B] [IsCancelMulZero B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  (ρ : Representation F G V) (l : Filter G)

/-- **Basis of `l`-invariant periods.** Under invariant-fraction divisibility along `l`, if `ρ` is
admissible along `l`, then `B ⊗[F] V` has a `B`-basis of `l`-invariant periods. -/
theorem exists_basis_mem_periodInvariantsFilter
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in l, (g • b) * c = b * (g • c)) → c ∣ b)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∃ (s : Set (B ⊗[F] V)) (b : Basis s B (B ⊗[F] V)),
      ∀ i, b i ∈ ρ.periodInvariantsFilter B E l := by
  obtain ⟨s, b, hb⟩ := TauCeti.exists_basis_forall_eventually_apply_eq (σ := ρ.periodAction B) hfrac
    ((ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj)
  exact ⟨s, b, fun i ↦ (mem_periodInvariantsFilter_iff ρ l).mpr (hb i)⟩

/-- Under invariant-fraction divisibility along `l`, `ρ` is admissible along `l` if and only if
`B ⊗[F] V` admits a `B`-basis of elements of `periodInvariantsFilter B E l`. -/
theorem periodComparisonFilter_surjective_iff_exists_basis
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in l, (g • b) * c = b * (g • c)) → c ∣ b) :
    Function.Surjective (ρ.periodComparisonFilter B E l) ↔
      ∃ (s : Set (B ⊗[F] V)) (b : Basis s B (B ⊗[F] V)),
        ∀ i, b i ∈ ρ.periodInvariantsFilter B E l := by
  refine ⟨ρ.exists_basis_mem_periodInvariantsFilter l hfrac, fun ⟨s, b, hb⟩ ↦ ?_⟩
  rw [ρ.periodComparisonFilter_surjective_iff_span_eq_top l, eq_top_iff, ← b.span_eq]
  exact span_mono (Set.range_subset_iff.mpr fun i ↦ (mem_periodInvariantsFilter_iff ρ l).mp (hb i))

end Basis

section Regular

variable {F G B E V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B] [Field E] [Algebra E B]
  [SMulCommClass F E B] [SMulCommClass G E B] (ρ : Representation F G V)

/-- For a regular period ring `B`, if `periodComparison B E` is surjective then `B ⊗[F] V` has a
`B`-basis of elements of `periodInvariants B E`. -/
theorem exists_basis_mem_periodInvariants (h : TauCeti.IsRegularPeriodRing F E G B)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    ∃ (s : Set (B ⊗[F] V)) (b : Basis s B (B ⊗[F] V)), ∀ i, b i ∈ ρ.periodInvariants B E := by
  have := h.isDomain
  have hset : (ρ.periodInvariants B E : Set (B ⊗[F] V)) =
      {x | ∀ g : G, ρ.periodAction B g x = x} :=
    Set.ext fun _ ↦ mem_periodInvariants_iff ρ
  obtain ⟨s, b, hb⟩ := h.exists_basis_forall_apply_eq (ρ.periodAction B)
    (hset ▸ (ρ.periodComparison_surjective_iff_span_eq_top B E).mp hsurj)
  exact ⟨s, b, fun i ↦ (mem_periodInvariants_iff ρ).mpr (hb i)⟩

/-- For a regular period ring `B`, `periodComparison B E` is surjective if and only if `B ⊗[F] V`
admits a `B`-basis of elements of `periodInvariants B E`. -/
theorem periodComparison_surjective_iff_exists_basis (h : TauCeti.IsRegularPeriodRing F E G B) :
    Function.Surjective (ρ.periodComparison B E) ↔
      ∃ (s : Set (B ⊗[F] V)) (b : Basis s B (B ⊗[F] V)), ∀ i, b i ∈ ρ.periodInvariants B E := by
  refine ⟨ρ.exists_basis_mem_periodInvariants h, fun ⟨s, b, hb⟩ ↦ ?_⟩
  rw [ρ.periodComparison_surjective_iff_span_eq_top B E, eq_top_iff, ← b.span_eq]
  exact span_mono (Set.range_subset_iff.mpr hb)

end Regular

end Representation
