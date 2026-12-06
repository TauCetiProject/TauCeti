/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter

import TauCeti.LinearAlgebra.Basis.FixedBySemilinear

/-!
# Bases of filter-invariant periods

Connects filter-based admissibility (`Representation.periodComparisonFilter`) to `B`-bases of
`B ⊗[F] V` consisting of `l`-invariant periods (`Representation.periodInvariantsFilter`).

## Main results

* `Representation.eventually_periodAction_linearCombination_eq`,
  `Representation.eventually_repr_periodAction_eq_mapRange`,
  `Representation.eventually_forall_smul_repr_eq`: `periodAction` acts on coordinates in a basis
  of `l`-invariant periods through the `G`-action on `B`.
* `Representation.mem_span_of_smul_mem_span_periodInvariantsFilter`: saturation of the `B`-span of
  `l`-invariant periods on `l`-invariant periods.
* `Representation.exists_basis_mem_periodInvariantsFilter`,
  `Representation.periodComparisonFilter_surjective_iff_exists_basis`: an `l`-admissible
  representation admits a `B`-basis of `l`-invariant periods, and conversely.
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
        (Finsupp.mapRange (MulSemiringAction.toRingHom G B g) (map_zero _) a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => filter_upwards [h₁, h₂] with g hg₁ hg₂; simp [Finsupp.mapRange_add, hg₁, hg₂]
  | single i _ =>
    filter_upwards [(mem_periodInvariantsFilter_iff ρ l).mp (hx i)] with g hg; simp [hg]

/-- In a `B`-basis of `l`-invariant periods, for every `x` and `l`-almost all `g`, the coordinates
of `periodAction B g x` are the `g`-images of the coordinates of `x`. -/
theorem eventually_repr_periodAction_eq_mapRange (b : Basis ι B (B ⊗[F] V))
    (hb : ∀ i, b i ∈ ρ.periodInvariantsFilter B E l) (x : B ⊗[F] V) :
    ∀ᶠ g in l, b.repr (ρ.periodAction B g x) =
      Finsupp.mapRange (MulSemiringAction.toRingHom G B g) (map_zero _) (b.repr x) :=
  b.eventually_repr_apply_eq_mapRange (σ := ρ.periodAction B)
    (fun i ↦ (mem_periodInvariantsFilter_iff ρ l).mp (hb i)) x

/-- In a `B`-basis of `l`-invariant periods, the coordinates of any `l`-invariant period are fixed
by `l`-almost all `g`. -/
theorem eventually_forall_smul_repr_eq (b : Basis ι B (B ⊗[F] V))
    (hb : ∀ i, b i ∈ ρ.periodInvariantsFilter B E l) {x : B ⊗[F] V}
    (hx : x ∈ ρ.periodInvariantsFilter B E l) :
    ∀ᶠ g in l, ∀ i, g • b.repr x i = b.repr x i :=
  b.eventually_forall_apply_repr_eq (σ := ρ.periodAction B)
    (fun i ↦ (mem_periodInvariantsFilter_iff ρ l).mp (hb i))
    ((mem_periodInvariantsFilter_iff ρ l).mp hx)

end Coordinates

section Basis

variable {F G B E V : Type*} [Field F] [CommRing B] [IsCancelMulZero B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  (ρ : Representation F G V) (l : Filter G)

/-- If every `l`-invariant fraction `b / c` of `B` has `c ∣ b`, the `B`-span of any set of
`l`-invariant periods is saturated on `l`-invariant periods. -/
theorem mem_span_of_smul_mem_span_periodInvariantsFilter {s : Set (B ⊗[F] V)} {x : B ⊗[F] V} {a : B}
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in l, (g • b) * c = b * (g • c)) → c ∣ b)
    (hs : ∀ y ∈ s, y ∈ ρ.periodInvariantsFilter B E l) (hx : x ∈ ρ.periodInvariantsFilter B E l)
    (ha : a ≠ 0) (hax : a • x ∈ span B s) : x ∈ span B s :=
  TauCeti.mem_span_of_smul_mem_span_of_eventually_apply_eq (σ := ρ.periodAction B) hfrac
    (fun y hy ↦ (mem_periodInvariantsFilter_iff ρ l).mp (hs y hy))
    ((mem_periodInvariantsFilter_iff ρ l).mp hx) ha hax

/-- **Basis of `l`-invariant periods.** If every `l`-invariant fraction `b / c` of `B` has `c ∣ b`
and `ρ` is admissible along `l`, then `B ⊗[F] V` has a `B`-basis of `l`-invariant periods. -/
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
  obtain ⟨s, b, hb⟩ := ρ.exists_basis_mem_periodInvariantsFilter ⊤ (fun b c hc hbc ↦ by
    obtain ⟨e, he⟩ := h.exists_algebraMap_mul_eq hc (Filter.eventually_top.mp hbc)
    exact ⟨algebraMap E B e, by rw [← he, mul_comm]⟩)
    ((ρ.periodComparisonFilter_surjective_top_iff).mpr hsurj)
  exact ⟨s, b, fun i ↦ by simpa using hb i⟩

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
