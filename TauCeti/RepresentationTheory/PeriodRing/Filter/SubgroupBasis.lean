/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Filter-invariant periods and admissibility over a subgroup basis

For any subgroup `K : Subgroup G`, the period invariants of the restriction `ρ.comp K.subtype`
equal the principal-filter invariants `ρ.periodInvariantsFilter B E (𝓟 (K : Set G))`.

When a filter `l` on a group `G` has a basis `hl : l.HasBasis p (fun i ↦ (H i : Set G))` of
subgroups (such as the neighbourhood filter of `1` in a profinite Galois group `G_K` with the
basis of open subgroups `G_L`), an element of `B ⊗[F] V` is fixed along `l` if and only if it is
fixed by some `H i` with `p i`. Consequently:

* `periodInvariantsFilter B E l` has carrier equal to the union of the subgroup period invariants
  `(ρ.comp (H i).subtype).periodInvariants B E` over `p i`, and equals their supremum.
* The range of `periodComparisonFilter B E l` is the supremum of the ranges of the subgroup
  comparison maps `(ρ.comp (H i).subtype).periodComparison B E`.
* When `B ⊗[F] V` is finitely generated over `B` (for instance, whenever `V` is
  finite-dimensional over `F`), compactness of `⊤` (`Submodule.fg_iff_compact`) shows that
  `periodComparisonFilter B E l` is surjective if and only if
  `(ρ.comp (H i).subtype).periodComparison B E` is surjective for some `i` with `p i`.
* When additionally `B ⊗[F] V` is finitely generated over `B` and `B` is a regular period ring for
  every `H i` with `p i`, surjectivity of `periodComparisonFilter B E l` is equivalent to
  bijectivity of `(ρ.comp (H i).subtype).periodComparison B E` for some `i` with `p i`.

## Main results

* `Representation.periodInvariants_comp_subtype`: subgroup-restricted period invariants equal
  principal-filter invariants `periodInvariantsFilter B E (𝓟 (K : Set G))`.
* `Representation.range_periodComparison_comp_subtype_anti`: the range of `periodComparison` on a
  subgroup restriction is antitone in the subgroup.
* `Representation.mem_periodInvariantsFilter_iff_exists_subgroup`: membership in
  `periodInvariantsFilter B E l` equals membership in `(ρ.comp (H i).subtype).periodInvariants B E`
  for some `i` with `p i`.
* `Representation.coe_periodInvariantsFilter_eq_biUnion`: carrier of
  `periodInvariantsFilter B E l` as the indexed union of subgroup period invariants.
* `Representation.periodInvariantsFilter_eq_biSup`: `periodInvariantsFilter B E l` as the
  supremum of subgroup period invariants.
* `Representation.range_periodComparisonFilter_eq_biSup`: range of `periodComparisonFilter B E l`
  as the supremum of subgroup comparison ranges.
* `Representation.periodComparisonFilter_surjective_iff_exists_subgroup`: under finite generation
  of `B ⊗[F] V` over `B`, surjectivity of `periodComparisonFilter B E l` equals surjectivity of
  `(ρ.comp (H i).subtype).periodComparison B E` for some `i` with `p i`.
* `Representation.periodComparisonFilter_surjective_iff_exists_subgroup_bijective`: under finite
  generation of `B ⊗[F] V` over `B` and regularity of `B` on each `H i`, surjectivity of
  `periodComparisonFilter B E l` equals bijectivity of
  `(ρ.comp (H i).subtype).periodComparison B E` for some `i` with `p i`.

## Provenance

Original formalization with no external formal source; formalizes the directed-union and
subgroup-reduction characterization of potential admissibility along a subgroup-basis filter.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
-/

public section

open Filter Module TensorProduct
open scoped Filter TensorProduct

namespace Representation

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (B E : Type*) [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- Period invariants of the restriction `ρ.comp K.subtype` equal the principal-filter invariants
along `𝓟 (K : Set G)`. -/
theorem periodInvariants_comp_subtype (ρ : Representation F G V) (K : Subgroup G) :
    periodInvariants B (ρ.comp K.subtype) E = ρ.periodInvariantsFilter B E (𝓟 (K : Set G)) := by
  rw [← periodInvariantsFilter_top,
    periodInvariantsFilter_comp ρ K.subtype (fun g b ↦ Subgroup.smul_def g b),
    Filter.map_top, Subgroup.coe_subtype, Subtype.range_coe]

/-- The range of `periodComparison` on a subgroup restriction is antitone in the subgroup. -/
theorem range_periodComparison_comp_subtype_anti (ρ : Representation F G V)
    {K₁ K₂ : Subgroup G} (h : K₁ ≤ K₂) :
    LinearMap.range (periodComparison B (ρ.comp K₂.subtype) E) ≤
      LinearMap.range (periodComparison B (ρ.comp K₁.subtype) E) := by
  simp only [range_periodComparison, periodInvariants_comp_subtype]
  exact Submodule.span_mono
    (ρ.periodInvariantsFilter_antitone (Filter.principal_mono.mpr (SetLike.coe_subset_coe.mpr h)))

section Basis

variable {ι : Type*} {l : Filter G} {p : ι → Prop} {H : ι → Subgroup G}

/-- When `l` has a basis of subgroups `H i` (`p i`), an element of `B ⊗[F] V` is fixed along `l`
iff it is fixed by `H i` for some `i` with `p i`. -/
theorem mem_periodInvariantsFilter_iff_exists_subgroup
    (hl : l.HasBasis p (fun i ↦ (H i : Set G))) (ρ : Representation F G V) (x : B ⊗[F] V) :
    x ∈ ρ.periodInvariantsFilter B E l ↔
      ∃ i, p i ∧ x ∈ periodInvariants B (ρ.comp (H i).subtype) E := by
  simp only [periodInvariants_comp_subtype, mem_periodInvariantsFilter_iff, hl.eventually_iff,
    Filter.eventually_principal]

/-- When `l` has a basis of subgroups `H i` (`p i`), the underlying set of
`periodInvariantsFilter B E l` is the union of the subgroup period invariants over `p i`. -/
theorem coe_periodInvariantsFilter_eq_biUnion (hl : l.HasBasis p (fun i ↦ (H i : Set G)))
    (ρ : Representation F G V) :
    (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) =
      ⋃ (i) (_ : p i), (periodInvariants B (ρ.comp (H i).subtype) E : Set (B ⊗[F] V)) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_iUnion,
    mem_periodInvariantsFilter_iff_exists_subgroup B E hl ρ, exists_prop]

/-- When `l` has a basis of subgroups `H i` (`p i`), `periodInvariantsFilter B E l` is the
supremum of the subgroup period invariants over `p i`. -/
theorem periodInvariantsFilter_eq_biSup (hl : l.HasBasis p (fun i ↦ (H i : Set G)))
    (ρ : Representation F G V) :
    ρ.periodInvariantsFilter B E l =
      ⨆ (i) (_ : p i), periodInvariants B (ρ.comp (H i).subtype) E := by
  rw [← Submodule.span_eq (ρ.periodInvariantsFilter B E l),
    coe_periodInvariantsFilter_eq_biUnion B E hl ρ, Submodule.span_iUnion₂]
  simp

/-- When `l` has a basis of subgroups `H i` (`p i`), the range of `periodComparisonFilter B E l`
is the supremum of the ranges of the subgroup comparison maps over `p i`. -/
theorem range_periodComparisonFilter_eq_biSup (hl : l.HasBasis p (fun i ↦ (H i : Set G)))
    (ρ : Representation F G V) :
    LinearMap.range (ρ.periodComparisonFilter B E l) =
      ⨆ (i) (_ : p i), LinearMap.range (periodComparison B (ρ.comp (H i).subtype) E) := by
  simp only [range_periodComparisonFilter, range_periodComparison,
    coe_periodInvariantsFilter_eq_biUnion B E hl ρ, Submodule.span_iUnion₂]

/-- When `l` has a basis of subgroups `H i` (`p i`) and `B ⊗[F] V` is finitely generated over `B`
(in particular whenever `V` is finite-dimensional over `F`), `periodComparisonFilter B E l` is
surjective iff the subgroup comparison map is surjective for some `i` with `p i`. -/
theorem periodComparisonFilter_surjective_iff_exists_subgroup [Module.Finite B (B ⊗[F] V)]
    (hl : l.HasBasis p (fun i ↦ (H i : Set G))) (ρ : Representation F G V) :
    Function.Surjective (ρ.periodComparisonFilter B E l) ↔
      ∃ i, p i ∧ Function.Surjective (periodComparison B (ρ.comp (H i).subtype) E) := by
  simp only [← LinearMap.range_eq_top, range_periodComparisonFilter_eq_biSup B E hl ρ]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, h⟩ ↦ eq_top_iff.mpr (h.ge.trans (le_iSup₂_of_le i hi le_rfl))⟩
  let S : Set (Submodule B (B ⊗[F] V)) :=
    {M | ∃ i, p i ∧ M = LinearMap.range (periodComparison B (ρ.comp (H i).subtype) E)}
  have hne : S.Nonempty := by
    obtain ⟨i, hi, -⟩ := hl.mem_iff.mp Filter.univ_mem
    exact ⟨_, i, hi, rfl⟩
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    obtain ⟨k, hk, hsub⟩ := hl.mem_iff.mp (Filter.inter_mem (hl.mem_of_mem hi) (hl.mem_of_mem hj))
    refine ⟨_, ⟨k, hk, rfl⟩,
      range_periodComparison_comp_subtype_anti B E ρ
        (SetLike.coe_subset_coe.mp (hsub.trans Set.inter_subset_left)),
      range_periodComparison_comp_subtype_anti B E ρ
        (SetLike.coe_subset_coe.mp (hsub.trans Set.inter_subset_right))⟩
  have hsSup : ⊤ ≤ sSup S := by
    rw [← h]
    exact iSup₂_le fun i hi ↦ le_sSup ⟨i, hi, rfl⟩
  obtain ⟨M, ⟨i, hi, rfl⟩, hM⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le _).mp
      ((Submodule.fg_iff_compact (⊤ : Submodule B (B ⊗[F] V))).mp Module.Finite.fg_top)
      S hne hdir hsSup
  exact ⟨i, hi, eq_top_iff.mpr hM⟩

/-- When `l` has a basis of subgroups `H i` (`p i`), `B ⊗[F] V` is finitely generated over `B`,
and `B` is a regular period ring for every `H i` with `p i`, surjectivity of
`periodComparisonFilter B E l` is equivalent to bijectivity of the subgroup comparison map for
some `i` with `p i`. -/
theorem periodComparisonFilter_surjective_iff_exists_subgroup_bijective {E : Type*} [Field E]
    [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B] [Module.Finite B (B ⊗[F] V)]
    (hl : l.HasBasis p (fun i ↦ (H i : Set G))) (ρ : Representation F G V)
    (hreg : ∀ i, p i → TauCeti.IsRegularPeriodRing F E (H i) B) :
    Function.Surjective (ρ.periodComparisonFilter B E l) ↔
      ∃ i, p i ∧ Function.Bijective (periodComparison B (ρ.comp (H i).subtype) E) := by
  rw [periodComparisonFilter_surjective_iff_exists_subgroup B E hl ρ]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦
    ⟨fun h ↦ ⟨periodComparison_injective (ρ.comp (H i).subtype) (hreg i hi), h⟩,
      Function.Bijective.surjective⟩

end Basis

end Representation
