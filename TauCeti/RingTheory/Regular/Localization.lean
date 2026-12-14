/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Localization.Colon
import TauCeti.RingTheory.Localization.Ideal

/-!
# Spreading out weakly regular sequences from a localization

Over a Noetherian ring, weak regularity of a sequence is a family of inclusions of finitely
generated colon ideals. Such an inclusion which holds in a localization holds after inverting a
single element of the submonoid. Hence a sequence of `R` whose image is weakly regular in a
localization `M⁻¹R` is weakly regular in every localization inverting a suitable `r ∈ M`.

## Main results

* `RingTheory.Sequence.isWeaklyRegular_map_iff_forall_map_colon_le`: the image of a sequence is
  weakly regular in a localization exactly when the colon inclusions expressing weak regularity
  hold after extending the ideals.
* `RingTheory.Sequence.IsWeaklyRegular.exists_mem_of_isLocalization`: a sequence weakly regular in
  a localization `M⁻¹R` of a Noetherian ring stays weakly regular in every localization inverting
  a suitable element of `M`.
* `RingTheory.Sequence.IsWeaklyRegular.exists_notMem_of_perm`: a weakly regular sequence of a
  Noetherian ring contained in a prime `P` can be permuted in every localization inverting a
  suitable element outside `P`.

Adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/RingTheory/Ideal/Localization/RegularPair.lean
-/

public section

open Ideal

namespace RingTheory.Sequence

universe v

variable {R : Type*} [CommRing R]

/-- In a localization, the image of a sequence is weakly regular exactly when the colon
inclusions expressing weak regularity in `R` hold after extending the ideals. -/
theorem isWeaklyRegular_map_iff_forall_map_colon_le (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] (rs : List R) :
    IsWeaklyRegular S (rs.map (algebraMap R S)) ↔ ∀ (i : ℕ) (hi : i < rs.length),
      ((ofList (rs.take i)).colon (span {rs[i]} : Ideal R)).map (algebraMap R S) ≤
        (ofList (rs.take i)).map (algebraMap R S) := by
  simp only [isWeaklyRegular_iff, List.length_map, isSMulRegular_quotient_iff_mem_of_smul_mem,
    smul_eq_mul, Ideal.mul_top, List.getElem_map, ← List.map_take,
    ← Ideal.map_ofList, IsLocalization.map_colon_span_singleton_le_iff M S]

/-- A sequence of a Noetherian ring whose image is weakly regular in a localization `M⁻¹R` stays
weakly regular in every localization in which a suitable element of `M` becomes a unit. -/
theorem IsWeaklyRegular.exists_mem_of_isLocalization [IsNoetherianRing R] (M : Submonoid R)
    {S : Type*} [CommRing S] [Algebra R S] [IsLocalization M S] {rs : List R}
    (h : IsWeaklyRegular S (rs.map (algebraMap R S))) :
    ∃ r ∈ M, ∀ (N : Submonoid R) (T : Type v) [CommRing T] [Algebra R T] [IsLocalization N T],
      IsUnit (algebraMap R T r) → IsWeaklyRegular T (rs.map (algebraMap R T)) := by
  classical
  have h' := (isWeaklyRegular_map_iff_forall_map_colon_le M S rs).mp h
  have hspread (i : Fin rs.length) : ∃ r ∈ M, ∀ (T : Type v) [CommRing T] (f : R →+* T),
      IsUnit (f r) → ((ofList (rs.take i)).colon (span {rs[i]} : Ideal R)).map f ≤
        (ofList (rs.take i)).map f := by
    obtain ⟨r, hr, hle⟩ := exists_mem_map_le_of_map_le (M := M) (IsNoetherian.noetherian _) S
      (h' i i.isLt)
    exact ⟨r, hr, fun T _ f hu ↦ hle f hu⟩
  choose r hr hle using hspread
  refine ⟨∏ i, r i, prod_mem fun i _ ↦ hr i, fun N T _ _ _ hu ↦
    (isWeaklyRegular_map_iff_forall_map_colon_le N T rs).mpr fun i hi ↦ hle ⟨i, hi⟩ T _ ?_⟩
  exact isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) hu

/-- A weakly regular sequence of a Noetherian ring contained in a prime `P` can be permuted in
every localization in which a suitable element outside `P` becomes a unit. -/
theorem IsWeaklyRegular.exists_notMem_of_perm [IsNoetherianRing R] {rs rs' : List R}
    (h : IsWeaklyRegular R rs) (hperm : rs.Perm rs') (P : Ideal R) [P.IsPrime]
    (hP : ∀ r ∈ rs, r ∈ P) :
    ∃ r ∉ P, ∀ (N : Submonoid R) (T : Type v) [CommRing T] [Algebra R T] [IsLocalization N T],
      IsUnit (algebraMap R T r) → IsWeaklyRegular T (rs'.map (algebraMap R T)) := by
  let S := Localization.AtPrime P
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have hS := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal
    (h.of_isLocalization S P.primeCompl)
    (hperm.map (algebraMap R S)) fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S P r).mpr (hP r hr)
  exact hS.exists_mem_of_isLocalization P.primeCompl

end RingTheory.Sequence
