/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Pullback of locally constant functions on prime spectra and idempotent lifting

For a ring homomorphism `f : R →+* S` between commutative rings, idempotents correspond to clopen
subsets of the prime spectrum (`PrimeSpectrum.isClopen_iff`). We characterize when pullback along
`PrimeSpectrum.comap f` is surjective on clopen subsets and on locally constant functions:

* `TauCeti.surjOn_isIdempotentElem_of_dvd_partition`: a divisibility-partition condition
  (`∀ a b, ∃ e, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a`) implies idempotent lifting.
* `PrimeSpectrum.exists_isClopen_preimage_comap_iff`: every clopen of `Spec S` is a preimage of a
  clopen of `Spec R` iff `f` maps the idempotents of `R` onto those of `S`.
* `PrimeSpectrum.surjective_locallyConstant_comap_of_surjOn_isIdempotentElem` and
  `PrimeSpectrum.surjective_locallyConstant_comap_iff`: idempotent lifting implies surjectivity of
  `LocallyConstant.comap` along `Spec f` for any nonempty target `α`, and is equivalent to it for
  nontrivial `α`.
* `PrimeSpectrum.surjective_locallyConstant_comap_of_dvd_partition`: the divisibility-partition
  consequence for locally constant functions.

## Provenance

Adapted and generalized from `New.Variety.comapAddMonoidHom_surjective_of_isComparableRing` in
`src/Lib/PadicComparison/Descent/TestCategory.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

/-- If a ring homomorphism `f : R →+* S` satisfies that any `a, b : S` admit an idempotent `e : R`
with `a ∣ f e * b` and `b ∣ (1 - f e) * a`, then every idempotent of `S` is the image of an
idempotent of `R`. -/
theorem surjOn_isIdempotentElem_of_dvd_partition {R S : Type*} [Semiring R] [CommRing S]
    (f : R →+* S)
    (h : ∀ a b : S, ∃ e : R, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a) :
    Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} := by
  intro y (hy : IsIdempotentElem y)
  obtain ⟨e, he, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h y (1 - y)
  have hy_mul : y * (1 - y) = 0 := by
    linear_combination -hy.eq
  have hfe_mul : f e * (1 - y) = 0 := by
    calc f e * (1 - y) = f e * (1 - y) * (1 - y) := by linear_combination f e * hy_mul
      _ = y * (1 - y) * u := by linear_combination (1 - y) * hu
      _ = 0 := by rw [hy_mul, zero_mul]
  have hmul_y : (1 - f e) * y = 0 := by
    calc (1 - f e) * y = (1 - f e) * y * y := by linear_combination -(1 - f e) * hy.eq
      _ = y * (1 - y) * v := by linear_combination y * hv
      _ = 0 := by rw [hy_mul, zero_mul]
  exact ⟨e, he, by linear_combination hfe_mul - hmul_y⟩

end TauCeti

namespace PrimeSpectrum

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Every clopen subset of `PrimeSpectrum S` is the preimage under `PrimeSpectrum.comap f` of a
clopen subset of `PrimeSpectrum R` if and only if `f` maps the idempotents of `R` onto the
idempotents of `S`. -/
theorem exists_isClopen_preimage_comap_iff :
    (∀ U : Set (PrimeSpectrum S), IsClopen U →
        ∃ V : Set (PrimeSpectrum R), IsClopen V ∧ comap f ⁻¹' V = U) ↔
      Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} := by
  refine ⟨fun h y hy ↦ ?_, fun hf U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVU⟩ := h (basicOpen y) (isClopen_iff.mpr ⟨y, hy, rfl⟩)
    obtain ⟨e, he, rfl⟩ := isClopen_iff.mp hV
    refine ⟨e, he, basicOpen_injOn_isIdempotentElem (he.map f) hy ?_⟩
    exact TopologicalSpace.Opens.ext ((congrArg SetLike.coe (comap_basicOpen f e)).symm.trans hVU)
  · obtain ⟨y, hy, rfl⟩ := isClopen_iff.mp hU
    obtain ⟨e, he, hfe⟩ := hf hy
    refine ⟨basicOpen e, isClopen_iff.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [← hfe]
    exact congrArg SetLike.coe (comap_basicOpen f e)

/-- If `f : R →+* S` lifts idempotents, then pullback along `PrimeSpectrum.comap f` is surjective
on locally constant functions valued in any nonempty type `α`. -/
theorem surjective_locallyConstant_comap_of_surjOn_isIdempotentElem {α : Type*} [Nonempty α]
    (hf : Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e}) :
    Function.Surjective
      (LocallyConstant.comap (⟨comap f, continuous_comap f⟩ :
          C(PrimeSpectrum S, PrimeSpectrum R)) :
        LocallyConstant (PrimeSpectrum R) α → LocallyConstant (PrimeSpectrum S) α) := by
  classical
  let φ : C(PrimeSpectrum S, PrimeSpectrum R) := ⟨comap f, continuous_comap f⟩
  have hclopen := (exists_isClopen_preimage_comap_iff f).mpr hf
  have hlift : ∀ (s : Finset α) (g : LocallyConstant (PrimeSpectrum S) α),
      (∀ q, g q ∈ s) → ∃ h : LocallyConstant (PrimeSpectrum R) α, h.comap φ = g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g hg
      exact ⟨LocallyConstant.const _ (Classical.arbitrary α),
        LocallyConstant.ext fun q ↦ (Finset.notMem_empty _ (hg q)).elim⟩
    | @insert a s ha ih =>
      intro g hg
      rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · refine ⟨LocallyConstant.const _ a, LocallyConstant.ext fun q ↦ ?_⟩
        exact (Finset.mem_singleton.mp (hg q)).symm
      · have hU : IsClopen (g ⁻¹' {a}) := g.isLocallyConstant.isClopen_fiber a
        let g' : LocallyConstant (PrimeSpectrum S) α := g.map fun x ↦ if x = a then b else x
        obtain ⟨h', hh'⟩ := ih g' fun q ↦ by
          by_cases hq : g q = a
          · simpa [g', hq] using hb
          · simpa [g', hq] using (Finset.mem_insert.mp (hg q)).resolve_left hq
        obtain ⟨V, hV, hVU⟩ := hclopen (g ⁻¹' {a}) hU
        refine ⟨⟨fun p ↦ if p ∈ V then a else h' p,
            (IsLocallyConstant.iff_exists_open _).mpr fun p ↦
              if hp : p ∈ V then
                ⟨V, hV.isOpen, hp, fun r hr ↦ by rw [ite_eq_left hp, ite_eq_left hr]⟩
              else ⟨Vᶜ ∩ h' ⁻¹' {h' p},
                hV.isClosed.isOpen_compl.inter (h'.isLocallyConstant.isOpen_fiber _),
                ⟨hp, rfl⟩,
                fun r hr ↦ by rw [ite_eq_right hp, ite_eq_right hr.left]; exact hr.right⟩⟩,
          LocallyConstant.ext fun q ↦ ?_⟩
        have hmem_iff : comap f q ∈ V ↔ g q = a := Set.ext_iff.mp hVU q
        by_cases hq : g q = a
        · simp [LocallyConstant.coe_comap, φ, hmem_iff.mpr hq, hq]
        · simpa [LocallyConstant.coe_comap, φ, mt hmem_iff.mp hq, g', hq] using
            DFunLike.congr_fun hh' q
  intro g
  exact hlift g.isLocallyConstant.range_finite.toFinset g
    fun q ↦ g.isLocallyConstant.range_finite.mem_toFinset.mpr ⟨q, rfl⟩

/-- For any nontrivial type `α`, pullback of `α`-valued locally constant functions along
`PrimeSpectrum.comap f` is surjective if and only if `f` maps the idempotents of `R` onto the
idempotents of `S`. -/
theorem surjective_locallyConstant_comap_iff {α : Type*} [Nontrivial α] :
    Function.Surjective
      (LocallyConstant.comap (⟨comap f, continuous_comap f⟩ :
          C(PrimeSpectrum S, PrimeSpectrum R)) :
        LocallyConstant (PrimeSpectrum R) α → LocallyConstant (PrimeSpectrum S) α) ↔
      Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} := by
  classical
  refine ⟨fun hsurj ↦ (exists_isClopen_preimage_comap_iff f).mp fun U hU ↦ ?_,
    surjective_locallyConstant_comap_of_surjOn_isIdempotentElem f⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let g : LocallyConstant (PrimeSpectrum S) α :=
    ⟨fun q ↦ if q ∈ U then a else b,
      (IsLocallyConstant.iff_exists_open _).mpr fun q ↦
        if hq : q ∈ U then
          ⟨U, hU.isOpen, hq, fun r hr ↦ by rw [ite_eq_left hq, ite_eq_left hr]⟩
        else
          ⟨Uᶜ, hU.isClosed.isOpen_compl, hq, fun r hr ↦ by rw [ite_eq_right hq, ite_eq_right hr]⟩⟩
  obtain ⟨h, hh⟩ := hsurj g
  refine ⟨h ⁻¹' {a}, h.isLocallyConstant.isClopen_fiber a, ?_⟩
  ext q
  have hq := DFunLike.congr_fun hh q
  by_cases hqU : q ∈ U
  · simpa [LocallyConstant.coe_comap, g, hqU] using hq
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hqU, iff_false]
    exact fun hha ↦ hab (hha.symm.trans (by simpa [LocallyConstant.coe_comap, g, hqU] using hq))

/-- If any two elements `a, b : S` admit an idempotent `e : R` with `a ∣ f e * b` and
`b ∣ (1 - f e) * a`, then pullback along `PrimeSpectrum.comap f` is surjective on locally constant
functions valued in any nonempty type `α`. -/
theorem surjective_locallyConstant_comap_of_dvd_partition {α : Type*} [Nonempty α]
    (h : ∀ a b : S, ∃ e : R, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a) :
    Function.Surjective
      (LocallyConstant.comap (⟨comap f, continuous_comap f⟩ :
          C(PrimeSpectrum S, PrimeSpectrum R)) :
        LocallyConstant (PrimeSpectrum R) α → LocallyConstant (PrimeSpectrum S) α) :=
  surjective_locallyConstant_comap_of_surjOn_isIdempotentElem f
    (TauCeti.surjOn_isIdempotentElem_of_dvd_partition f h)

end PrimeSpectrum
