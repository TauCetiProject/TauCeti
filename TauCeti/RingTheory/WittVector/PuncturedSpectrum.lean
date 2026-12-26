/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.WittVector.LocalRing
import TauCeti.RingTheory.LocalProperties.ProjectiveOverDomain
import TauCeti.RingTheory.Localization.AtPrime.DiscreteValuationRing

/-!
# Finitely generated modules over Witt vectors on the punctured spectrum

Let `R` be a perfect domain of characteristic `p`. A nonzero Witt vector `x ∈ 𝕎 R` has a first
nonzero coordinate, say of index `n`, and then `x = p ^ n y` with `y₀ ≠ 0`. The Witt vectors `y`
with `y₀ ≠ 0` are those outside the prime ideal `(p)`, so they become units in the localization of
`𝕎 R` at `(p)`, which is therefore a discrete valuation ring with uniformizer `p`. The ring `𝕎 R`
itself is usually not Noetherian. A finitely generated `𝕎 R`-module without `p`-torsion becomes
finite free at `(p)`.

Suppose now that `R` is local of Krull dimension at most one, for instance a perfect valuation ring
of rank at most one, such as `O_C♭`. The primes of `𝕎 R` other than the closed point are then `(p)`
and those not containing `p` (`WittVector.eq_span_p_or_eq_maximalIdeal`). Let `M` be a finitely
generated `𝕎 R`-module without `p`-torsion such that `M[1/p]` is projective. Then the localizations
of `M` at all primes other than the closed point are free. Moreover `M` restricts to a vector bundle
on the punctured spectrum, that is, `M_f` is finite projective for every `f` in the maximal ideal,
for instance for `f = p` and for `f = [ϖ]` with `ϖ` a nonunit of `R`; the opens `D(p)` and `D([ϖ])`
cover the punctured spectrum if `ϖ ≠ 0`.

The last assertion is stronger than pointwise freeness, and `M` is not assumed to be finitely
presented. It holds because `𝕎 R` is a domain: a basis of `M` at `(p)` consists, up to scaling, of
elements of `M` that are linearly independent over `𝕎 R`, and these generate `M` after inverting a
single `s ∉ (p)`. Hence `M_s` is free, and the punctured spectrum is covered by `D(p)` and `D(s)`.
See `Module.Finite.projective_localizedModule_away_iff`.

The module `M` itself need not be projective: the ideal `(p, [ϖ])` satisfies the hypotheses.

## Main results

* `WittVector.finiteMultiplicity_p_iff`: a Witt vector over a ring of characteristic `p` is
  divisible by only finitely many powers of `p` iff it is nonzero.
* `WittVector.isDiscreteValuationRing_of_atPrime_span_p`,
  `WittVector.irreducible_algebraMap_p_of_atPrime_span_p`: the localization of `𝕎 R` at `(p)` is a
  discrete valuation ring with uniformizer `p`.
* `WittVector.free_localizedModule_span_p`: a finitely generated module without `p`-torsion is free
  at `(p)`.
* `WittVector.projective_away_p_iff_compl_closedPoint_subset_freeLocus`: for a finitely generated
  module `M` without `p`-torsion, `M[1/p]` is projective iff `M_P` is free for all primes `P` other
  than the closed point.
* `WittVector.projective_localizedModule_away_of_mem_maximalIdeal`: under these conditions `M_f` is
  projective for every `f` in the maximal ideal.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemma 4.10 and Remark 4.11.
-/

public section

open IsLocalRing

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

local notation "𝕎" => WittVector p

/-- In characteristic `p`, a Witt vector is divisible by only finitely many powers of `p` exactly
when it is nonzero: the first `n` coordinates of `p ^ n y` vanish. -/
theorem finiteMultiplicity_p_iff {x : 𝕎 R} : FiniteMultiplicity (p : 𝕎 R) x ↔ x ≠ 0 := by
  refine ⟨FiniteMultiplicity.ne_zero, fun hx ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, x.coeff n ≠ 0 := by
    by_contra! h
    exact hx (WittVector.ext fun n ↦ (h n).trans (zero_coeff p R n).symm)
  refine ⟨n, fun ⟨y, hy⟩ ↦ hn ?_⟩
  rw [hy, mul_comm, mul_pow_charP_coeff_zero _ n.lt_succ_self]

variable [PerfectRing R p] [IsDomain R]

section AtPrime

variable (S : Type*) [CommRing S] [Algebra (WittVector p R) S]
  [IsLocalization.AtPrime S (Ideal.span {(p : WittVector p R)})]


/-- Over a perfect domain `R` of characteristic `p`, a Witt vector becomes a unit in the
localization of `𝕎 R` at `(p)` exactly when its zeroth coordinate is nonzero. For instance the
Teichmüller representatives of all nonzero elements of `R` become units. -/
theorem isUnit_algebraMap_atPrime_span_p_iff {x : 𝕎 R} :
    IsUnit (algebraMap (𝕎 R) S x) ↔ x.coeff 0 ≠ 0 :=
  (IsLocalization.AtPrime.isUnit_to_map_iff S (Ideal.span {(p : 𝕎 R)}) x).trans
    (mem_span_p_iff_coeff_zero_eq_zero x).not

/-- The prime `p` is nonzero in the localization of `𝕎 R` at `(p)`. -/
private theorem algebraMap_p_ne_zero : algebraMap (𝕎 R) S p ≠ 0 :=
  (map_ne_zero_iff _ (IsLocalization.injective S
    (Ideal.span {(p : 𝕎 R)}).primeCompl_le_nonZeroDivisors)).mpr (p_ne_zero p R)

/-- The prime `p` is irreducible in the localization of `𝕎 R` at `(p)`. -/
theorem irreducible_algebraMap_p_of_atPrime_span_p : Irreducible (algebraMap (𝕎 R) S p) :=
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S
    (Ideal.span {(p : 𝕎 R)}).primeCompl_le_nonZeroDivisors
  IsLocalization.AtPrime.irreducible_algebraMap_of_span_singleton S (algebraMap_p_ne_zero S)

/-- **The Witt vectors at `(p)`.** For a perfect domain `R` of characteristic `p`, the localization
of `𝕎 R` at the prime ideal `(p)` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_atPrime_span_p (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [CharP R p] [PerfectRing R p] [IsDomain R] (S : Type*) [CommRing S] [IsDomain S]
    [Algebra (WittVector p R) S]
    [IsLocalization.AtPrime S (Ideal.span {(p : WittVector p R)})] : IsDiscreteValuationRing S :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_span_singleton S
    (algebraMap_p_ne_zero (p := p) (R := R) S)
    fun _ ↦ finiteMultiplicity_p_iff.mpr

variable (p R) in
/-- For a perfect domain `R` of characteristic `p`, the localization of `𝕎 R` at the prime ideal
`(p)` is a discrete valuation ring. -/
instance isDiscreteValuationRing_localization_span_p :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {(p : 𝕎 R)})) :=
  isDiscreteValuationRing_of_atPrime_span_p p R _

end AtPrime

variable {M : Type*} [AddCommGroup M] [Module (WittVector p R) M]
  [Module.Finite (WittVector p R) M]

/-- Over a perfect domain `R` of characteristic `p`, a finitely generated `𝕎 R`-module without
`p`-torsion becomes free after localization at `(p)`. -/
theorem free_localizedModule_span_p (hM : IsSMulRegular M (p : 𝕎 R)) :
    Module.Free (Localization.AtPrime (Ideal.span {(p : 𝕎 R)}))
      (LocalizedModule (Ideal.span {(p : 𝕎 R)}).primeCompl M) :=
  IsLocalizedModule.free_of_isSMulRegular_of_span_singleton _ (LocalizedModule.mkLinearMap _ M)
    (fun _ ↦ finiteMultiplicity_p_iff.mpr) hM

variable [IsLocalRing R] [Ring.KrullDimLE 1 R]

/-- **Freeness on the punctured spectrum.** Let `R` be a perfect local domain of characteristic `p`
and Krull dimension at most one, and let `M` be a finitely generated `𝕎 R`-module without
`p`-torsion. Then `M[1/p]` is projective if and only if the localization of `M` at every prime
other than the closed point is free. -/
theorem projective_away_p_iff_compl_closedPoint_subset_freeLocus
    (hM : IsSMulRegular M (p : 𝕎 R)) :
    Module.Projective (Localization.Away (p : 𝕎 R)) (LocalizedModule.Away (p : 𝕎 R) M) ↔
      {closedPoint (𝕎 R)}ᶜ ⊆ Module.freeLocus (𝕎 R) M := by
  rw [Module.Finite.projective_localizedModule_away_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ h ?_⟩
  · by_cases hpx : (p : 𝕎 R) ∈ x.asIdeal
    · obtain hP | hP := eq_span_p_or_eq_maximalIdeal hpx
      · obtain rfl : x = ⟨Ideal.span {(p : 𝕎 R)}, isPrime_span_p p R⟩ := PrimeSpectrum.ext hP
        exact free_localizedModule_span_p hM
      · exact absurd (PrimeSpectrum.ext hP) hx
    · exact h hpx
  · rintro rfl
    exact hx (natCast_mem_maximalIdeal p R)

/-- **Vector bundles on the punctured spectrum.** Let `R` be a perfect local domain of
characteristic `p` and Krull dimension at most one, for instance `O_C♭`, and let `M` be a finitely
generated `𝕎 R`-module without `p`-torsion such that `M[1/p]` is projective. Then `M_f` is
projective for every `f` in the maximal ideal of `𝕎 R`: the sheaf attached to `M` restricts to a
vector bundle on the complement of the closed point. -/
theorem projective_localizedModule_away_of_mem_maximalIdeal (hM : IsSMulRegular M (p : 𝕎 R))
    [Module.Projective (Localization.Away (p : 𝕎 R)) (LocalizedModule.Away (p : 𝕎 R) M)]
    {f : 𝕎 R} (hf : f ∈ maximalIdeal (𝕎 R)) :
    Module.Projective (Localization.Away f) (LocalizedModule.Away f M) := by
  refine Module.Finite.projective_localizedModule_away_iff.mpr fun x hx ↦
    (projective_away_p_iff_compl_closedPoint_subset_freeLocus hM).mp inferInstance ?_
  rintro rfl
  exact hx hf

end WittVector

end
