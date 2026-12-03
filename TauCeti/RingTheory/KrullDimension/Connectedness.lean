/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Basic

/-!
# The connectedness dimension of a ring

The *connectedness dimension* `c(R)` of a commutative ring `R` measures how much of `Spec R`
must be removed to disconnect it. It is the minimum of `dim R` and of the dimensions of the
intersections `X₁ ∩ X₂`, where `X₁` and `X₂` are the unions of the two sides of a partition of
the irreducible components of `Spec R` into two nonempty sets. The components are the closed sets
`V(P)` for the minimal primes `P` of `R`, so `X₁ ∩ X₂ = V(⋂ 𝒞₁ + ⋂ 𝒞₂)`, and every dimension is
that of a quotient ring.

When `R` has finitely many minimal primes, for instance when `R` is Noetherian, this is
Grothendieck's closed-disconnector description: `c(R)` is the least dimension of a closed subset
`Z = V(J)` of `Spec R` whose complement is not connected
(`TauCeti.ringConnectednessDim_eq_iInf`). As in Mathlib, a connected space is nonempty, so
`Z = Spec R` is always a candidate; it accounts for the term `dim R`, and is the only candidate
when `Spec R` is irreducible (`TauCeti.ringConnectednessDim_eq_ringKrullDim`). A partition of the
components gives the disconnector `X₁ ∩ X₂`, and conversely the components meeting either side of
a disconnection of `Spec R ∖ Z` give a partition with `X₁ ∩ X₂ ⊆ Z`.

For a local ring, `c(R) ≥ 1` says exactly that the punctured spectrum `Spec R ∖ {𝔪}` is connected
(`TauCeti.one_le_ringConnectednessDim_iff`). This is the form in which the connectedness
dimension enters the theorems of Hartshorne and Grothendieck, the latter bounding the
connectedness dimension of `A ⧸ I` below by `c(A) - ara(I) - 1` for a complete local ring `A`,
with `ara` the arithmetic rank (`Ideal.arithmeticRank`).

## Main definitions

* `TauCeti.ringConnectednessDim R`: the connectedness dimension of `R`, in `WithBot ℕ∞`.

## Main results

* `TauCeti.le_ringConnectednessDim_iff`: computation by partitions of the minimal primes.
* `TauCeti.ringConnectednessDim_eq_ringKrullDim`: with at most one minimal prime, `c(R) = dim R`.
* `TauCeti.ringConnectednessDim_le_of_not_isConnected` and `TauCeti.ringConnectednessDim_eq_iInf`:
  the closed-disconnector description.
* `TauCeti.one_le_ringConnectednessDim_iff`: for a local ring, `1 ≤ c(R)` if and only if the
  punctured spectrum is connected.

## References

* A. Grothendieck, *Cohomologie locale des faisceaux cohérents et théorèmes de Lefschetz locaux
  et globaux* (SGA 2), Exposé XIII, §2.
* M. P. Brodmann and R. Y. Sharp, *Local cohomology*, 2nd ed., Cambridge University Press (2013),
  Chapter 19.
* [Stacks Project, Section 52.14](https://stacks.math.columbia.edu/tag/0ECM), connectedness.
-/

public section

open PrimeSpectrum

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The **connectedness dimension** of `R`: the minimum of the Krull dimension of `R` and of the
dimensions of `R ⧸ (⋂ 𝒞 + ⋂ 𝒞ᶜ)`, over all partitions of the minimal primes of `R` into two
nonempty sets `𝒞` and `𝒞ᶜ`. Geometrically, `V(⋂ 𝒞 + ⋂ 𝒞ᶜ)` is the intersection of the unions of
the irreducible components of `Spec R` on the two sides. -/
noncomputable def ringConnectednessDim : WithBot ℕ∞ :=
  ringKrullDim R ⊓ ⨅ (C : Set (Ideal R)) (_ : C ⊆ minimalPrimes R) (_ : C.Nonempty)
    (_ : (minimalPrimes R \ C).Nonempty), ringKrullDim (R ⧸ (sInf C ⊔ sInf (minimalPrimes R \ C)))

variable {R}

/-- The connectedness dimension is at most the Krull dimension. -/
theorem ringConnectednessDim_le_ringKrullDim : ringConnectednessDim R ≤ ringKrullDim R :=
  inf_le_left

/-- Each partition of the minimal primes into two nonempty sets bounds the connectedness
dimension by the dimension of the intersection of the two unions of components. -/
theorem ringConnectednessDim_le_ringKrullDim_quotient {C : Set (Ideal R)}
    (hC : C ⊆ minimalPrimes R) (h₁ : C.Nonempty) (h₂ : (minimalPrimes R \ C).Nonempty) :
    ringConnectednessDim R ≤ ringKrullDim (R ⧸ (sInf C ⊔ sInf (minimalPrimes R \ C))) :=
  inf_le_right.trans (iInf₂_le_of_le C hC (iInf₂_le h₁ h₂))

/-- **Computation by component partitions.** A lower bound for the connectedness dimension is a
lower bound for the Krull dimension and for the dimension of the intersection of the two unions
of components of every partition of the minimal primes into two nonempty sets. -/
theorem le_ringConnectednessDim_iff {n : WithBot ℕ∞} :
    n ≤ ringConnectednessDim R ↔ n ≤ ringKrullDim R ∧ ∀ C ⊆ minimalPrimes R, C.Nonempty →
      (minimalPrimes R \ C).Nonempty →
        n ≤ ringKrullDim (R ⧸ (sInf C ⊔ sInf (minimalPrimes R \ C))) := by
  simp only [ringConnectednessDim, le_inf_iff, le_iInf_iff]

/-- **The irreducible value.** If `R` has at most one minimal prime, so that `Spec R` is
irreducible or empty, its connectedness dimension is its Krull dimension. -/
theorem ringConnectednessDim_eq_ringKrullDim (h : (minimalPrimes R).Subsingleton) :
    ringConnectednessDim R = ringKrullDim R :=
  le_antisymm ringConnectednessDim_le_ringKrullDim <| le_ringConnectednessDim_iff.mpr
    ⟨le_rfl, fun _ hC ⟨_, hP⟩ ⟨_, hQ, hQC⟩ ↦ absurd (h (hC hP) hQ ▸ hP) hQC⟩

/-- A domain has connectedness dimension equal to its Krull dimension. -/
@[simp]
theorem ringConnectednessDim_eq_ringKrullDim_of_isDomain [IsDomain R] :
    ringConnectednessDim R = ringKrullDim R := by
  refine ringConnectednessDim_eq_ringKrullDim ?_
  rw [IsDomain.minimalPrimes_eq_singleton_bot]
  exact Set.subsingleton_singleton

/-- A field has connectedness dimension zero. -/
theorem ringConnectednessDim_of_field (K : Type*) [Field K] : ringConnectednessDim K = 0 := by
  rw [ringConnectednessDim_eq_ringKrullDim_of_isDomain, ringKrullDim_eq_zero_of_field]

/-! ### The closed-disconnector description -/

/-- A point of `Spec R` lies on the union of finitely many components exactly when it lies on one
of them. -/
private theorem mem_zeroLocus_sInf_iff (hM : (minimalPrimes R).Finite) {C : Set (Ideal R)}
    (hC : C ⊆ minimalPrimes R) (x : PrimeSpectrum R) :
    x ∈ zeroLocus ((sInf C : Ideal R) : Set R) ↔ ∃ P ∈ C, P ≤ x.asIdeal := by
  rw [zeroLocus_sInf_of_finite (hM.subset hC), Set.mem_iUnion₂]
  simp only [mem_zeroLocus, SetLike.coe_subset_coe, exists_prop]

/-- The generic point of a component does not lie on the union of the components of a set of
minimal primes avoiding it. -/
private theorem notMem_zeroLocus_sInf (hM : (minimalPrimes R).Finite) {C : Set (Ideal R)}
    (hC : C ⊆ minimalPrimes R) {P : Ideal R} (hP : P ∈ minimalPrimes R) (hPC : P ∉ C) :
    (⟨P, hP.1.1⟩ : PrimeSpectrum R) ∉ zeroLocus ((sInf C : Ideal R) : Set R) := by
  rw [mem_zeroLocus_sInf_iff hM hC]
  rintro ⟨Q, hQ, hQP⟩
  exact hPC (le_antisymm (hP.2 (hC hQ).1 hQP) hQP ▸ hQ)

/-- Every point of `Spec R` lies on the union of the components on one side of a partition of
the minimal primes. -/
private theorem mem_zeroLocus_sInf_or (hM : (minimalPrimes R).Finite) {C : Set (Ideal R)}
    (hC : C ⊆ minimalPrimes R) (x : PrimeSpectrum R) :
    x ∈ zeroLocus ((sInf C : Ideal R) : Set R) ∨
      x ∈ zeroLocus ((sInf (minimalPrimes R \ C) : Ideal R) : Set R) := by
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) bot_le
  rw [mem_zeroLocus_sInf_iff hM hC, mem_zeroLocus_sInf_iff hM Set.sdiff_subset]
  by_cases hPC : P ∈ C
  · exact .inl ⟨P, hPC, hPx⟩
  · exact .inr ⟨P, ⟨hP, hPC⟩, hPx⟩

/-- **Closed disconnectors bound the connectedness dimension.** If `R` has finitely many minimal
primes and removing `V(J)` from `Spec R` leaves a space that is not connected (possibly empty),
then the connectedness dimension of `R` is at most the dimension of `V(J)`. -/
theorem ringConnectednessDim_le_of_not_isConnected (hM : (minimalPrimes R).Finite) {J : Ideal R}
    (hJ : ¬IsConnected (zeroLocus (J : Set R))ᶜ) :
    ringConnectednessDim R ≤ ringKrullDim (R ⧸ J) := by
  rw [IsConnected, not_and_or, Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff,
    zeroLocus_eq_univ_iff] at hJ
  obtain hJ | hJ := hJ
  · -- `V(J)` is all of `Spec R`, which has the dimension of `R`.
    exact ringConnectednessDim_le_ringKrullDim.trans
      ((ringKrullDim_quotient_nilradical R).symm.le.trans (ringKrullDim_le_of_surjective _
        (Ideal.Quotient.factor_surjective (SetLike.coe_subset_coe.mp hJ))))
  -- Split the minimal primes according to the side of the disconnection their generic points
  -- lie on, which is the side their components meet.
  simp only [IsPreconnected, not_forall, Set.not_nonempty_iff_eq_empty] at hJ
  obtain ⟨u, v, hu, hv, hcover, ⟨x, hxs, hxu⟩, ⟨y, hys, hyv⟩, huv⟩ := hJ
  have hs : IsOpen (zeroLocus (J : Set R))ᶜ := (isClosed_zeroLocus _).isOpen_compl
  set W := (zeroLocus (J : Set R))ᶜ ∩ u
  have hW : IsOpen W := hs.inter hu
  set C := asIdeal '' {z | z.asIdeal ∈ minimalPrimes R ∧ z ∈ W}
  have hC : C ⊆ minimalPrimes R := by rintro _ ⟨z, hz, rfl⟩; exact hz.1
  -- A point of `W` and the generic point of a component through it.
  have generic {z : PrimeSpectrum R} {U : Set (PrimeSpectrum R)} (hU : IsOpen U) (hz : z ∈ U) :
      ∃ w : PrimeSpectrum R, w.asIdeal ∈ minimalPrimes R ∧ w ≤ z ∧ w ∈ U := by
    obtain ⟨P, hP, hPz⟩ := Ideal.exists_minimalPrimes_le (J := z.asIdeal) bot_le
    exact ⟨⟨P, hP.1.1⟩, hP, hPz, ((le_iff_specializes _ _).mp hPz).mem_open hU hz⟩
  refine (ringConnectednessDim_le_ringKrullDim_quotient hC ?_ ?_).trans
    (ringKrullDim_quotient_le_of_le_radical ?_)
  · obtain ⟨w, hw, -, hwW⟩ := generic hW ⟨hxs, hxu⟩
    exact ⟨w.asIdeal, w, ⟨hw, hwW⟩, rfl⟩
  · obtain ⟨w, hw, -, hwW⟩ := generic (hs.inter hv) ⟨hys, hyv⟩
    refine ⟨w.asIdeal, hw, ?_⟩
    rintro ⟨w', ⟨-, hw'W⟩, hw'⟩
    rw [PrimeSpectrum.ext hw'] at hw'W
    exact (huv.subset ⟨hwW.1, hw'W.2, hwW.2⟩ : w ∈ (∅ : Set _))
  -- The two unions of components meet only inside `V(J)`.
  rw [← zeroLocus_subset_zeroLocus_iff, zeroLocus_sup]
  rintro z ⟨hzC, hzC'⟩
  by_contra hzs
  obtain ⟨P, ⟨p, ⟨-, hpW⟩, rfl⟩, hpz⟩ := (mem_zeroLocus_sInf_iff hM hC z).mp hzC
  obtain ⟨Q, ⟨hQ, hQC⟩, hQz⟩ := (mem_zeroLocus_sInf_iff hM Set.sdiff_subset z).mp hzC'
  obtain hzu | hzv := hcover hzs
  · let q : PrimeSpectrum R := ⟨Q, hQ.1.1⟩
    have hq : q ⤳ z := (le_iff_specializes q z).mp hQz
    exact hQC ⟨q, ⟨hQ, hq.mem_open hs hzs, hq.mem_open hu hzu⟩, rfl⟩
  · have hpv : p ∈ v := ((le_iff_specializes p z).mp hpz).mem_open hv hzv
    exact (huv.subset ⟨hpW.1, hpW.2, hpv⟩ : p ∈ (∅ : Set _))

/-- **The closed-disconnector description of the connectedness dimension.** If `R` has finitely
many minimal primes, its connectedness dimension is the least dimension of a closed subset
`V(J)` of `Spec R` whose complement is not connected; with Mathlib's convention that connected
spaces are nonempty, `V(J) = Spec R` is such a subset. -/
theorem ringConnectednessDim_eq_iInf (hM : (minimalPrimes R).Finite) :
    ringConnectednessDim R =
      ⨅ (J : Ideal R) (_ : ¬IsConnected (zeroLocus (J : Set R))ᶜ), ringKrullDim (R ⧸ J) := by
  refine le_antisymm (le_iInf₂ fun J hJ ↦ ringConnectednessDim_le_of_not_isConnected hM hJ) ?_
  refine le_ringConnectednessDim_iff.mpr ⟨?_, fun C hC ⟨P, hP⟩ ⟨Q, hQ⟩ ↦ iInf₂_le _ ?_⟩
  · -- Removing all of `Spec R` leaves the empty set.
    refine iInf₂_le_of_le ⊥ (by simp [IsConnected]) (ringKrullDim_quotient_le ⊥)
  -- The complements of the two unions of components disconnect the complement of their
  -- intersection.
  intro hconn
  have hPC' := notMem_zeroLocus_sInf hM Set.sdiff_subset (hC hP) fun h ↦ h.2 hP
  have hQC := notMem_zeroLocus_sInf hM hC hQ.1 hQ.2
  obtain ⟨z, -, hzu, hzv⟩ := hconn.isPreconnected
    (zeroLocus ((sInf (minimalPrimes R \ C) : Ideal R) : Set R))ᶜ
    (zeroLocus ((sInf C : Ideal R) : Set R))ᶜ (isClosed_zeroLocus _).isOpen_compl
    (isClosed_zeroLocus _).isOpen_compl
    (by rw [zeroLocus_sup, Set.compl_inter, Set.union_comm])
    ⟨_, by rw [zeroLocus_sup]; exact fun h ↦ hPC' h.2, hPC'⟩
    ⟨_, by rw [zeroLocus_sup]; exact fun h ↦ hQC h.1, hQC⟩
  exact (mem_zeroLocus_sInf_or hM hC z).elim hzv hzu

/-- **Connectedness of the punctured spectrum.** A local ring with finitely many minimal primes
has connectedness dimension at least one exactly when its punctured spectrum `Spec R ∖ {𝔪}` is
connected, in particular nonempty. -/
theorem one_le_ringConnectednessDim_iff [IsLocalRing R] (hM : (minimalPrimes R).Finite) :
    1 ≤ ringConnectednessDim R ↔
      IsConnected ({IsLocalRing.closedPoint R}ᶜ : Set (PrimeSpectrum R)) := by
  have hm : zeroLocus (IsLocalRing.maximalIdeal R : Set R) = {IsLocalRing.closedPoint R} := by
    ext x
    rw [mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff]
    refine ⟨fun h ↦ PrimeSpectrum.ext ?_, fun h ↦ h ▸ le_rfl⟩
    exact ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le x.isPrime.ne_top h).symm
  have hdim : ringKrullDim (R ⧸ IsLocalRing.maximalIdeal R) = 0 :=
    ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)
  rw [ringConnectednessDim_eq_iInf hM, le_iInf₂_iff]
  refine ⟨fun h ↦ by_contra fun hc ↦ ?_, fun hc J hJ ↦ by_contra fun hlt ↦ hJ ?_⟩
  · have := h _ (hm ▸ hc)
    rw [hdim] at this
    exact absurd this (by decide)
  -- A closed subset of dimension zero lies in the closed point, so its complement contains the
  -- punctured spectrum and lies in its closure.
  rw [not_le] at hlt
  have hJm : ∀ x ∈ zeroLocus (J : Set R), x = IsLocalRing.closedPoint R := by
    intro x hx
    refine PrimeSpectrum.ext (by_contra fun hne ↦ hlt.not_ge ?_)
    have hlt' : x.asIdeal < IsLocalRing.maximalIdeal R :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal x.isPrime.ne_top) hne
    have := (ringKrullDim_quotient_add_one_le_of_lt hlt').trans
      (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
        ((mem_zeroLocus _ _).mp hx)))
    rwa [hdim, zero_add] at this
  refine hc.subset_closure (fun x hx hxJ ↦ hx (hJm x hxJ)) fun x _ ↦ ?_
  by_cases hx : x = IsLocalRing.closedPoint R
  · obtain ⟨y, hy⟩ := hc.nonempty
    exact hx ▸ closure_mono (Set.singleton_subset_iff.mpr hy)
      (specializes_iff_mem_closure.mp (IsLocalRing.specializes_closedPoint y))
  · exact subset_closure hx

end TauCeti
