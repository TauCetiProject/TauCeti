/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.KrullDimension.Localization
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Basic
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# The connectedness dimension of a ring

The *connectedness dimension* `c(R)` of a commutative ring `R` measures how much of `Spec R`
must be removed to disconnect it. It is the minimum of `dim R` and of the dimensions of the
intersections `X₁ ∩ X₂`, where `X₁` and `X₂` are the closures of the unions of the two sides of a
partition of the irreducible components of `Spec R` into two nonempty sets. The components are the
closed sets `V(P)` for the minimal primes `P` of `R`, so `X₁ ∩ X₂ = V(⋂ 𝒞₁ + ⋂ 𝒞₂)`, and every
dimension is that of a quotient ring. When `R` has finitely many minimal primes these unions are
already closed.

When `R` has finitely many minimal primes, for instance when `R` is Noetherian, this is
Grothendieck's closed-disconnector description: `c(R)` is the least dimension of a closed subset
`Z = V(J)` of `Spec R` whose complement is not connected
(`TauCeti.ringConnectednessDim_eq_iInf`). As in Mathlib, a connected space is nonempty, so
`Z = Spec R` is always a candidate; it accounts for the term `dim R`, and is the only candidate
when `Spec R` is irreducible (`TauCeti.ringConnectednessDim_eq_ringKrullDim`). A partition of the
components gives the disconnector `X₁ ∩ X₂`, and conversely the components meeting either side of
a disconnection of `Spec R ∖ Z` give a partition with `X₁ ∩ X₂ ⊆ Z`.

For a local ring with finitely many minimal primes (for instance a Noetherian local ring),
`c(R) ≥ 1` says exactly that the punctured spectrum `Spec R ∖ {𝔪}` is connected
(`TauCeti.one_le_ringConnectednessDim_iff`). This is the form in which the connectedness
dimension enters the theorems of Hartshorne and Grothendieck, the latter bounding the
connectedness dimension of `A ⧸ I` below by `c(A) - ara(I) - 1` for a complete local ring `A`,
with `ara` the arithmetic rank (`Ideal.arithmeticRank`). Every local ring has `c(R) ≥ 0`
(`TauCeti.ringConnectednessDim_nonneg`).

The connectedness dimension can be bounded below by localizing. At a prime `p` containing the
ideal `J = ⋂ 𝒞₁ + ⋂ 𝒞₂` of a partition, the minimal primes of `R_p` over the two sides form a
partition of the minimal primes of `R_p` into two nonempty sets, so `c(R_p) ≤ dim (R_p ⧸ J R_p)`
(`TauCeti.ringConnectednessDim_le_ringKrullDim_quotient_map`). For a Noetherian ring with
`c(R) ≥ 1`, for instance a Noetherian local ring with connected punctured spectrum, this gives an
induction on the dimension: if `c(R_p) ≥ n` at every prime `p` with `dim (R ⧸ p) = 1`, then
`c(R) ≥ n + 1` (`TauCeti.add_one_le_ringConnectednessDim`), since `V(J)` contains such a prime and
a maximal ideal above it lengthens every chain of primes of `R_p` containing `J`. This is the
induction by which Skinner and Wiles deduce from the connectedness of punctured spectra that the
components of `Spec (A ⧸ (f₁, …, f_r))`, for a Cohen–Macaulay local ring `A` of dimension `d`,
meet in dimension `d - r - 1`.

In a Noetherian ring a lower bound `c(R) ≥ n` with `n` finite is witnessed by components: for every
partition of the minimal primes into two nonempty sets, some component on each side meet in an
irreducible closed subset of dimension exactly `n`
(`TauCeti.exists_sup_le_and_ringKrullDim_quotient_eq`).

## Main definitions

* `TauCeti.ringConnectednessDim R`: the connectedness dimension of `R`, in `WithBot ℕ∞`.

## Main results

* `TauCeti.le_ringConnectednessDim_iff`: computation by partitions of the minimal primes.
* `TauCeti.ringConnectednessDim_eq_ringKrullDim`: with at most one minimal prime, `c(R) = dim R`.
* `TauCeti.ringConnectednessDim_le_of_not_isConnected` and `TauCeti.ringConnectednessDim_eq_iInf`:
  the closed-disconnector description.
* `TauCeti.one_le_ringConnectednessDim_iff`: for a local ring with finitely many minimal primes,
  `1 ≤ c(R)` if and only if the punctured spectrum is connected.
* `TauCeti.ringConnectednessDim_nonneg`: a local ring has `0 ≤ c(R)`.
* `TauCeti.ringConnectednessDim_le_ringKrullDim_quotient_map`: `c(R_p) ≤ dim (R_p ⧸ J R_p)` for
  every prime `p ⊇ J = ⋂ C + ⋂ Cᶜ`, that is every point of the intersection `V(J)` of the two
  unions of components of a partition `C`, `Cᶜ` of the minimal primes.
* `TauCeti.add_one_le_ringConnectednessDim`: the localization step `c(R) ≥ n + 1` for a
  Noetherian ring with `c(R) ≥ 1` and `c(R_p) ≥ n` at the primes `p` with `dim (R ⧸ p) = 1`.
* `TauCeti.exists_sup_le_and_ringKrullDim_quotient_eq`: the component form of `c(R) ≥ n`.

## References

* A. Grothendieck, *Cohomologie locale des faisceaux cohérents et théorèmes de Lefschetz locaux
  et globaux* (SGA 2), Exposé XIII, §2.
* M. P. Brodmann and R. Y. Sharp, *Local cohomology*, 2nd ed., Cambridge University Press (2013),
  Chapter 19.
* [Stacks Project, Section 52.14](https://stacks.math.columbia.edu/tag/0ECM), connectedness.
* C. Skinner and A. Wiles, *Residually reducible representations and modular forms*,
  Publ. Math. IHÉS 89 (1999), Appendix A, proof of Corollary A.2, for the localization step.
-/

public section

open PrimeSpectrum

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The **connectedness dimension** of `R`: the minimum of the Krull dimension of `R` and of the
dimensions of `R ⧸ (⋂ 𝒞 + ⋂ 𝒞ᶜ)`, over all partitions of the minimal primes of `R` into two
nonempty sets `𝒞` and `𝒞ᶜ`. Geometrically, `V(⋂ 𝒞 + ⋂ 𝒞ᶜ)` is the intersection of the closures
of the unions of the irreducible components of `Spec R` on the two sides; when `R` has finitely
many minimal primes, these unions are already closed. -/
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
theorem ringConnectednessDim_eq_zero_of_field (K : Type*) [Field K] :
    ringConnectednessDim K = 0 := by
  rw [ringConnectednessDim_eq_ringKrullDim_of_isDomain, ringKrullDim_eq_zero_of_field]

/-! ### The closed-disconnector description -/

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
  rw [isPreconnected_iff_subset_of_disjoint] at hJ
  simp only [not_forall, not_or] at hJ
  obtain ⟨u, v, hu, hv, hcover, huv, hsu, hsv⟩ := hJ
  obtain ⟨x, hxs, hxv⟩ := Set.not_subset.mp hsv
  obtain ⟨y, hys, hyu⟩ := Set.not_subset.mp hsu
  have hxu : x ∈ u := (hcover hxs).resolve_right hxv
  have hyv : y ∈ v := (hcover hys).resolve_left hyu
  have hs : IsOpen (zeroLocus (J : Set R))ᶜ := (isClosed_zeroLocus _).isOpen_compl
  set W := (zeroLocus (J : Set R))ᶜ ∩ u
  have hW : IsOpen W := hs.inter hu
  -- The two sides of the disconnection do not meet.
  have hWv : ∀ w ∈ W, w ∉ v := fun w hw hwv ↦
    Set.eq_empty_iff_forall_notMem.mp huv w ⟨hw.1, hw.2, hwv⟩
  set C := asIdeal '' {z | z.asIdeal ∈ minimalPrimes R ∧ z ∈ W}
  have hC : C ⊆ minimalPrimes R := by rintro _ ⟨z, hz, rfl⟩; exact hz.1
  refine (ringConnectednessDim_le_ringKrullDim_quotient hC ?_ ?_).trans
    (ringKrullDim_quotient_le_of_le_radical ?_)
  · obtain ⟨w, hw, -, hwW⟩ := exists_mem_minimalPrimes_le_of_isOpen hW ⟨hxs, hxu⟩
    exact ⟨w.asIdeal, w, ⟨hw, hwW⟩, rfl⟩
  · obtain ⟨w, hw, -, hwW⟩ := exists_mem_minimalPrimes_le_of_isOpen (hs.inter hv) ⟨hys, hyv⟩
    refine ⟨w.asIdeal, hw, ?_⟩
    rintro ⟨w', ⟨-, hw'W⟩, hw'⟩
    rw [PrimeSpectrum.ext hw'] at hw'W
    exact hWv w hw'W hwW.2
  -- The two unions of components meet only inside `V(J)`.
  rw [← zeroLocus_subset_zeroLocus_iff, zeroLocus_sup]
  rintro z ⟨hzC, hzC'⟩
  by_contra hzs
  obtain ⟨P, ⟨p, ⟨-, hpW⟩, rfl⟩, hpz⟩ := (mem_zeroLocus_sInf_iff_of_finite (hM.subset hC) z).mp hzC
  obtain ⟨Q, ⟨hQ, hQC⟩, hQz⟩ :=
    (mem_zeroLocus_sInf_iff_of_finite (hM.subset Set.sdiff_subset) z).mp hzC'
  obtain hzu | hzv := hcover hzs
  · let q : PrimeSpectrum R := ⟨Q, hQ.1.1⟩
    have hq : q ⤳ z := (le_iff_specializes q z).mp hQz
    exact hQC ⟨q, ⟨hQ, hq.mem_open hs hzs, hq.mem_open hu hzu⟩, rfl⟩
  · have hpv : p ∈ v := ((le_iff_specializes p z).mp hpz).mem_open hv hzv
    exact hWv p hpW hpv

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
  have hPC' := notMem_zeroLocus_sInf_of_finite (hM.subset Set.sdiff_subset)
    (fun _ h ↦ h.1.1.1) (hC hP) fun h ↦ h.2 hP
  have hQC := notMem_zeroLocus_sInf_of_finite (hM.subset hC) (fun _ h ↦ (hC h).1.1) hQ.1 hQ.2
  obtain ⟨z, -, hzu, hzv⟩ := hconn.isPreconnected
    (zeroLocus ((sInf (minimalPrimes R \ C) : Ideal R) : Set R))ᶜ
    (zeroLocus ((sInf C : Ideal R) : Set R))ᶜ (isClosed_zeroLocus _).isOpen_compl
    (isClosed_zeroLocus _).isOpen_compl
    (by rw [zeroLocus_sup, Set.compl_inter, Set.union_comm])
    ⟨_, by rw [zeroLocus_sup]; exact fun h ↦ hPC' h.2, hPC'⟩
    ⟨_, by rw [zeroLocus_sup]; exact fun h ↦ hQC h.1, hQC⟩
  exact (mem_zeroLocus_sInf_or C z).elim hzv hzu

/-- **Connectedness of the punctured spectrum.** A local ring with finitely many minimal primes
has connectedness dimension at least one exactly when its punctured spectrum `Spec R ∖ {𝔪}` is
connected, in particular nonempty. -/
theorem one_le_ringConnectednessDim_iff [IsLocalRing R] (hM : (minimalPrimes R).Finite) :
    1 ≤ ringConnectednessDim R ↔
      IsConnected ({IsLocalRing.closedPoint R}ᶜ : Set (PrimeSpectrum R)) := by
  have hm : zeroLocus (IsLocalRing.maximalIdeal R : Set R) = {IsLocalRing.closedPoint R} :=
    zeroLocus_eq_singleton (IsLocalRing.maximalIdeal R)
  have hdim : ringKrullDim (R ⧸ IsLocalRing.maximalIdeal R) = 0 :=
    ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)
  rw [ringConnectednessDim_eq_iInf hM, le_iInf₂_iff]
  refine ⟨fun h ↦ by_contra fun hc ↦ ?_, fun hc J hJ ↦ by_contra fun hlt ↦ hJ ?_⟩
  · have := h _ (hm ▸ hc)
    rw [hdim] at this
    exact absurd this (by norm_num)
  -- A closed subset of dimension zero lies in the closed point, so its complement contains the
  -- punctured spectrum and lies in its closure.
  have hJm := zeroLocus_subset_singleton_closedPoint_of_ringKrullDim_quotient_lt_one
    (not_le.mp hlt)
  refine hc.subset_closure (fun x hx hxJ ↦ hx (hJm hxJ)) fun x _ ↦ ?_
  by_cases hx : x = IsLocalRing.closedPoint R
  · obtain ⟨y, hy⟩ := hc.nonempty
    exact hx ▸ closure_mono (Set.singleton_subset_iff.mpr hy)
      (specializes_iff_mem_closure.mp (IsLocalRing.specializes_closedPoint y))
  · exact subset_closure hx

/-! ### Localization and components meeting in a given dimension -/

/-- A local ring has nonnegative connectedness dimension: both sides of a partition of its minimal
primes lie in the maximal ideal, so the two unions of components meet at the closed point. -/
theorem ringConnectednessDim_nonneg [IsLocalRing R] : 0 ≤ ringConnectednessDim R := by
  refine le_ringConnectednessDim_iff.mpr ⟨ringKrullDim_nonneg_of_nontrivial,
    fun C hC ⟨P, hP⟩ ⟨Q, hQ⟩ ↦ ?_⟩
  have hJ : sInf C ⊔ sInf (minimalPrimes R \ C) ≤ IsLocalRing.maximalIdeal R :=
    sup_le ((sInf_le hP).trans (IsLocalRing.le_maximalIdeal (hC hP).1.1.ne_top))
      ((sInf_le hQ).trans (IsLocalRing.le_maximalIdeal hQ.1.1.1.ne_top))
  have := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hJ)
  exact ringKrullDim_nonneg_of_nontrivial

/-- **Localizing a partition of the components.** Suppose `R` has finitely many minimal primes,
let `C` be a set of minimal primes and `J = ⋂ C + ⋂ Cᶜ`, where `Cᶜ` is the set of minimal primes
outside `C`, so that `V(J)` is the intersection of the two unions of components. Let `p` be a prime
containing `J`. Then the connectedness dimension of the localization `S = R_p` is at most the
dimension of `S ⧸ J S`. -/
theorem ringConnectednessDim_le_ringKrullDim_quotient_map (hM : (minimalPrimes R).Finite)
    {C : Set (Ideal R)} (hC : C ⊆ minimalPrimes R) (p : Ideal R) [p.IsPrime]
    (hp : sInf C ⊔ sInf (minimalPrimes R \ C) ≤ p) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S p] :
    ringConnectednessDim S ≤
      ringKrullDim (S ⧸ (sInf C ⊔ sInf (minimalPrimes R \ C)).map (algebraMap R S)) := by
  -- The minimal primes of `S` lying over `C` and those lying over `Cᶜ` partition the minimal
  -- primes of `S` into two nonempty sets. The minimal primes of `S` are the primes lying over
  -- minimal primes of `R`.
  have hS : minimalPrimes S = Ideal.comap (algebraMap R S) ⁻¹' minimalPrimes R := by
    simpa only [Ideal.map_bot] using
      IsLocalization.minimalPrimes_map p.primeCompl S (⊥ : Ideal R)
  -- For a set `D` of minimal primes of `R` with `⋂ D ⊆ p`, some minimal prime of `S` lies over a
  -- member of `D`, and those that do contain `(⋂ D) S`.
  have key (D : Set (Ideal R)) (hD : D ⊆ minimalPrimes R) (hDp : sInf D ≤ p) :
      {Q ∈ minimalPrimes S | Q.comap (algebraMap R S) ∈ D}.Nonempty ∧
        (sInf D).map (algebraMap R S) ≤
          sInf {Q ∈ minimalPrimes S | Q.comap (algebraMap R S) ∈ D} := by
    refine ⟨?_, le_sInf fun Q hQ ↦ Ideal.map_le_iff_le_comap.mpr (sInf_le hQ.2)⟩
    obtain ⟨P, hPD, hPp⟩ := (mem_zeroLocus_sInf_iff_of_finite (hM.subset hD) ⟨p, inferInstance⟩).mp
      ((mem_zeroLocus _ _).mpr (SetLike.coe_subset_coe.mpr hDp))
    have hdisj : Disjoint (p.primeCompl : Set R) P :=
      Set.disjoint_left.mpr fun _ hx hxP ↦ hx (hPp hxP)
    have hunder : (P.map (algebraMap R S)).comap (algebraMap R S) = P :=
      IsLocalization.under_map_of_isPrime_disjoint p.primeCompl S (hD hPD).1.1 hdisj
    refine ⟨P.map (algebraMap R S), ?_, by rw [hunder]; exact hPD⟩
    rw [hS, Set.mem_preimage, hunder]
    exact hD hPD
  obtain ⟨h₁, hle₁⟩ := key C hC (le_sup_left.trans hp)
  obtain ⟨h₂, hle₂⟩ := key (minimalPrimes R \ C) Set.sdiff_subset (le_sup_right.trans hp)
  have hcompl : minimalPrimes S \ {Q ∈ minimalPrimes S | Q.comap (algebraMap R S) ∈ C} =
      {Q ∈ minimalPrimes S | Q.comap (algebraMap R S) ∈ minimalPrimes R \ C} := by
    ext Q
    have hQ := Set.ext_iff.mp hS Q
    simp only [Set.mem_preimage] at hQ
    simp only [Set.mem_sdiff, Set.mem_sep_iff]
    tauto
  refine (ringConnectednessDim_le_ringKrullDim_quotient (Set.sep_subset _ _) h₁ (hcompl ▸ h₂)).trans
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective ?_))
  rw [Ideal.map_sup, hcompl]
  exact sup_le_sup hle₁ hle₂

/-- **The localization step.** Let `R` be a Noetherian ring with `1 ≤ c(R)`; for a local ring this
says that the punctured spectrum is connected (`TauCeti.one_le_ringConnectednessDim_iff`). If the
localization of `R` at every prime `p` with `dim (R ⧸ p) = 1` has connectedness dimension at least
`n`, then `c(R) ≥ n + 1`.

This is the inductive step in the proof that the components of `Spec (A ⧸ (f₁, …, f_r))` meet
in dimension `d - r - 1` for a Cohen–Macaulay local ring `A` of dimension `d`. -/
theorem add_one_le_ringConnectednessDim [IsNoetherianRing R] {n : WithBot ℕ∞}
    (h₁ : 1 ≤ ringConnectednessDim R)
    (h : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (R ⧸ p) = 1 →
      n ≤ ringConnectednessDim (Localization.AtPrime p)) :
    n + 1 ≤ ringConnectednessDim R := by
  have hM := minimalPrimes.finite_of_isNoetherianRing R
  rw [le_ringConnectednessDim_iff] at h₁ ⊢
  refine ⟨?_, fun C hC hC₁ hC₂ ↦ ?_⟩
  · -- A prime `p` with `dim (R ⧸ p) = 1` has height at least `n`, so `dim R ≥ n + 1`.
    obtain ⟨p, -, hp⟩ := PrimeSpectrum.exists_le_and_ringKrullDim_quotient_eq (n := 1)
      (I := ⊥) (by rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]; exact_mod_cast h₁.1)
    calc n + 1 ≤ ringKrullDim (Localization.AtPrime p.asIdeal) + 1 :=
          add_le_add ((h p.asIdeal hp).trans ringConnectednessDim_le_ringKrullDim) le_rfl
      _ = p.asIdeal.height + ringKrullDim (R ⧸ p.asIdeal) := by
          rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal, hp, Nat.cast_one]
      _ ≤ ringKrullDim R := p.asIdeal.height_add_ringKrullDim_quotient_le
  · -- The two sides of the partition meet in a closed subset `V(J)` of positive dimension, which
    -- contains a prime `p` with `dim (R ⧸ p) = 1`. The partition localizes to a nontrivial
    -- partition at `p`, and since `p` is not maximal, a maximal ideal above `p` lengthens every
    -- chain of primes of `R_p` containing `J`.
    set J := sInf C ⊔ sInf (minimalPrimes R \ C)
    obtain ⟨p, hJp, hp⟩ := PrimeSpectrum.exists_le_and_ringKrullDim_quotient_eq (n := 1)
      (I := J) (by exact_mod_cast h₁.2 C hC hC₁ hC₂)
    have hpm : ¬p.asIdeal.IsMaximal := fun hpm ↦ by
      rw [ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hpm)] at hp
      exact absurd hp (by norm_num)
    calc n + 1 ≤ ringKrullDim (Localization.AtPrime p.asIdeal ⧸
            J.map (algebraMap R (Localization.AtPrime p.asIdeal))) + 1 :=
          add_le_add ((h p.asIdeal hp).trans
            (ringConnectednessDim_le_ringKrullDim_quotient_map hM hC p.asIdeal hJp _)) le_rfl
      _ ≤ ringKrullDim (R ⧸ J) := by
          -- No maximal ideal lies in `p`, so each meets the complement of `p`.
          refine ringKrullDim_quotient_map_algebraMap_add_one_le p.asIdeal.primeCompl J
            fun P hP _ hdisj ↦ hpm ?_
          have hPp : P ≤ p.asIdeal := fun x hxP ↦ by_contra fun hxp ↦
            Set.disjoint_left.mp hdisj hxp hxP
          exact hP.eq_of_le p.isPrime.ne_top hPp ▸ hP

/-- **Components meeting in a given dimension.** If a Noetherian ring `R` has connectedness
dimension at least `n`, then for every partition of its minimal primes into two nonempty sets `C`
and `Cᶜ` there are `P ∈ C`, `P' ∈ Cᶜ` and a prime `Q ⊇ P + P'` with `dim (R ⧸ Q) = n`: the
irreducible components `V(P)` and `V(P')` meet in an irreducible closed subset of dimension
exactly `n`. -/
theorem exists_sup_le_and_ringKrullDim_quotient_eq [IsNoetherianRing R] {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ ringConnectednessDim R) {C : Set (Ideal R)}
    (hC : C ⊆ minimalPrimes R) (h₁ : C.Nonempty) (h₂ : (minimalPrimes R \ C).Nonempty) :
    ∃ P ∈ C, ∃ P' ∈ minimalPrimes R \ C, ∃ Q : PrimeSpectrum R,
      P ⊔ P' ≤ Q.asIdeal ∧ ringKrullDim (R ⧸ Q.asIdeal) = n := by
  have hM := minimalPrimes.finite_of_isNoetherianRing R
  obtain ⟨Q, hJQ, hQ⟩ := PrimeSpectrum.exists_le_and_ringKrullDim_quotient_eq
    (h.trans (ringConnectednessDim_le_ringKrullDim_quotient hC h₁ h₂))
  obtain ⟨P, hPC, hPQ⟩ := (mem_zeroLocus_sInf_iff_of_finite (hM.subset hC) Q).mp
    ((mem_zeroLocus _ _).mpr (SetLike.coe_subset_coe.mpr (le_sup_left.trans hJQ)))
  obtain ⟨P', hP'C, hP'Q⟩ := (mem_zeroLocus_sInf_iff_of_finite (hM.subset Set.sdiff_subset) Q).mp
    ((mem_zeroLocus _ _).mpr (SetLike.coe_subset_coe.mpr (le_sup_right.trans hJQ)))
  exact ⟨P, hPC, P', hP'C, Q, sup_le hPQ hP'Q, hQ⟩

end TauCeti
