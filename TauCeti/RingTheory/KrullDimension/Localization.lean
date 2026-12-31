/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Order.KrullDimension
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Localization.AtPrime.Quotient

/-!
# Krull dimension of a localization

The primes of a localization at `M` correspond to the primes of the base ring disjoint from
`M`, with the same heights (`IsLocalization.height_under`). Thus the dimension of the localization
is bounded by `d` exactly when the heights of these primes are
(`TauCeti.ringKrullDim_localization_le_iff_height_le`). In particular a localization of a ring of
dimension at most `n` has dimension at most `n` (`TauCeti.krullDimLE_of_isLocalization`).

Localizing a quotient `A ⧸ I` at a prime `q ⊇ I` yields `S ⧸ I S` for any localization `S` of `A`
at `q`, so `dim (S ⧸ I S) = ht (q ⧸ I)`
(`TauCeti.ringKrullDim_quotient_map_eq_height_map_quotientMk`). More generally, localizing a
quotient `A ⧸ I` at any submonoid `M` gives `S ⧸ I S`, whose primes are among those of `A ⧸ I`
(`TauCeti.strictMono_comap_quotientMap_algebraMap`), so its dimension is at most that of `A ⧸ I`
(`TauCeti.ringKrullDim_quotient_map_algebraMap_le`). If moreover every maximal ideal of `A`
containing `I` meets `M`, no prime of `S ⧸ I S` pulls back to a maximal ideal, so every chain of
primes of `S ⧸ I S` pulls back to one that a maximal ideal lengthens, and the dimension drops by at
least one (`TauCeti.ringKrullDim_quotient_map_algebraMap_add_one_le`). For a finitely generated
`ℤ`-algebra and `M` the nonzero integers, this says that the generic fibre has smaller dimension.

Only the components of `V(I)` that survive in the localization matter for the dimension of
`S ⧸ I S`: it is at most `n` as soon as `dim (S ⧸ q S) ≤ n` for the minimal primes `q` of `I`
disjoint from `M` (`Submonoid.ringKrullDim_quotient_map_algebraMap_le_of_forall_minimalPrimes`).
-/

public section

namespace TauCeti

/-- A localization of `A` at `M` has Krull dimension at most `d` if and only if every prime of `A`
disjoint from `M` has height at most `d`. -/
theorem ringKrullDim_localization_le_iff_height_le {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (d : WithBot ℕ∞) :
    ringKrullDim S ≤ d ↔
      ∀ p : Ideal A, p.IsPrime → Disjoint (M : Set A) p → (Ideal.height p : WithBot ℕ∞) ≤ d := by
  rw [ringKrullDim_le_iff_height_le]
  refine ⟨fun h p hp hdisj ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [← IsLocalization.height_map_of_disjoint (S := S) M p hdisj]
    exact h (IsLocalization.isPrime_of_isPrime_disjoint M S p hp hdisj)
  · rw [← IsLocalization.height_under M p]
    exact h (p.under A) inferInstance
      ((IsLocalization.isPrime_iff_isPrime_disjoint M S p).mp hp).2

/-- The localizations of a ring of Krull dimension at most `n` have Krull dimension at most `n`. -/
theorem krullDimLE_of_isLocalization {A : Type*} (S : Type*) [CommRing A] [CommRing S] [Algebra A S]
    (M : Submonoid A) [IsLocalization M S] (n : ℕ) [Ring.KrullDimLE n A] : Ring.KrullDimLE n S :=
  Ring.krullDimLE_iff.mpr <| (ringKrullDim_localization_le_iff_height_le M n).mpr fun _ hp _ ↦
    (Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top).trans (Ring.krullDimLE_iff.mp inferInstance)

instance krullDimLE_localization {A : Type*} [CommRing A] (M : Submonoid A) (n : ℕ)
    [Ring.KrullDimLE n A] : Ring.KrullDimLE n (Localization M) :=
  krullDimLE_of_isLocalization _ M n

/-- For a localization `S` of `A` at a prime `q` and an ideal `I ≤ q`, the Krull dimension of
`S ⧸ I S` is the height of the image of `q` in `A ⧸ I`. -/
theorem ringKrullDim_quotient_map_eq_height_map_quotientMk {A : Type*} (S : Type*)
    [CommRing A] [CommRing S] [Algebra A S] {I q : Ideal A} [q.IsPrime]
    [IsLocalization.AtPrime S q] (hIq : I ≤ q) :
    ringKrullDim (S ⧸ I.map (algebraMap A S)) = (q.map (Ideal.Quotient.mk I)).height := by
  have : (q.map (Ideal.Quotient.mk I)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIq
  have : (q.map (Ideal.Quotient.mk I)).LiesOver q := ⟨(Ideal.comap_map_mk hIq).symm⟩
  have := IsLocalization.AtPrime.quotient S I q (q.map (Ideal.Quotient.mk I))
  exact IsLocalization.AtPrime.ringKrullDim_eq_height (q.map (Ideal.Quotient.mk I)) _

/-- **Pulling back primes along a localized quotient.** For a localization `S` of `A` and an ideal
`I` of `A`, pulling back primes along `A ⧸ I → S ⧸ I S` is strictly monotone: it is monotone, and
injective because primes of a localization and of a quotient are determined by their preimages. -/
theorem strictMono_comap_quotientMap_algebraMap {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (I : Ideal A) :
    StrictMono (PrimeSpectrum.comap
      (Ideal.quotientMap (I.map (algebraMap A S)) (algebraMap A S) Ideal.le_comap_map)) := by
  set g := Ideal.quotientMap (I.map (algebraMap A S)) (algebraMap A S) Ideal.le_comap_map
  -- `g` composed with the quotient map of `A` is the quotient map of `S` composed with `A → S`
  have hg : g.comp (Ideal.Quotient.mk I) =
      (Ideal.Quotient.mk (I.map (algebraMap A S))).comp (algebraMap A S) :=
    Ideal.quotientMap_comp_mk Ideal.le_comap_map
  refine Monotone.strictMono_of_injective (fun P Q h ↦ Ideal.comap_mono h) fun P Q h ↦ ?_
  have h' := congrArg (PrimeSpectrum.comap (Ideal.Quotient.mk I)) h
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hg,
    PrimeSpectrum.comap_comp_apply, PrimeSpectrum.comap_comp_apply] at h'
  exact PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    (PrimeSpectrum.localization_comap_injective S M h')

/-- **Localizing a quotient does not raise its dimension.** For a localization `S` of `A` and an
ideal `I` of `A`, the Krull dimension of `S ⧸ I S` is at most that of `A ⧸ I`: the primes of
`S ⧸ I S` pull back injectively, and monotonically, to primes of `A ⧸ I`. -/
theorem ringKrullDim_quotient_map_algebraMap_le {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (I : Ideal A) :
    ringKrullDim (S ⧸ I.map (algebraMap A S)) ≤ ringKrullDim (A ⧸ I) :=
  Order.krullDim_le_of_strictMono _ (strictMono_comap_quotientMap_algebraMap M I)

/-- **Localizing a quotient away from its maximal ideals lowers its dimension.** Let `S` be a
localization of `A` at `M` and `I` an ideal of `A` such that every maximal ideal of `A`
containing `I` meets `M`. Then `dim (S ⧸ I S) + 1 ≤ dim (A ⧸ I)`. -/
theorem ringKrullDim_quotient_map_algebraMap_add_one_le {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (I : Ideal A)
    (hM : ∀ P : Ideal A, P.IsMaximal → I ≤ P → ¬Disjoint (M : Set A) P) :
    ringKrullDim (S ⧸ I.map (algebraMap A S)) + 1 ≤ ringKrullDim (A ⧸ I) := by
  refine Order.krullDim_add_one_le_of_strictMono _
    (strictMono_comap_quotientMap_algebraMap M I) fun Q hQ ↦ ?_
  set g := Ideal.quotientMap (I.map (algebraMap A S)) (algebraMap A S) Ideal.le_comap_map
  rw [PrimeSpectrum.isMax_iff] at hQ
  -- The preimage `P` of `Q` in `A` is maximal and contains `I`, but meets `M` in no element,
  -- since elements of `M` become units in `S`.
  set P := ((PrimeSpectrum.comap g Q).asIdeal).comap (Ideal.Quotient.mk I)
  have hP : P.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  refine hM P hP (fun x hx ↦ ?_) (Set.disjoint_left.mpr fun m hm hmP ↦ Q.isPrime.ne_top ?_)
  · simp [P, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  · have hmQ : Ideal.Quotient.mk _ (algebraMap A S m) ∈ Q.asIdeal := by
      simpa [P, g, Ideal.quotientMap_mk] using hmP
    exact Ideal.eq_top_of_isUnit_mem _ hmQ
      ((IsLocalization.map_units S (⟨m, hm⟩ : M)).map (Ideal.Quotient.mk _))

/-- **The dimension of a localized quotient is bounded by its components.** Let `S` be a
localization of `A` at `M` and `I` an ideal of `A`. If `dim (S ⧸ q S) ≤ n` for every minimal prime
`q` of `I` disjoint from `M`, then `dim (S ⧸ I S) ≤ n`. By
`TauCeti.ringKrullDim_quotient_map_algebraMap_le`, it is enough that `dim (A ⧸ q) ≤ n`. -/
theorem _root_.Submonoid.ringKrullDim_quotient_map_algebraMap_le_of_forall_minimalPrimes
    {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
    {I : Ideal A} {n : WithBot ℕ∞}
    (hI : ∀ q ∈ I.minimalPrimes, Disjoint (M : Set A) q →
      ringKrullDim (S ⧸ q.map (algebraMap A S)) ≤ n) :
    ringKrullDim (S ⧸ I.map (algebraMap A S)) ≤ n := by
  -- bound the length of each chain of primes of `S ⧸ I S`
  refine iSup_le fun l ↦ ?_
  obtain ⟨𝔮, hI𝔮, h𝔮⟩ := PrimeSpectrum.exists_le_and_le_ringKrullDim_quotient
    (I := I.map (algebraMap A S)) (Order.LTSeries.length_le_krullDim l)
  -- `𝔮` contains a minimal prime `q` of `I S`, which lies over a minimal prime of `I`
  obtain ⟨q, hq, hq𝔮⟩ := Ideal.exists_minimalPrimes_le hI𝔮
  have h := hI _ ((IsLocalization.minimalPrimes_map M S I).subset hq)
    ((IsLocalization.isPrime_iff_isPrime_disjoint M S q).mp hq.isPrime).2
  rw [IsLocalization.map_under M S] at h
  exact (h𝔮.trans (ringKrullDim_quotient_le_of_le_radical (hq𝔮.trans Ideal.le_radical))).trans h

end TauCeti
