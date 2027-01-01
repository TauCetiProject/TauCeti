/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Completion
public import TauCeti.RingTheory.MvPolynomial.SamuelJet.HilbertSamuel
public import TauCeti.Topology.NoetherianSpace.Lexicographic
import TauCeti.RingTheory.MvPowerSeries.HilbertSamuel
import TauCeti.RingTheory.LocalRing.ResidueField.Etale
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Order.SuccPred.ENat

/-!
# Hilbert–Samuel semicontinuity on a smooth affine chart

At maximal ideals of a finite-type étale coordinate algebra over a characteristic-zero field,
each degreewise Hilbert–Samuel upper locus is induced by a determinantal closed set.
The function has closed pointwise and lexicographic upper loci and finite image.

The determinantal argument follows Bierstone–Milman, *Canonical desingularization in
characteristic zero by blowing up the maximum strata of a local invariant*, §§3 and 7.
-/

public section

open Ideal MvPolynomial IsLocalRing

namespace Ideal

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- At maximal ideals of a finite-type étale coordinate algebra over a characteristic-zero
field, the cumulative Samuel jet ideal is equivalent to the comparisons of local
Hilbert–Samuel functions up to the indicated degree. -/
theorem etaleSamuelJetIdeal_mkₐ_le_iff_localQuotientHilbertSamuel_le {σ : Type*} [Finite σ]
    (I : Ideal A) (z : σ → A) (hz : (aeval (R := k) z).toRingHom.FormallyEtale)
    (p q : Ideal A) [p.IsMaximal] [q.IsMaximal] (n : ℕ) :
    let := Ideal.Quotient.field p
    I.etaleSamuelJetIdeal z hz (Ideal.Quotient.mkₐ k p) n ≤ q ↔ ∀ j ≤ n,
      (I.map (algebraMap A (Localization.AtPrime p))).localQuotientHilbertSamuel j ≤
        (I.map (algebraMap A (Localization.AtPrime q))).localQuotientHilbertSamuel j := by
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Field (A ⧸ q) := Ideal.Quotient.field q
  let : Algebra.FormallyEtale k (A ⧸ p) := formallyEtale_quotient_of_isMaximal p
  let : Algebra.FormallyEtale k (A ⧸ q) := formallyEtale_quotient_of_isMaximal q
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact etaleSamuelJetIdeal_le_ker_iff_localQuotientHilbertSamuel_le I z hz p q
    (Ideal.Quotient.mkₐ k p) (Ideal.Quotient.mkₐ k q)
    (Ideal.Quotient.mkₐ_surjective k p) (Ideal.Quotient.mkₐ_surjective k q)
    (Ideal.Quotient.mkₐ_ker k p) (Ideal.Quotient.mkₐ_ker k q) n

end Ideal

namespace PrimeSpectrum

variable {σ k A : Type*} [hσ : Finite σ] [Field k] [hchar : CharZero k] [CommRing A] [Algebra k A]
  [hft : Algebra.FiniteType k A]
  (I : Ideal A) (z : σ → A) (hz : (aeval (R := k) z).toRingHom.FormallyEtale)

local notation "𝒫" => {p : PrimeSpectrum A // p.asIdeal.IsMaximal}

include hσ hchar hft z hz

/-- A degreewise Hilbert–Samuel upper locus is the trace of the zero locus of the
corresponding minors when the threshold is at most the number of jet monomials. -/
theorem setOf_le_localQuotientHilbertSamuel_atPrime_eq_preimage_zeroLocus (n b : ℕ)
    (hb : b ≤ Nat.card {d : σ →₀ ℕ // d.degree ≤ n}) :
    {p : 𝒫 | (b : ℕ∞) ≤
      (I.map (algebraMap A (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel n} =
      Subtype.val ⁻¹' zeroLocus ((I.etaleSamuelMinors z hz n
        (Nat.card {d : σ →₀ ℕ // d.degree ≤ n} - b + 1)) : Set A) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let N := Nat.card {d : σ →₀ ℕ // d.degree ≤ n}
  let J := I.etaleSamuelMinors z hz n (N - b + 1)
  ext p
  let P := p.val.asIdeal
  let : P.IsMaximal := p.property
  let : Field (A ⧸ P) := Ideal.Quotient.field P
  let : Algebra.FormallyEtale k (A ⧸ P) := Ideal.formallyEtale_quotient_of_isMaximal P
  let f := Ideal.Quotient.mkₐ k P
  have hker : RingHom.ker f.toRingHom = P := Ideal.Quotient.mkₐ_ker k P
  have hzero : (p : PrimeSpectrum A) ∈ zeroLocus (J : Set A) ↔
      J ≤ RingHom.ker f.toRingHom := by
    rw [hker]
    -- Membership in the zero locus is containment of the minors in the prime.
    rfl
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  -- Use the named minors ideal for the common jet-monomial cutoff.
  change _ ↔ (p : PrimeSpectrum A) ∈ zeroLocus (J : Set A)
  rw [hzero, localQuotientHilbertSamuel_map_atPrime_eq_finrank_etaleTaylor I z hz P f
    (Ideal.Quotient.mkₐ_surjective k P) hker n, Nat.cast_le]
  have hcut := etaleSamuelMinors_le_ker_iff_finrank_lt (IsNoetherian.noetherian I) z hz f n
    (N - b + 1)
  rw [show J ≤ RingHom.ker f.toRingHom ↔ _ from hcut]
  have hsum := finrank_quotient_add_finrank_etaleJetImage I z hz f n
  omega

/-- A degreewise Hilbert–Samuel upper locus is closed in the subspace of maximal ideals. -/
theorem isClosed_le_localQuotientHilbertSamuel_atPrime_natCast (n b : ℕ) :
    IsClosed {p : 𝒫 | (b : ℕ∞) ≤
      (I.map (algebraMap A
        (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel n} := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  classical
  let N := Nat.card {d : σ →₀ ℕ // d.degree ≤ n}
  have hsize (p : 𝒫) :
      ∃ r : ℕ, (I.map (algebraMap A
        (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel
          n = (r : ℕ∞) ∧ r ≤ N := by
    let P := p.val.asIdeal
    let : P.IsMaximal := p.property
    let : Field (A ⧸ P) := Ideal.Quotient.field P
    let : Algebra.FormallyEtale k (A ⧸ P) := Ideal.formallyEtale_quotient_of_isMaximal P
    let f := Ideal.Quotient.mkₐ k P
    refine ⟨_, localQuotientHilbertSamuel_map_atPrime_eq_finrank_etaleTaylor I z hz P f
      (Ideal.Quotient.mkₐ_surjective k P) (Ideal.Quotient.mkₐ_ker k P) n, ?_⟩
    exact Nat.le.intro (finrank_quotient_add_finrank_etaleJetImage I z hz f n)
  by_cases hb : b ≤ N
  · rw [setOf_le_localQuotientHilbertSamuel_atPrime_eq_preimage_zeroLocus I z hz n b hb]
    exact (PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtypeVal
  · have hset : {p : 𝒫 | (b : ℕ∞) ≤
        (I.map (algebraMap A (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel n} =
        ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      obtain ⟨r, hr, hN⟩ := hsize p
      have hp' : (b : ℕ∞) ≤
          (I.map (algebraMap A (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel
            n := hp
      rw [hr, Nat.cast_le] at hp'
      exact hb (hp'.trans hN)
    rw [hset]
    exact isClosed_empty

/-- A degreewise Hilbert–Samuel upper locus is closed for any threshold in the extended naturals. -/
theorem isClosed_le_localQuotientHilbertSamuel_atPrime (n : ℕ) (b : ℕ∞) :
    IsClosed {p : 𝒫 | b ≤
      (I.map (algebraMap A
        (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel n} := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  by_cases hb : b = ⊤
  · have hset : {p : 𝒫 | b ≤
        (I.map (algebraMap A (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel n} =
        ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      exact (Ideal.localQuotientHilbertSamuel_ne_top _ n) (top_le_iff.mp (hb ▸ hp))
    rw [hset]
    exact isClosed_empty
  · rw [← ENat.natCast_toNat hb]
    exact isClosed_le_localQuotientHilbertSamuel_atPrime_natCast I z hz n b.toNat

/-- The full pointwise upper locus on a closed-point affine chart is closed. -/
theorem isClosed_le_localQuotientHilbertSamuel_atPrime_pointwise (b : ℕ → ℕ∞) :
    IsClosed {p : 𝒫 | b ≤
      (I.map (algebraMap A (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel} := by
  rw [show {p : 𝒫 | b ≤ (I.map (algebraMap A
      (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel} =
    ⋂ n : ℕ, {p : 𝒫 | b n ≤ (I.map (algebraMap A
      (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel n} by
        ext p
        simp [Pi.le_def]]
  exact isClosed_iInter fun n ↦ isClosed_le_localQuotientHilbertSamuel_atPrime I z hz n (b n)

/-- The full lexicographic upper locus on a closed-point affine chart is closed. -/
theorem isClosed_le_toLex_localQuotientHilbertSamuel_atPrime (b : ℕ → ℕ∞) :
    IsClosed {p : 𝒫 | toLex b ≤ toLex
      (I.map (algebraMap A (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel} := by
  refine TauCeti.isClosed_le_toLex_of_isClosed_le_of_isClosed_lt _ b
    (fun n ↦ isClosed_le_localQuotientHilbertSamuel_atPrime I z hz n (b n)) (fun n ↦ ?_)
  by_cases hc : b n = ⊤
  · simp [hc]
  · simpa only [ENat.add_one_le_iff hc] using
      isClosed_le_localQuotientHilbertSamuel_atPrime I z hz n (b n + 1)


/-- On an affine étale coordinate chart, only finitely many Hilbert–Samuel functions are
attained at closed points. -/
theorem finite_range_localQuotientHilbertSamuel_atPrime :
    (Set.range fun p : 𝒫 ↦
      (I.map (algebraMap A
        (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel).Finite := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let R (p : 𝒫) := Localization.AtPrime p.val.asIdeal
  let K (p : 𝒫) := IsLocalRing.ResidueField (R p)
  let e (p : 𝒫) :
      AdicCompletion (maximalIdeal (R p)) (R p) ≃+* MvPowerSeries σ (K p) := by
    let : p.val.asIdeal.IsMaximal := p.property
    let : Algebra.FormallyEtale k (K p) :=
      Ideal.formallyEtale_residueField_atPrime_of_isMaximal p.val.asIdeal
    exact atPrimeEtaleTaylorCompletionEquiv p.val.asIdeal z hz
  let J (p : 𝒫) : Ideal (MvPowerSeries σ (K p)) :=
    ((I.map (algebraMap A (R p))).map (algebraMap (R p) (AdicCompletion _ _))).map (e p).toRingHom
  have hJ (p : 𝒫) : (J p).localQuotientHilbertSamuel =
      (I.map (algebraMap A (R p))).localQuotientHilbertSamuel := by
    funext j
    dsimp only [J]
    rw [localQuotientHilbertSamuel_map_ringEquiv,
      localQuotientHilbertSamuel_map_algebraMap_adicCompletion]
  let H (p : 𝒫) := (I.map (algebraMap A (R p))).localQuotientHilbertSamuel
  have hwf : (Set.range fun p : 𝒫 ↦ toLex (H p)).IsWF := by
    have h := MvPowerSeries.isWF_range_toLex_localQuotientHilbertSamuel_family K J
    exact h.mono (Set.range_subset_iff.mpr fun p ↦ ⟨p, congrArg toLex (hJ p)⟩)
  let : TopologicalSpace.NoetherianSpace (PrimeSpectrum A) := inferInstance
  let : TopologicalSpace.NoetherianSpace 𝒫 :=
    TopologicalSpace.NoetherianSpace.set {p : PrimeSpectrum A | p.asIdeal.IsMaximal}
  have hfin := TauCeti.finite_range_of_isWF_range_of_isClosed_preimage_Ici
    (fun p ↦ toLex (H p)) hwf (fun b _ ↦
      isClosed_le_toLex_localQuotientHilbertSamuel_atPrime I z hz (ofLex b))
  exact (hfin.image ofLex).subset (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)

open scoped Topology in
/-- Near each closed point of the chart, the Hilbert–Samuel function is pointwise bounded by
its value at that point. -/
theorem eventually_localQuotientHilbertSamuel_atPrime_le (a : 𝒫) :
    ∀ᶠ p in 𝓝 a,
      (I.map (algebraMap A (Localization.AtPrime p.val.asIdeal))).localQuotientHilbertSamuel ≤
        (I.map (algebraMap A (Localization.AtPrime a.val.asIdeal))).localQuotientHilbertSamuel :=
  TauCeti.eventually_le_of_finite_range_of_isClosed_preimage_Ici _
    (finite_range_localQuotientHilbertSamuel_atPrime I z hz)
    (fun b _ ↦ isClosed_le_localQuotientHilbertSamuel_atPrime_pointwise I z hz b) a

end PrimeSpectrum
