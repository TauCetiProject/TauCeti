/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.AdicCompletion.BoundedQuotient
import TauCeti.RingTheory.Valuation.IdempotentMaximalIdeal
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Localizations of adically complete valuation rings

Let `V` be a valuation ring and `a ∈ V` such that `V` is `a`-adically complete. For a prime
`𝔮 ∋ a`, every element outside `𝔮` divides every element of `𝔮`, in particular `a`. So
multiplication by `a` maps the localization `V_𝔮` into `V`, and `V_𝔮` is again `a`-adically
complete. The prime `𝔮 = 0` must be excluded when `a ≠ 0`: the fraction field is not
`a`-adically separated.

Conversely, if `V` is `π`-adically separated then every nonzero prime of `V` contains `π`: an
element outside a prime `𝔮` has all its powers outside `𝔮`, so they all divide every element of
`𝔮`.

These are the completeness statements needed to localize integral perfectoid valuation rings at
their nonzero primes, for instance at the height-one prime `√(pV)`.

## Main results

* `TauCeti.ValuationRing.isAdicComplete_of_isLocalization_atPrime`: the localization of an
  `a`-adically complete valuation ring at a prime containing `a` is `a`-adically complete.
* `TauCeti.ValuationRing.isDiscreteValuationRing_of_isHausdorff_maximalIdeal`: a valuation ring
  whose nonzero maximal ideal is adically separated is a discrete valuation ring.
* `TauCeti.PreValuationRing.mem_of_isHausdorff_of_ne_bot`: in a `π`-adically separated
  valuation ring, every nonzero prime contains `π`.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, proof of Proposition 2.1.9, last
  paragraph and footnote 8.
-/

public section

open Ideal

namespace TauCeti

namespace ValuationRing

variable {V : Type*} [CommRing V] [IsDomain V] [_root_.ValuationRing V]

/-- **Localizations of complete valuation rings are complete.** If a valuation ring `V` is
`a`-adically complete, then so is its localization at any prime `𝔮` containing `a`. -/
theorem isAdicComplete_of_isLocalization_atPrime {a : V} [IsAdicComplete (span {a}) V]
    {q : Ideal V} [q.IsPrime] (ha : a ∈ q) (S : Type*) [CommRing S] [Algebra V S]
    [IsLocalization.AtPrime S q] : IsAdicComplete (span {algebraMap V S a}) S :=
  IsLocalization.isAdicComplete_of_forall_dvd q.primeCompl_le_nonZeroDivisors
    (fun _ hs ↦ PreValuationRing.dvd_of_mem_of_notMem ha hs) S

private theorem fg_maximalIdeal_of_isHausdorff [IsHausdorff (IsLocalRing.maximalIdeal V) V]
    (hm : IsLocalRing.maximalIdeal V ≠ ⊥) : (IsLocalRing.maximalIdeal V).FG := by
  by_contra hfg
  have hidem : IsIdempotentElem (IsLocalRing.maximalIdeal V) :=
    isIdempotentElem_maximalIdeal_of_not_fg hfg
  have hpow : ∀ n : ℕ, IsLocalRing.maximalIdeal V ^ (n + 1) = IsLocalRing.maximalIdeal V := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, hidem.eq]
  apply hm
  rw [Submodule.eq_bot_iff]
  intro x hx
  refine IsHausdorff.haus (I := IsLocalRing.maximalIdeal V) ‹_› x fun n ↦ SModEq.zero.mpr ?_
  cases n with
  | zero => simp
  | succ n => rw [smul_eq_mul, mul_top, hpow n]; exact hx

/-- **A valuation ring whose nonzero maximal ideal is adically separated is a discrete valuation
ring.** If `maximalIdeal V` were not finitely generated then it would be idempotent, contradicting
`IsHausdorff (maximalIdeal V) V`; hence `maximalIdeal V = (π)` is principal, and `π`-adic
separatedness forces every nonzero ideal to be a power of `(π)`. -/
theorem isDiscreteValuationRing_of_isHausdorff_maximalIdeal
    [IsHausdorff (IsLocalRing.maximalIdeal V) V] (hm : IsLocalRing.maximalIdeal V ≠ ⊥) :
    IsDiscreteValuationRing V := by
  obtain ⟨π, hπ : IsLocalRing.maximalIdeal V = span {π}⟩ :=
    IsBezout.isPrincipal_of_FG _ (fg_maximalIdeal_of_isHausdorff hm)
  have hpir : IsPrincipalIdealRing V := ⟨fun I ↦ by
    by_cases hbot : I = ⊥
    · exact hbot ▸ ⟨0, by simp⟩
    by_cases htop : I = ⊤
    · exact htop ▸ ⟨1, by simp⟩
    classical
    obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex : ∃ n : ℕ, ¬ I ≤ IsLocalRing.maximalIdeal V ^ n := by
      by_contra! hall
      exact ha0 (IsHausdorff.haus (I := IsLocalRing.maximalIdeal V) ‹_› a fun n ↦
        SModEq.zero.mpr (by rw [smul_eq_mul, mul_top]; exact hall n haI))
    let m := Nat.find hex
    have hm_not : ¬ I ≤ IsLocalRing.maximalIdeal V ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm_not (by simp [h0])
    have hle : I ≤ IsLocalRing.maximalIdeal V ^ (m - 1) :=
      of_not_not (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
    obtain ⟨b, hbI, hbm⟩ := not_le_iff_exists_mem_notMem.mp hm_not
    have hb_mem : b ∈ span {π ^ (m - 1)} := by
      rw [← Ideal.span_singleton_pow, ← hπ]
      exact hle hbI
    obtain ⟨u, rfl⟩ := mem_span_singleton.mp hb_mem
    have hu : IsUnit u := by
      by_contra hu
      apply hbm
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hm_eq, pow_succ, hπ]
      exact Ideal.mul_mem_mul (Ideal.span_singleton_pow π (m - 1) ▸ mem_span_singleton.mpr dvd_rfl)
        (hπ ▸ (IsLocalRing.mem_maximalIdeal _).2 hu)
    refine ⟨π ^ (m - 1), le_antisymm ?_ ?_⟩
    · change I ≤ span {π ^ (m - 1)}
      rwa [← Ideal.span_singleton_pow, ← hπ]
    · change span {π ^ (m - 1)} ≤ I
      rw [Ideal.span_singleton_le_iff_mem]
      have hmul : π ^ (m - 1) = (π ^ (m - 1) * u) * (↑hu.unit⁻¹ : V) := by
        rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
      exact hmul ▸ I.mul_mem_right _ hbI⟩
  exact ⟨hm⟩

end ValuationRing

namespace PreValuationRing

variable {R : Type*} [CommRing R] [PreValuationRing R]

/-- In a ring with total divisibility which is `π`-adically separated, every nonzero prime
contains `π`. -/
theorem mem_of_isHausdorff_of_ne_bot {π : R} [IsHausdorff (span {π}) R] {q : Ideal R}
    [q.IsPrime] (hq : q ≠ ⊥) : π ∈ q := by
  by_contra hπ
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
  -- Every power of `π` lies outside `q`, so divides `x`.
  refine hx0 (IsHausdorff.haus ‹_› x fun n ↦ SModEq.zero.mpr ?_)
  rw [span_singleton_pow, smul_eq_mul, mul_top, mem_span_singleton]
  exact dvd_of_mem_of_notMem hx fun h ↦ hπ (‹q.IsPrime›.mem_of_pow_mem n h)

end PreValuationRing

end TauCeti
