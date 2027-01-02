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
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import TauCeti.RingTheory.Valuation.IdempotentMaximalIdeal
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Adically separated and complete valuation rings

Let `V` be a valuation ring and `a ∈ V` such that `V` is `a`-adically complete. For a prime
`𝔮 ∋ a`, every element outside `𝔮` divides every element of `𝔮`, in particular `a`. So
multiplication by `a` maps the localization `V_𝔮` into `V`, and `V_𝔮` is again `a`-adically
complete. The prime `𝔮 = 0` must be excluded when `a ≠ 0`: the fraction field is not
`a`-adically separated.

Conversely, if `V` is `π`-adically separated then every nonzero prime of `V` contains `π`: an
element outside a prime `𝔮` has all its powers outside `𝔮`, so they all divide every element of
`𝔮`. These localization results are the completeness statements needed to localize integral
perfectoid valuation rings at their nonzero primes, for instance at the height-one prime `√(pV)`.

In addition, a valuation ring whose maximal ideal is adically separated is Noetherian — either a
field or a discrete valuation ring (`isDiscreteValuationRing_of_isHausdorff_maximalIdeal`,
`isNoetherianRing_of_isHausdorff_maximalIdeal`). In particular, results on valued fields with an
`𝓂[K]`-adically complete valuation ring need not assume a discrete valuation ring separately.

## Main results

* `TauCeti.ValuationRing.isAdicComplete_of_isLocalization_atPrime`: the localization of an
  `a`-adically complete valuation ring at a prime containing `a` is `a`-adically complete.
* `TauCeti.ValuationRing.isDiscreteValuationRing_of_isHausdorff_maximalIdeal`: a valuation ring
  whose nonzero maximal ideal is adically separated is a discrete valuation ring.
* `TauCeti.ValuationRing.isNoetherianRing_of_isHausdorff_maximalIdeal`: a valuation ring whose
  maximal ideal is adically separated is Noetherian.
* `TauCeti.PreValuationRing.mem_of_isHausdorff_of_ne_bot`: in a `π`-adically separated
  valuation ring, every nonzero prime contains `π`.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, proof of Proposition 2.1.9, last
  paragraph and footnote 8.
-/

public section

open Ideal

namespace TauCeti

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
  apply hm
  rw [Submodule.eq_bot_iff]
  intro x hx
  refine IsHausdorff.haus (I := IsLocalRing.maximalIdeal V) ‹_› x fun n ↦ SModEq.zero.mpr ?_
  cases n with
  | zero => simp
  | succ n => rw [smul_eq_mul, mul_top, hidem.pow_succ_eq n]; exact hx

/-- **A valuation ring whose nonzero maximal ideal is adically separated is a discrete valuation
ring.** -/
theorem isDiscreteValuationRing_of_isHausdorff_maximalIdeal
    [IsHausdorff (IsLocalRing.maximalIdeal V) V] (hm : IsLocalRing.maximalIdeal V ≠ ⊥) :
    IsDiscreteValuationRing V := by
  -- A non-finitely-generated maximal ideal is idempotent, contradicting adic separatedness; thus
  -- `maximalIdeal V = (π)` is principal, and `π`-adic separatedness forces every nonzero prime to
  -- equal `(π)`.
  obtain ⟨π, hπ : IsLocalRing.maximalIdeal V = span {π}⟩ :=
    IsBezout.isPrincipal_of_FG _ (fg_maximalIdeal_of_isHausdorff hm)
  have : IsHausdorff (span {π}) V := hπ ▸ ‹_›
  have hpir : IsPrincipalIdealRing V := .of_prime_ne_bot fun P hP hP0 ↦ by
    have hle : span {π} ≤ P :=
      (span_singleton_le_iff_mem P).mpr (PreValuationRing.mem_of_isHausdorff_of_ne_bot hP0)
    have heq : P = span {π} := le_antisymm (hπ ▸ IsLocalRing.le_maximalIdeal_of_isPrime P) hle
    exact heq ▸ ⟨π, rfl⟩
  exact ⟨hm⟩

/-- **A valuation ring whose maximal ideal is adically separated is Noetherian** (either a field or
a discrete valuation ring). -/
theorem isNoetherianRing_of_isHausdorff_maximalIdeal
    [IsHausdorff (IsLocalRing.maximalIdeal V) V] : IsNoetherianRing V := by
  by_cases hm : IsLocalRing.maximalIdeal V = ⊥
  · let _ : Field V := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm).toField
    infer_instance
  · have : IsDiscreteValuationRing V := isDiscreteValuationRing_of_isHausdorff_maximalIdeal hm
    infer_instance

end ValuationRing

end TauCeti
