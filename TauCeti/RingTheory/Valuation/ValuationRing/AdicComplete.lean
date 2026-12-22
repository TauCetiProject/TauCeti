/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.AdicCompletion.BoundedQuotient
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
