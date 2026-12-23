/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Units
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# Prime elements, adic completeness and radicals in `A_inf`

Let `C` be a nontrivially normed ultrametric field whose valuation ring `O_C` is `p`-adically
complete with `p` not a unit, let `O_C♭` be the tilt of `O_C` and `A_inf = W(O_C♭)`. Since `O_C♭`
is a perfect valuation ring with a rank-one valuation (through the sharp map), the ideal theory of
`A_inf` is controlled by zeroth Witt coordinates:

* `p` is a prime element of `A_inf`, because `A_inf ⧸ (p) ≅ O_C♭` is a domain; this is the case
  `R = O_C♭` of `WittVector.prime_p_iff_isDomain`.
* If `p ≠ 0` in `C`, then `A_inf` is complete and separated for the `(a, c)`-adic topology for any
  two nonunits `a` and `c` (`PreTilt.isAdicComplete_span_pair_of_not_isUnit`). The zeroth Witt
  coordinates of `a` and `c` are comparable for divisibility; if `ϖ` is the one dividing the
  other, `O_C♭` is `ϖ`-adically complete, so `A_inf` is `(p, [ϖ])`-adically complete, and both `a`
  and `c` lie in `(p, [ϖ])`. This covers, for instance, the `(p, ξ)`-adic and `(p, μ)`-adic
  topologies.
* If `p ∤ δ`, every nonunit of `A_inf` lies in the radical of `(p, δ)`
  (`PreTilt.mem_radical_span_pair_of_not_dvd`): the zeroth Witt coordinate `δ₀` is nonzero and
  divides a power `a₀ ^ n` of the zeroth coordinate of a nonunit `a`, say `a₀ ^ n = δ₀ u`, and then
  `a ^ n - δ [u]` has zeroth coordinate zero, so lies in `(p)`.

The last two hold, with the same proofs, for `W(V♭)` for any `p`-adically complete valuation ring
`V` in which every nonzero element divides some power of every nonunit, such as `𝓞_ℂ_[p]` or any
other ring of integers of a nonarchimedean normed field
(`Valuation.Integers.exists_dvd_pow_of_not_isUnit`); the statements for `O_C` are these cases.

## Main results

* `PreTilt.isAdicComplete_span_pair_of_not_isUnit`: for nonunits `a, c` of `A_inf`, `A_inf` is
  `(a, c)`-adically complete.
* `PreTilt.mem_radical_span_pair_of_not_dvd`: if `p ∤ δ`, every nonunit of `A_inf` lies in the
  radical of `(p, δ)`.
* `PreTilt.isAdicComplete_span_pair_of_not_isUnit_of_forall_exists_dvd_pow` and
  `PreTilt.mem_radical_span_pair_of_not_dvd_of_forall_exists_dvd_pow`: the same for `W(V♭)`.

## Provenance

The statements follow `New.Period.Ainf.prime_p`, `New.Period.Ainf.isAdicComplete_span_pair` and
`New.Period.Ainf.mem_radical_of_not_isUnit` in
`src/Lib/PadicHodge/PeriodRings/Ainf.lean` of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), where they are proved for `C = ℂ_p`; the proofs here
go through zeroth Witt coordinates and the sharp map instead.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994).
* X. Caruso, *An introduction to p-adic period rings* (2019), §2.
-/

public section

namespace PreTilt

open _root_.WittVector
open scoped NormedField Valued

section General

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (Ideal.span {(p : V)}) V]
  (hV : ∀ ⦃x d : V⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
include hV

/-- **`A_inf` is complete for the ideal of any two nonunits.** Let `V` be a `p`-adically complete
valuation ring in which every nonzero element divides some power of every nonunit. If `p ≠ 0` in
`V`, then `W(V♭)` is `(a, c)`-adically complete and separated for all nonunits `a` and `c`. -/
theorem isAdicComplete_span_pair_of_not_isUnit_of_forall_exists_dvd_pow (hp : (p : V) ≠ 0)
    {a c : WittVector p (PreTilt V p)} (ha : ¬IsUnit a) (hc : ¬IsUnit c) :
    IsAdicComplete (Ideal.span {a, c}) (WittVector p (PreTilt V p)) := by
  rw [isUnit_iff_isUnit_coeff_zero] at ha hc
  rcases ValuationRing.dvd_total (a.coeff 0) (c.coeff 0) with h | h
  · have := isAdicComplete_span_singleton_of_not_isUnit_of_forall_exists_dvd_pow hV hp ha
    exact isAdicComplete_span_pair_of_dvd_coeff_zero dvd_rfl h
  · have := isAdicComplete_span_singleton_of_not_isUnit_of_forall_exists_dvd_pow hV hp hc
    exact isAdicComplete_span_pair_of_dvd_coeff_zero h dvd_rfl

/-- **Nonunits of `A_inf` lie in the radical of `(p, δ)` for every `δ` not divisible by `p`**, for
a `p`-adically complete valuation ring `V` in which every nonzero element divides some power of
every nonunit. -/
theorem mem_radical_span_pair_of_not_dvd_of_forall_exists_dvd_pow
    {δ a : WittVector p (PreTilt V p)} (hδ : ¬(p : WittVector p (PreTilt V p)) ∣ δ)
    (ha : ¬IsUnit a) : a ∈ (Ideal.span {(p : WittVector p (PreTilt V p)), δ}).radical := by
  have hδ0 : δ.coeff 0 ≠ 0 := fun h ↦
    hδ (Ideal.mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero δ).mpr h))
  obtain ⟨n, u, hu⟩ := exists_dvd_pow_of_not_isUnit_of_forall_exists_dvd_pow hV
    (isUnit_iff_isUnit_coeff_zero.not.mp ha) hδ0
  -- `a ^ n - δ [u]` has zeroth Witt coordinate `a₀ ^ n - δ₀ u = 0`, so it is a multiple of `p`.
  have h : a ^ n - δ * teichmuller p u ∈ Ideal.span {(p : WittVector p (PreTilt V p))} := by
    rw [mem_span_p_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, map_mul, map_pow]
    simp only [constantCoeff_apply, teichmuller_coeff_zero, hu, sub_self]
  refine ⟨n, ?_⟩
  rw [← sub_add_cancel (a ^ n) (δ * teichmuller p u)]
  exact add_mem (Ideal.span_mono (by simp) h)
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

end General

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- **`A_inf` is complete for the ideal of any two nonunits.** If `p ≠ 0` in `C`, then
`A_inf = W(O_C♭)` is `(a, c)`-adically complete and separated for all nonunits `a` and `c`. -/
theorem isAdicComplete_span_pair_of_not_isUnit (hp : (p : C) ≠ 0)
    {a c : WittVector p (PreTilt (𝒪[C]) p)} (ha : ¬IsUnit a) (hc : ¬IsUnit c) :
    IsAdicComplete (Ideal.span {a, c}) (WittVector p (PreTilt (𝒪[C]) p)) :=
  isAdicComplete_span_pair_of_not_isUnit_of_forall_exists_dvd_pow
    (fun _ _ ↦ (Valuation.integer.integers
      (NormedField.valuation (K := C))).exists_dvd_pow_of_not_isUnit)
    (fun h ↦ hp (by simpa using congrArg ((↑) : 𝒪[C] → C) h)) ha hc

/-- **Nonunits of `A_inf` lie in the radical of `(p, δ)` for every `δ` not divisible by `p`.** -/
theorem mem_radical_span_pair_of_not_dvd {δ a : WittVector p (PreTilt (𝒪[C]) p)}
    (hδ : ¬(p : WittVector p (PreTilt (𝒪[C]) p)) ∣ δ) (ha : ¬IsUnit a) :
    a ∈ (Ideal.span {(p : WittVector p (PreTilt (𝒪[C]) p)), δ}).radical :=
  mem_radical_span_pair_of_not_dvd_of_forall_exists_dvd_pow
    (fun _ _ ↦ (Valuation.integer.integers
      (NormedField.valuation (K := C))).exists_dvd_pow_of_not_isUnit) hδ ha

end PreTilt
