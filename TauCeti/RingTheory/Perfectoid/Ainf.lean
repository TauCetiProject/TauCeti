/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

import TauCeti.RingTheory.Ideal.Span.Pair
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Units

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
* If `p ∤ δ`, the ideal `(δ)` is closed for the `(a, c)`-adic topology for any two nonunits `a`
  and `c` (`PreTilt.dvd_of_forall_exists_sub_mem_span_pow`): the intersection of the ideals
  `(p ^ m, δ)` is `p`-saturated and lies in `(p, δ)`, so it is `(δ)` by
  `WittVector.eq_span_singleton_of_coeff_zero_dvd`, and a power of `(a, c)` lies in each
  `(p ^ m, δ)` by the previous point.

## Main results

* `PreTilt.isAdicComplete_span_pair_of_not_isUnit`: for nonunits `a, c` of `A_inf`, `A_inf` is
  `(a, c)`-adically complete.
* `PreTilt.mem_radical_span_pair_of_not_dvd`: if `p ∤ δ`, every nonunit of `A_inf` lies in the
  radical of `(p, δ)`.
* `PreTilt.dvd_of_forall_exists_sub_mem_span_pow`: if `p ∤ δ` and `a, c` are nonunits of `A_inf`,
  then `δ ∣ y` as soon as every power of `(a, c)` contains some `y - δ x`.

## Provenance

The statements follow `New.Period.Ainf.prime_p`, `New.Period.Ainf.isAdicComplete_span_pair` and
`New.Period.Ainf.mem_radical_of_not_isUnit`, and `New.Period.dvd_of_forall_exists_sub_mem_span_pow`
in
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

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- **`A_inf` is complete for the ideal of any two nonunits.** If `p ≠ 0` in `C`, then
`A_inf = W(O_C♭)` is `(a, c)`-adically complete and separated for all nonunits `a` and `c`. -/
theorem isAdicComplete_span_pair_of_not_isUnit (hp : (p : C) ≠ 0)
    {a c : WittVector p (PreTilt (𝒪[C]) p)} (ha : ¬IsUnit a) (hc : ¬IsUnit c) :
    IsAdicComplete (Ideal.span {a, c}) (WittVector p (PreTilt (𝒪[C]) p)) := by
  rw [isUnit_iff_isUnit_coeff_zero] at ha hc
  rcases ValuationRing.dvd_total (a.coeff 0) (c.coeff 0) with h | h
  · have := isAdicComplete_span_singleton_of_not_isUnit hp ha
    exact isAdicComplete_span_pair_of_dvd_coeff_zero dvd_rfl h
  · have := isAdicComplete_span_singleton_of_not_isUnit hp hc
    exact isAdicComplete_span_pair_of_dvd_coeff_zero h dvd_rfl

/-- **Nonunits of `A_inf` lie in the radical of `(p, δ)` for every `δ` not divisible by `p`.** -/
theorem mem_radical_span_pair_of_not_dvd {δ a : WittVector p (PreTilt (𝒪[C]) p)}
    (hδ : ¬(p : WittVector p (PreTilt (𝒪[C]) p)) ∣ δ) (ha : ¬IsUnit a) :
    a ∈ (Ideal.span {(p : WittVector p (PreTilt (𝒪[C]) p)), δ}).radical := by
  have hδ0 : δ.coeff 0 ≠ 0 := fun h ↦
    hδ (Ideal.mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero δ).mpr h))
  obtain ⟨n, u, hu⟩ :=
    exists_dvd_pow_of_not_isUnit (isUnit_iff_isUnit_coeff_zero.not.mp ha) hδ0
  -- `a ^ n - δ [u]` has zeroth Witt coordinate `a₀ ^ n - δ₀ u = 0`, so it is a multiple of `p`.
  have h : a ^ n - δ * teichmuller p u ∈ Ideal.span {(p : WittVector p (PreTilt (𝒪[C]) p))} := by
    rw [mem_span_p_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, map_mul, map_pow]
    simp only [constantCoeff_apply, teichmuller_coeff_zero, hu, sub_self]
  refine ⟨n, ?_⟩
  rw [← sub_add_cancel (a ^ n) (δ * teichmuller p u)]
  exact add_mem (Ideal.span_mono (by simp) h)
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

/-- **Divisibility by approximation in `A_inf`.** Let `a` and `c` be nonunits of
`A_inf = W(O_C♭)` and let `δ` be prime to `p`. If for every `m` some `y - δ x` lies in
`(a, c) ^ m`, then `δ` divides `y`. -/
theorem dvd_of_forall_exists_sub_mem_span_pow {a c δ y : WittVector p (PreTilt (𝒪[C]) p)}
    (ha : ¬IsUnit a) (hc : ¬IsUnit c) (hδ : ¬(p : WittVector p (PreTilt (𝒪[C]) p)) ∣ δ)
    (h : ∀ m : ℕ, ∃ x, y - δ * x ∈ Ideal.span {a, c} ^ m) : δ ∣ y := by
  have hp : Prime (p : WittVector p (PreTilt (𝒪[C]) p)) := prime_p_iff_isDomain.mpr inferInstance
  -- `⋂ (p ^ m, δ)` is `p`-saturated and lies in `(p, δ)`, so it is `(δ)`
  have hI : ⨅ m : ℕ, Ideal.span {(p : WittVector p (PreTilt (𝒪[C]) p)) ^ m, δ} =
      Ideal.span {δ} := by
    refine eq_span_singleton_of_coeff_zero_dvd δ
      (Ideal.mem_iInf.mpr fun m ↦ Ideal.subset_span (by simp)) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact Ideal.mem_iInf.mpr fun m ↦
        (hp.mul_mem_span_pair_pow_succ_iff hδ m).mp (Ideal.mem_iInf.mp hx (m + 1))
    · obtain ⟨u, v, hx⟩ := Ideal.mem_span_pair.mp (by simpa using Ideal.mem_iInf.mp hx 1)
      refine ⟨constantCoeff v, ?_⟩
      rw [← hx, ← constantCoeff_apply, ← constantCoeff_apply, map_add, map_mul, map_mul,
        map_natCast, CharP.cast_eq_zero, mul_zero, zero_add, mul_comm]
  rw [← Ideal.mem_span_singleton, ← hI]
  refine Ideal.mem_iInf.mpr fun m ↦ ?_
  -- the nonunits `a`, `c` lie in the radical of `(p, δ)`, which lies in that of `(p ^ m, δ)`
  have hrad : (Ideal.span {(p : WittVector p (PreTilt (𝒪[C]) p)), δ}).radical ≤
      (Ideal.span {(p : WittVector p (PreTilt (𝒪[C]) p)) ^ m, δ}).radical :=
    Ideal.radical_le_radical_iff.mpr (Ideal.span_le.mpr (Set.pair_subset
      (Ideal.mem_radical_iff.mpr ⟨m, Ideal.subset_span (by simp)⟩)
      (Ideal.le_radical (Ideal.subset_span (by simp)))))
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (Ideal.span_le.mpr (Set.pair_subset (hrad (mem_radical_span_pair_of_not_dvd hδ ha))
      (hrad (mem_radical_span_pair_of_not_dvd hδ hc)))) (Submodule.fg_span (by simp))
  obtain ⟨x, hx⟩ := h N
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right x _ (Ideal.subset_span (by simp)))).mp
    (hN hx)

end PreTilt
