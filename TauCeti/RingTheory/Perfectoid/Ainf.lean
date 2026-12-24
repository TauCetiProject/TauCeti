/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

import TauCeti.RingTheory.AdicCompletion.DivisibilityDescent
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Units

/-!
# Prime elements, adic completeness and radicals in `A_inf`

Let `V` be a `p`-adically complete valuation ring with `p` not a unit, in which every nonzero
element divides some power of every nonunit: for instance the valuation ring `O_C` of a
nontrivially normed ultrametric field `C`, such as `𝓞_ℂ_[p]`
(`Valuation.Integers.exists_dvd_pow_of_not_isUnit`). Let `V♭` be its tilt and `A_inf = W(V♭)`.
Since `V♭` is a perfect valuation ring with the same property (through the sharp map), the ideal
theory of `A_inf` is controlled by zeroth Witt coordinates:

* `p` is a prime element of `A_inf`, because `A_inf ⧸ (p) ≅ V♭` is a domain; this is the case
  `R = V♭` of `WittVector.prime_p_iff_isDomain`.
* If `p ≠ 0` in `V`, then `A_inf` is complete and separated for the `(a, c)`-adic topology for any
  two nonunits `a` and `c` (`PreTilt.isAdicComplete_span_pair_of_not_isUnit`). The zeroth Witt
  coordinates of `a` and `c` are comparable for divisibility; if `ϖ` is the one dividing the
  other, `V♭` is `ϖ`-adically complete, so `A_inf` is `(p, [ϖ])`-adically complete, and both `a`
  and `c` lie in `(p, [ϖ])`. This covers, for instance, the `(p, ξ)`-adic and `(p, μ)`-adic
  topologies.
* If `p ∤ δ`, every nonunit of `A_inf` lies in the radical of `(p, δ)`
  (`PreTilt.mem_radical_span_pair_of_not_dvd`): the zeroth Witt coordinate `δ₀` is nonzero and
  divides a power `a₀ ^ n` of the zeroth coordinate of a nonunit `a`, say `a₀ ^ n = δ₀ u`, and then
  `a ^ n - δ [u]` has zeroth coordinate zero, so lies in `(p)`.
* If `p ∤ δ`, the ideal `(δ)` is closed for the `(a, c)`-adic topology for any two nonunits `a`
  and `c` (`PreTilt.dvd_of_forall_exists_sub_mem_span_pow`): a power of `(a, c)` lies in each
  `(δ, p ^ m)` by the previous point, and `(δ)` is the intersection of these ideals by
  `IsAdicComplete.dvd_of_forall_mem_span_pair_pow`, as `p` is prime and does not divide `δ`.

## Main results

* `PreTilt.isAdicComplete_span_pair_of_not_isUnit`: for nonunits `a, c` of `A_inf`, `A_inf` is
  `(a, c)`-adically complete.
* `PreTilt.mem_radical_span_pair_of_not_dvd`: if `p ∤ δ`, every nonunit of `A_inf` lies in the
  radical of `(p, δ)`.
* `PreTilt.dvd_of_forall_exists_sub_mem_span_pow`: if `p ∤ δ` and `a, c` are nonunits of `A_inf`,
  then `δ ∣ y` as soon as every power of `(a, c)` contains some `y - δ x`.

## Provenance

The statements follow `New.Period.Ainf.prime_p`, `New.Period.Ainf.isAdicComplete_span_pair` and
`New.Period.Ainf.mem_radical_of_not_isUnit` in
`src/Lib/PadicHodge/PeriodRings/Ainf.lean` of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), where they are proved for `C = ℂ_p`; the proofs here
go through zeroth Witt coordinates and the sharp map instead, for any valuation ring of rank at
most one.

`PreTilt.dvd_of_forall_exists_sub_mem_span_pow` is adapted from
`New.Period.dvd_of_forall_exists_sub_mem_span_pow` in `src/Lib/PadicHodge/PeriodRings/Ainf.lean` of
the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from grh-lean), where it is proved for `C = ℂ_p`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994).
* X. Caruso, *An introduction to p-adic period rings* (2019), §2.
-/

public section

namespace PreTilt

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (Ideal.span {(p : V)}) V]
  (hV : ∀ ⦃x d : V⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
include hV

/-- **`A_inf` is complete for the ideal of any two nonunits.** Let `V` be a `p`-adically complete
valuation ring in which every nonzero element divides some power of every nonunit. If `p ≠ 0` in
`V`, then `W(V♭)` is `(a, c)`-adically complete and separated for all nonunits `a` and `c`. -/
theorem isAdicComplete_span_pair_of_not_isUnit (hp : (p : V) ≠ 0)
    {a c : WittVector p (PreTilt V p)} (ha : ¬IsUnit a) (hc : ¬IsUnit c) :
    IsAdicComplete (Ideal.span {a, c}) (WittVector p (PreTilt V p)) := by
  rw [isUnit_iff_isUnit_coeff_zero] at ha hc
  rcases ValuationRing.dvd_total (a.coeff 0) (c.coeff 0) with h | h
  · have := isAdicComplete_span_singleton_of_not_isUnit hV hp ha
    exact isAdicComplete_span_pair_of_dvd_coeff_zero dvd_rfl h
  · have := isAdicComplete_span_singleton_of_not_isUnit hV hp hc
    exact isAdicComplete_span_pair_of_dvd_coeff_zero h dvd_rfl

/-- **Nonunits of `A_inf` lie in the radical of `(p, δ)` for every `δ` not divisible by `p`**, for
a `p`-adically complete valuation ring `V` in which every nonzero element divides some power of
every nonunit. -/
theorem mem_radical_span_pair_of_not_dvd {δ a : WittVector p (PreTilt V p)}
    (hδ : ¬(p : WittVector p (PreTilt V p)) ∣ δ)
    (ha : ¬IsUnit a) : a ∈ (Ideal.span {(p : WittVector p (PreTilt V p)), δ}).radical := by
  have hδ0 : δ.coeff 0 ≠ 0 := fun h ↦
    hδ (Ideal.mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero δ).mpr h))
  obtain ⟨n, u, hu⟩ := exists_dvd_pow_of_not_isUnit hV
    (isUnit_iff_isUnit_coeff_zero.not.mp ha) hδ0
  -- `a ^ n - δ [u]` has zeroth Witt coordinate `a₀ ^ n - δ₀ u = 0`, so it is a multiple of `p`.
  have h : a ^ n - δ * teichmuller p u ∈ Ideal.span {(p : WittVector p (PreTilt V p))} := by
    rw [mem_span_p_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, map_mul, map_pow]
    simp only [constantCoeff_apply, teichmuller_coeff_zero, hu, sub_self]
  refine ⟨n, ?_⟩
  rw [← sub_add_cancel (a ^ n) (δ * teichmuller p u)]
  exact add_mem (Ideal.span_mono (by simp) h)
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

/-- **Divisibility by approximation in `A_inf`.** Let `V` be a `p`-adically complete valuation
ring in which every nonzero element divides some power of every nonunit, let `a` and `c` be
nonunits of `A_inf = W(V♭)` and let `δ` be prime to `p`. If for every `m` some `y - δ x` lies in
`(a, c) ^ m`, then `δ` divides `y`. -/
theorem dvd_of_forall_exists_sub_mem_span_pow {a c δ y : WittVector p (PreTilt V p)}
    (ha : ¬IsUnit a) (hc : ¬IsUnit c) (hδ : ¬(p : WittVector p (PreTilt V p)) ∣ δ)
    (h : ∀ m : ℕ, ∃ x, y - δ * x ∈ Ideal.span {a, c} ^ m) : δ ∣ y := by
  have hp : Prime (p : WittVector p (PreTilt V p)) := prime_p_iff_isDomain.mpr inferInstance
  refine IsAdicComplete.dvd_of_forall_mem_span_pair_pow
    (I := Ideal.span {(p : WittVector p (PreTilt V p))}) (Ideal.mem_span_singleton_self _)
    (fun x hx ↦ (hp.left_dvd_or_dvd_right_of_dvd_mul hx).resolve_left hδ) fun m ↦ ?_
  rw [Ideal.span_pair_comm]
  -- the nonunits `a`, `c` lie in the radical of `(p, δ)`, which lies in that of `(p ^ m, δ)`
  have hrad : (Ideal.span {(p : WittVector p (PreTilt V p)), δ}).radical ≤
      (Ideal.span {(p : WittVector p (PreTilt V p)) ^ m, δ}).radical :=
    Ideal.radical_le_radical_iff.mpr (Ideal.span_le.mpr (Set.pair_subset
      (Ideal.mem_radical_iff.mpr ⟨m, Ideal.subset_span (by simp)⟩)
      (Ideal.le_radical (Ideal.subset_span (by simp)))))
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (Ideal.span_le.mpr (Set.pair_subset (hrad (mem_radical_span_pair_of_not_dvd hV hδ ha))
      (hrad (mem_radical_span_pair_of_not_dvd hV hδ hc)))) (Submodule.fg_span (by simp))
  obtain ⟨x, hx⟩ := h N
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right x _ (Ideal.subset_span (by simp)))).mp
    (hN hx)

end PreTilt
