/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Galois

import TauCeti.NumberTheory.Padics.Complex.KummerChart.Uniformizer
import TauCeti.RingTheory.Perfectoid.Chart.PeriodRatio

/-!
# Ratios of elements of `B_max` fixed near `1`

Let `ε` be a compatible system of primitive `p`-power roots of unity and `B_max` the period ring
`TauCeti.Perfectoid.BMaxAwayPeriod p ε`. Let `a, b ∈ B_max` with `b ≠ 0`, and suppose that the
fraction `a / b` is fixed by all `σ` near `1` in `Gal(PadicAlgCl p / ℚ_[p])`, in the form
`b * σ a = σ b * a`. Then `a / b` is, up to a power of `p`, a Witt vector over a finite field; in
particular `b` divides `a` in `B_max`. This is the statement that the fixed elements of
`Frac(B_max)` under an open subgroup lie in `W(𝔽_{p^f})[1/p]` for some `f`.

The fraction is an algebraic number `α` in `B_dR`, because it is fixed near `1`. Some `p ^ n α` is
the value of `θ` at an element of the ring `S` of a chart
(`TauCeti.PadicComplexInt.exists_chart_fontaineTheta_eq_pow_mul`), and for such ratios the claim is
`TauCeti.Perfectoid.Chart.exists_natCast_pow_mul_eq_mul_of_toBDeRham_eq_mul`.

## Main results

* `TauCeti.PadicComplexInt.exists_natCast_pow_mul_eq_mul_of_eventually_mul_mapMonoidHom_eq`:
  `p ^ r a = w b` with a Witt vector `w` over a finite field.
* `TauCeti.PadicComplexInt.dvd_of_eventually_mul_mapMonoidHom_eq`: `b` divides `a` in `B_max`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184, and
  O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), for the
  corresponding statement about `B_cris`.
* Adapted from `New.Period.Bmax.exists_witt_ratio` in
  `src/Lib/PadicHodge/Crystalline/FixedRatios.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open _root_.WittVector Filter
open scoped Topology

namespace TauCeti.PadicComplexInt

open Perfectoid

variable {p : ℕ} [Fact p.Prime] {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)
  [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]

/-- The action of `Gal(PadicAlgCl p / ℚ_p)` on `B_max`. -/
local notation "act" => BMaxAwayPeriod.mapMonoidHom
  (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
  (isUnit_algebraMap_mapMonoidHom_period hε)

/-- **Ratios of periods fixed near `1`.** If `a, b ∈ B_max`, `b ≠ 0`, and `b * σ a = σ b * a` for
all `σ` near `1` in `Gal(PadicAlgCl p / ℚ_p)`, then `p ^ r a = w b` for some `r` and some Witt
vector `w` over a finite field `𝔽_{p^f}`. -/
theorem exists_natCast_pow_mul_eq_mul_of_eventually_mul_mapMonoidHom_eq
    {a b : BMaxAwayPeriod p ε} (hb : b ≠ 0)
    (h : ∀ᶠ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1, b * act σ a = act σ b * a) :
    ∃ (r f : ℕ) (_ : f ≠ 0) (w : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)),
      (p : BMaxAwayPeriod p ε) ^ r * a = algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) _
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype w) * b := by
  obtain ⟨-, -, α, -, hα⟩ := exists_toBDeRham_eq_mul_of_eventually_mul_mapMonoidHom_eq hε hb h
  obtain ⟨f, c, n, s, hs, hsα⟩ := exists_chart_fontaineTheta_eq_pow_mul α
  obtain ⟨r, w, hw⟩ := c.exists_natCast_pow_mul_eq_mul_of_toBDeRham_eq_mul hε hs hsα hα
  exact ⟨r, f, c.f_ne_zero, w, hw⟩

/-- If `a, b ∈ B_max`, `b ≠ 0`, and `b * σ a = σ b * a` for all `σ` near `1` in
`Gal(PadicAlgCl p / ℚ_p)`, then `b` divides `a` in `B_max`. -/
theorem dvd_of_eventually_mul_mapMonoidHom_eq {a b : BMaxAwayPeriod p ε} (hb : b ≠ 0)
    (h : ∀ᶠ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1, b * act σ a = act σ b * a) :
    b ∣ a := by
  obtain ⟨r, _, _, w, hw⟩ :=
    exists_natCast_pow_mul_eq_mul_of_eventually_mul_mapMonoidHom_eq hε hb h
  have hp : IsUnit (p : BMaxAwayPeriod p ε) := by
    simpa using (BMaxPlus.isUnit_natCast p ε).map (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε))
  exact ((hp.pow r).dvd_mul_left).mp ⟨_, hw.trans (mul_comm _ _)⟩

end TauCeti.PadicComplexInt
