/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BDeRham.Plus.Basic
import TauCeti.RingTheory.Perfectoid.PeriodRing.BDeRham.Plus.BoundedDenominator

/-!
# Bounded denominators in `B_dR⁺` over the integers of `ℂ_p`

Over the ring of integers `𝓞_ℂ_[p]` of `ℂ_p`, Fontaine's map
`θ : B_dR⁺ → 𝓞_ℂ_[p][1/p]` lands in a localization canonically identified with `ℂ_p`
(`IsLocalization.algEquiv`). An element of `ℂ_p` lies in the image of `𝓞_ℂ_[p]` exactly when its
norm is at most `1` (`PadicComplexInt.mem_iff_norm_le_one`), so the membership conclusion of the
general bounded-denominator result
`TauCeti.Perfectoid.AMax.exists_fontaineThetaBDeRhamPlus_mul_mem_range` becomes a norm bound.

For a finite `A_max`-module `M` with an `A_max`-linear map `O : M → B_dR⁺` and `e ∈ A_max` with
nonzero image in `B_dR⁺`, there is a multiplier `κ ∈ B_dR⁺` with `θ κ ≠ 0` such that `‖θ (κ z)‖ ≤ 1`
in `ℂ_p` whenever `e • z` lies in the image of `O`. This norm bound is the denominator-clearing
input consumed by
`Module.Basis.exists_forall_norm_le_one_and_inv_mul_sum_mul_trace_eq_card_filter`.

## Main results

* `TauCeti.PadicComplexInt.exists_norm_algEquiv_fontaineThetaBDeRhamPlus_mul_le`: the
  denominator-clearing multiplier `κ` with the `ℂ_p`-norm bound `‖θ (κ z)‖ ≤ 1`.

## Provenance

Specialises `TauCeti.Perfectoid.AMax.exists_fontaineThetaBDeRhamPlus_mul_mem_range` to the base
`𝓞_ℂ_[p]`, recovering the norm statement of `New.Period.exists_norm_thetaBdR_mul_le` in
`src/Lib/PadicHodge/Limit/TraceLimit.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open TauCeti.Perfectoid

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- **Bounded denominators over `ℂ_p`.** View `B_dR⁺` of `ℂ_p` as an `A_max`-algebra through
`B⁺_max`. For a finite `A_max`-module `M`, an `A_max`-linear map `O : M → B_dR⁺` and `e ∈ A_max`
with nonzero image in `B_dR⁺`, there is `κ ∈ B_dR⁺` with `θ κ ≠ 0` such that, composing `θ` with
the canonical identification `𝓞_ℂ_[p][1/p] ≃ ℂ_p`, one has `‖θ (κ z)‖ ≤ 1` whenever `e • z` lies in
the image of `O`. -/
theorem exists_norm_algEquiv_fontaineThetaBDeRhamPlus_mul_le
    [Algebra (AMax p 𝓞_ℂ_[p]) (BDeRhamPlus 𝓞_ℂ_[p] p)]
    (halg : ∀ a, algebraMap (AMax p 𝓞_ℂ_[p]) (BDeRhamPlus 𝓞_ℂ_[p] p) a =
      BMaxPlus.toBDeRhamPlus p (exists_ker_fontaineTheta_eq_span p)
        (algebraMap (AMax p 𝓞_ℂ_[p]) (BMaxPlus p 𝓞_ℂ_[p]) a))
    {M : Type*} [AddCommMonoid M] [Module (AMax p 𝓞_ℂ_[p]) M] [Module.Finite (AMax p 𝓞_ℂ_[p]) M]
    (O : M →ₗ[AMax p 𝓞_ℂ_[p]] BDeRhamPlus 𝓞_ℂ_[p] p) {e : AMax p 𝓞_ℂ_[p]}
    (he : algebraMap (AMax p 𝓞_ℂ_[p]) (BDeRhamPlus 𝓞_ℂ_[p] p) e ≠ 0) :
    ∃ κ : BDeRhamPlus 𝓞_ℂ_[p] p,
      IsLocalization.algEquiv (Submonoid.powers (p : 𝓞_ℂ_[p]))
          (Localization.Away (p : 𝓞_ℂ_[p])) ℂ_[p]
          (fontaineThetaBDeRhamPlus 𝓞_ℂ_[p] p κ) ≠ 0 ∧
        ∀ z, (∃ x, O x = e • z) →
          ‖IsLocalization.algEquiv (Submonoid.powers (p : 𝓞_ℂ_[p]))
              (Localization.Away (p : 𝓞_ℂ_[p])) ℂ_[p]
              (fontaineThetaBDeRhamPlus 𝓞_ℂ_[p] p (κ * z))‖ ≤ 1 := by
  set e₀ := IsLocalization.algEquiv (Submonoid.powers (p : 𝓞_ℂ_[p]))
    (Localization.Away (p : 𝓞_ℂ_[p])) ℂ_[p]
  obtain ⟨κ, hκ, hbound⟩ :=
    AMax.exists_fontaineThetaBDeRhamPlus_mul_mem_range p
      (exists_ker_fontaineTheta_eq_span p) halg O he
  refine ⟨κ, (map_ne_zero_iff e₀ e₀.injective).mpr hκ, fun z hz ↦ ?_⟩
  obtain ⟨o, ho⟩ := hbound z hz
  rw [← ho, e₀.commutes, ValuationSubring.algebraMap_apply]
  exact PadicComplexInt.mem_iff_norm_le_one.mp o.property

end TauCeti.PadicComplexInt
