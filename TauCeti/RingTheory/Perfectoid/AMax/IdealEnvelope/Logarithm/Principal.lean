/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Logarithm.Basic

import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Mu.Principal
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Reduction
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular

/-!
# Regularity of the logarithm in the maximal period envelope of `(ξ)`

Let `S` be a perfect ring of characteristic `p`, let `ε : S`, `μ = [ε] - 1` and `ξ = xi p ε`,
so that `μ = ξ φ⁻¹(μ)`, and suppose that `ξ` generates the ideal `I` of `W(S)` and is regular modulo
`p`. Then `log [ε]` is a nonzerodivisor of the completion `Â` of `W(S)[I/p]` and of `Â[1/p]`, since
it is associated to `μ`. If moreover `I + (p)` is not the unit ideal, `Â` is not zero, so
`log [ε] ≠ 0`. This is the case if `S` is the tilt of a `p`-adically complete ring `A` in which `p`
is not a unit, and `θ(ξ) = 0`. Neither `A` nor `S` is assumed to be a domain, and `I` need not be
the kernel of `θ`.

## Main results

The names are in the namespace `TauCeti.periodPDEnvelopeOfIdeal`.

* `algebraMap_completionToMax_logOneAdd_mu_mem_nonZeroDivisors`: `log [ε]` is a nonzerodivisor of
  `Â[1/p]`.
* `algebraMap_completionToMax_logOneAdd_mu_ne_zero`: it is not zero if `I + (p) ≠ W(S)`.
* `algebraMap_completionToMax_logOneAdd_mu_ne_zero_of_fontaineTheta_eq_zero`: the same for a
  tilt, if `θ(ξ) = 0`.

## Provenance

The nonvanishing of the period corresponds to a result of the community Riemann hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`,
Apache 2.0, Copyright 2026 Anthropic, PBC, descending from `grh-lean`,
https://github.com/lsernau/grh-lean), `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`. The
proof here is different: it uses the unit relation between `log [ε]` and `μ` and the regularity
of `μ`.
-/

public section

open _root_.WittVector TauCeti.Perfectoid

namespace TauCeti.periodPDEnvelopeOfIdeal

variable {p : ℕ} [Fact p.Prime]

section Perfect

variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] {I : Ideal (WittVector p S)} {ε : S}
  (hI : I = Ideal.span {xi p ε})
  (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))

local notation "Â" => periodMaxEnvelopeOfIdeal.Completion p I

include hI hξ

/-- Let `ξ` generate `I` and be regular modulo `p`. Then `log [ε]` is a nonzerodivisor of `Â[1/p]`,
for the completion `Â` of `W(S)[I/p]`. -/
theorem algebraMap_completionToMax_logOneAdd_mu_mem_nonZeroDivisors :
    algebraMap Â (Localization.Away (p : Â)) (completionToMax p I
      ((Completion.dividedPowers p I).logOneAdd (RingHom.id _)
        ⟨_, Completion.algebraMap_mu_mem_pdIdeal (hI ▸ Ideal.mem_span_singleton_self _)⟩)) ∈
        nonZeroDivisors (Localization.Away (p : Â)) := by
  have hmem : xi p ε ∈ I := hI ▸ Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := ((associated_completionToMax_logOneAdd_mu hmem).map
    (algebraMap Â (Localization.Away (p : Â)))).symm
  rw [← hu, ← IsScalarTower.algebraMap_apply]
  exact mul_mem (periodMaxEnvelopeOfIdeal.Completion.algebraMap_mu_mem_nonZeroDivisors hI hξ)
    u.isUnit.mem_nonZeroDivisors

/-- Let `ξ` generate `I` and be regular modulo `p`, and suppose that `I + (p)` is not the unit
ideal. Then `log [ε]` is not zero in `Â[1/p]`, for the completion `Â` of `W(S)[I/p]`. -/
theorem algebraMap_completionToMax_logOneAdd_mu_ne_zero
    (hne : I ⊔ Ideal.span {(p : WittVector p S)} ≠ ⊤) :
    algebraMap Â (Localization.Away (p : Â)) (completionToMax p I
      ((Completion.dividedPowers p I).logOneAdd (RingHom.id _)
        ⟨_, Completion.algebraMap_mu_mem_pdIdeal (hI ▸ Ideal.mem_span_singleton_self _)⟩)) ≠ 0 := by
  -- `Â` is not zero: its reduction modulo `p` is the polynomial ring over `W(S) ⧸ (I + (p))`
  have : Nontrivial (WittVector p S ⧸ (I ⊔ Ideal.span {(p : WittVector p S)})) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  have : Nontrivial Â := (periodMaxEnvelopeOfIdeal.Completion.reductionModP
    (ξ := ⟨xi p ε, hI ▸ Ideal.mem_span_singleton_self _⟩) hI
    (isWeaklyRegular_natCast_xi p ε hξ)).domain_nontrivial
  have : Nontrivial (Localization.Away (p : Â)) :=
    (periodMaxEnvelopeOfIdeal.Completion.algebraMap_localizationAway_injective p I).nontrivial
  exact nonZeroDivisors.ne_zero
    (algebraMap_completionToMax_logOneAdd_mu_mem_nonZeroDivisors hI hξ)

end Perfect

/-- Let `A` be a `p`-adically complete ring in which `p` is not a unit, and let `ε` be an element of
its tilt such that `ξ = xi p ε` is regular modulo `p` and lies in the kernel of Fontaine's map. Let
`ξ` generate `I`. Then `log [ε]` is not zero in `Â[1/p]`, for the completion `Â` of
`W(A♭)[I/p]`. -/
theorem algebraMap_completionToMax_logOneAdd_mu_ne_zero_of_fontaineTheta_eq_zero {A : Type*}
    [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
    [Algebra ℤ_[p] (WittVector p (PreTilt A p))] {I : Ideal (WittVector p (PreTilt A p))}
    {ε : PreTilt A p} (hI : I = Ideal.span {xi p ε})
    (hξ : IsSMulRegular
      (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
    (hθ : fontaineTheta A p (xi p ε) = 0) :
    algebraMap (periodMaxEnvelopeOfIdeal.Completion p I)
      (Localization.Away (p : periodMaxEnvelopeOfIdeal.Completion p I)) (completionToMax p I
        ((Completion.dividedPowers p I).logOneAdd (RingHom.id _)
          ⟨_, Completion.algebraMap_mu_mem_pdIdeal (hI ▸ Ideal.mem_span_singleton_self _)⟩)) ≠
      0 := by
  refine algebraMap_completionToMax_logOneAdd_mu_ne_zero hI hξ fun htop ↦ ?_
  -- `θ` maps `I + (p)` into `p A`, which does not contain `1`
  have hle : I ⊔ Ideal.span {(p : WittVector p (PreTilt A p))} ≤
      (Ideal.span {(p : A)}).comap (fontaineTheta A p) := by
    rw [hI, sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_comap, Ideal.mem_comap, hθ, map_natCast]
    exact ⟨zero_mem _, Ideal.mem_span_singleton_self _⟩
  exact (Fact.out : ¬IsUnit (p : A)) <| Ideal.span_singleton_eq_top.mp <|
    Ideal.comap_eq_top_iff.mp (top_le_iff.mp (htop ▸ hle))

end TauCeti.periodPDEnvelopeOfIdeal
