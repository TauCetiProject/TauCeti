/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax

import TauCeti.RingTheory.AdicCompletion.DivisibilityDescent
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# Divisibility in `B⁺_max` of elements of `W(S)`

Let `S` be a perfect ring of characteristic `p`, `ε : S`, and suppose that `ξ = xi p ε` is regular
modulo `p` in `W(S)`. Let `y ∈ W(S)` be such that `ξ ≡ p b` modulo `y` for some `b`, and such that
`p` is regular modulo `y` (`y ∣ p x` implies `y ∣ x`). Then the quotient map
`W(S) → W(S) ⧸ (y, p ^ n)` extends to `A_max`, by `ξ / p ↦ b`, and divisibility by `y` in
`B⁺_max = A_max[1/p]` of an element of `W(S)` descends to `W(S)`:
`W(S) ∩ y B⁺_max = y W(S)`. If moreover `E` is regular modulo `y`, the same holds for
`y ∣ E ^ k a`.

## Main results

* `TauCeti.Perfectoid.AMax.exists_ringHom_comp_algebraMap_eq_mk`: if `p ^ n ∈ J` and
  `ξ - p b ∈ J`, the quotient map `W(S) → W(S) ⧸ J` extends to `A_max`.
* `TauCeti.Perfectoid.BMaxPlus.dvd_of_algebraMap_dvd`: if `y ∣ ξ - p b` and `p` is regular modulo
  `y`, then `y ∣ a` in `B⁺_max` implies `y ∣ a` in `W(S)`.
* `TauCeti.Perfectoid.BMaxPlus.dvd_of_algebraMap_dvd_pow_mul`: the same for `y ∣ E ^ k a`, when
  `E` is also regular modulo `y`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.Amax.exists_lift_quotient`,
`New.Period.dvd_of_algebraMap_BPlus_dvd`) and `src/Lib/PadicHodge/Kisin/Bicommutant.lean`
(`New.Lift.Chart.dvd_of_dvd_E_pow_mul`), stated for Tau Ceti's `AMax p ε` over an arbitrary perfect
ring `S` with the regularity of `p` modulo `y` as a hypothesis. The descent itself is the general
`IsAdicComplete.dvd_of_map_dvd`.
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)
  (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))

local notation "W" => WittVector p S

include hξ

/-- If `ξ` is regular modulo `p` in `W(S)` and an ideal `J` of `W(S)` contains a power of `p` and
`ξ - p b` for some `b`, then the quotient map `W(S) → W(S) ⧸ J` extends to `A_max` (by
`ξ / p ↦ b`). -/
theorem AMax.exists_ringHom_comp_algebraMap_eq_mk {J : Ideal W} {n : ℕ} (hn : (p : W) ^ n ∈ J)
    {b : W} (hb : xi p ε - p * b ∈ J) :
    ∃ F : AMax p ε →+* W ⧸ J, F.comp (algebraMap W (AMax p ε)) = Ideal.Quotient.mk J := by
  -- `W(S) ⧸ J` is `p`-adically complete, since `p ^ n` vanishes there
  have hpow : (p : W ⧸ J) ^ n = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hn
  have : IsAdicComplete (Ideal.span {(p : W ⧸ J)}) (W ⧸ J) :=
    TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n) (by simp [Ideal.span_singleton_pow, hpow])
  have hx : Ideal.Quotient.mk J (xi p ε) = (p : W ⧸ J) * Ideal.Quotient.mk J b := by
    rw [← map_natCast (Ideal.Quotient.mk J), ← map_mul, Ideal.Quotient.eq]
    exact hb
  exact ⟨AMax.lift p ε hξ _ _ hx, RingHom.ext fun a ↦ AMax.lift_algebraMap p ε hξ _ _ hx a⟩

namespace BMaxPlus

/-- If `ξ` is regular modulo `p` in `W(S)`, `ξ ≡ p b` modulo `y`, and both `p` and `E` are regular
modulo `y`, then `y ∣ E ^ k a` in `B⁺_max` implies `y ∣ a` in `W(S)`. -/
theorem dvd_of_algebraMap_dvd_pow_mul {y b E a : W} {k : ℕ} (hp : ∀ x, y ∣ p * x → y ∣ x)
    (hE : ∀ x, y ∣ E * x → y ∣ x) (hb : y ∣ xi p ε - p * b)
    (h : algebraMap W (BMaxPlus p ε) y ∣ algebraMap W (BMaxPlus p ε) (E ^ k * a)) : y ∣ a := by
  rw [IsScalarTower.algebraMap_apply W (AMax p ε) (BMaxPlus p ε),
    IsScalarTower.algebraMap_apply W (AMax p ε) (BMaxPlus p ε) (E ^ k * a)] at h
  obtain ⟨c, hc⟩ := hb
  refine IsAdicComplete.dvd_of_map_dvd_pow_mul (I := Ideal.span {(p : W)})
    (Ideal.mem_span_singleton_self _) hp hE _ _ (algebraMap_injective p ε) (fun v ↦ ?_)
    (fun n ↦ AMax.exists_ringHom_comp_algebraMap_eq_mk p ε hξ
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      (Ideal.mem_span_pair.mpr ⟨c, 0, by rw [hc, zero_mul, add_zero, mul_comm]⟩)) h
  -- denominators of `B⁺_max` are powers of `p`
  obtain ⟨m, w, hw⟩ := IsLocalization.Away.surj (p : AMax p ε) v
  exact ⟨m, w, by rw [map_natCast (algebraMap W (AMax p ε)), mul_comm, hw]⟩

/-- `W(S) ∩ y B⁺_max = y W(S)`: if `ξ` is regular modulo `p` in `W(S)`, `ξ ≡ p b` modulo `y` and `p`
is regular modulo `y`, then `y ∣ a` in `B⁺_max` implies `y ∣ a` in `W(S)`. -/
theorem dvd_of_algebraMap_dvd {y b a : W} (hp : ∀ x, y ∣ p * x → y ∣ x)
    (hb : y ∣ xi p ε - p * b)
    (h : algebraMap W (BMaxPlus p ε) y ∣ algebraMap W (BMaxPlus p ε) a) : y ∣ a :=
  dvd_of_algebraMap_dvd_pow_mul p ε hξ (E := 1) (k := 0) hp (fun x ↦ by rw [one_mul]; exact id) hb
    (by rwa [pow_zero, one_mul])

end BMaxPlus

end TauCeti.Perfectoid
