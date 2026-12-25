/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Plus

import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Perfectoid.AMax.Contraction
import TauCeti.RingTheory.Perfectoid.AMax.Reduction

/-!
# Bounded denominators in `B_dR⁺`

Let `A` be a `p`-adically complete ring in which `p` is not a unit and let `ε : A♭` be such that
`ξ = xi p ε` is regular modulo `p` and generates the kernel of Fontaine's map `θ : W(A♭) → A`.
Regard `B_dR⁺` as an `A_max`-algebra through `A_max → B⁺_max → B_dR⁺`.

For a finite `A_max`-module `M` with an `A_max`-linear map `O : M → B_dR⁺` and `e ∈ A_max` with
nonzero image in `B_dR⁺`, there is `κ ∈ B_dR⁺` with `θ κ ≠ 0` such that `θ (κ z)` lies in `A`
whenever `e z` lies in the image of `O`. Since `B_dR⁺` is `ξ`-adically separated and `ξ` is
regular in it, `e = ξ ^ m δ` with `θ δ ≠ 0`. The image of `O` modulo `A_max + ξ ^ (m + 1) B_dR⁺` is
a finite `p`-power torsion module, so a single power `p ^ c` moves the image of `O` into
`A_max + ξ ^ (m + 1) B_dR⁺`; the `A_max`-part of `p ^ c e z` is then divisible by `ξ ^ m` in
`B⁺_max`, and `p ^ (2 m)` times the quotient lies in `A_max`. One may take `κ = p ^ (2 m + c) δ`.

For `A = 𝒪_C`, `κ` is the denominator-clearing multiplier (`‖θ (κ z)‖ ≤ 1`) needed by
`Module.Basis.exists_forall_norm_le_one_and_inv_mul_sum_mul_trace_eq_card_filter`.

## Main results

* `TauCeti.Perfectoid.AMax.exists_xi_pow_dvd_natCast_pow_mul_sub_toBDeRhamPlus`: every element of
  `B_dR⁺` has a `p`-power multiple congruent modulo `ξ ^ n` to an element of `A_max`.
* `TauCeti.Perfectoid.AMax.exists_toBDeRhamPlus_xi_pow_mul_eq_natCast_pow_mul`: dividing an element
  of `A_max` by `ξ ^ m` in `B_dR⁺` leaves `A_max` by at most the denominator `p ^ (2 m)`.
* `TauCeti.Perfectoid.AMax.isRegular_toBDeRhamPlus_xi`: `ξ` is regular in `B_dR⁺`.
* `TauCeti.Perfectoid.AMax.exists_eq_toBDeRhamPlus_xi_pow_mul_and_fontaineThetaBDeRhamPlus_ne_zero`:
  every nonzero element of `B_dR⁺` is `ξ ^ m δ` with `θ δ ≠ 0`.
* `TauCeti.Perfectoid.AMax.fontaineThetaBDeRhamPlus_natCast_pow_mul_mem_range`: if
  `a + ξ ^ (m + 1) v = ξ ^ m y` with `a ∈ A_max`, then `θ (p ^ (2 m) y) ∈ A`.
* `TauCeti.Perfectoid.AMax.exists_fontaineThetaBDeRhamPlus_mul_mem_range`: the multiplier `κ` with
  `θ κ ≠ 0` and `θ (κ z) ∈ A` whenever `e • z` lies in the image of `O`.

## Provenance

Adapted and generalized from `New.Period.exists_norm_thetaBdR_mul_le` in
`src/Lib/PadicHodge/Limit/TraceLimit.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), where `M = A_max ⊗ R` and the conclusion is
`‖θ (κ z)‖ ≤ 1` in `ℂ_p`.
-/

public section

open _root_.WittVector Ideal

namespace TauCeti.Perfectoid.AMax

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {ε : PreTilt A p}

section Approximation

variable (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ span {(p : WittVector p (PreTilt A p))})
    (xi p ε))
  (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})

/-- Every element of `B_dR⁺` has a `p`-power multiple that is congruent modulo `ξ ^ n` to the image
of an element of `A_max`. -/
theorem exists_xi_pow_dvd_natCast_pow_mul_sub_toBDeRhamPlus (n : ℕ) (b : BDeRhamPlus A p) :
    ∃ (l : ℕ) (a : AMax p ε), TauCeti.toBDeRhamPlus A p (xi p ε) ^ n ∣
      (p : BDeRhamPlus A p) ^ l * b -
        BMaxPlus.toBDeRhamPlus p hξ hker (algebraMap (AMax p ε) (BMaxPlus p ε) a) := by
  obtain ⟨y, hy⟩ := BMaxPlus.exists_xi_pow_dvd_sub_toBDeRhamPlus p hξ hker n b
  obtain ⟨l, a, ha⟩ := IsLocalization.Away.surj (p : AMax p ε) y
  refine ⟨l, a, ?_⟩
  rw [← ha, map_mul, map_pow, map_natCast, map_natCast]
  convert hy.mul_left ((p : BDeRhamPlus A p) ^ l) using 1
  ring

/-- If `ξ ^ m` divides the image in `B_dR⁺` of `a ∈ A_max`, then `p ^ (2 m)` times the quotient is
the image of an element of `A_max`. -/
theorem exists_toBDeRhamPlus_xi_pow_mul_eq_natCast_pow_mul {m : ℕ} {a : AMax p ε}
    (h : TauCeti.toBDeRhamPlus A p (xi p ε) ^ m ∣
      BMaxPlus.toBDeRhamPlus p hξ hker (algebraMap (AMax p ε) (BMaxPlus p ε) a)) :
    ∃ a' : AMax p ε, TauCeti.toBDeRhamPlus A p (xi p ε) ^ m *
        BMaxPlus.toBDeRhamPlus p hξ hker (algebraMap (AMax p ε) (BMaxPlus p ε) a') =
      (p : BDeRhamPlus A p) ^ (2 * m) *
        BMaxPlus.toBDeRhamPlus p hξ hker (algebraMap (AMax p ε) (BMaxPlus p ε) a) := by
  obtain ⟨y, hy⟩ := (BMaxPlus.toBDeRhamPlus_xi_pow_dvd_iff p hξ hker).mp h
  obtain ⟨a', ha'⟩ := BMaxPlus.natCast_pow_mul_mem_range_of_dvd_mu p ε hξ
    ⟨_, mu_eq_xi_mul_frobeniusEquiv_symm p ε⟩ ⟨a, hy⟩
  refine ⟨a', ?_⟩
  rw [ha', hy, map_mul, map_mul, map_pow, map_pow, map_natCast,
    BMaxPlus.toBDeRhamPlus_algebraMap]
  ring

include hξ hker in
/-- If `ξ = xi p ε` is regular modulo `p` and generates the kernel of `θ`, then the image of `ξ` in
`B_dR⁺` is a regular element. -/
theorem isRegular_toBDeRhamPlus_xi : IsRegular (TauCeti.toBDeRhamPlus A p (xi p ε)) := by
  have h := (isRegular_iff_mem_nonZeroDivisors.mpr
    (BMaxPlus.algebraMap_xi_mem_nonZeroDivisors p ε hξ)).adicCompletion
  rw [← BMaxPlus.toBDeRhamPlus_algebraMap p hξ hker,
    ← TauCeti.isRegular_map_iff (BMaxPlus.bDeRhamPlusEquiv p hξ hker),
    BMaxPlus.bDeRhamPlusEquiv_toBDeRhamPlus]
  exact h

include hker in
/-- Let `ξ = xi p ε` generate the kernel of `θ`. Every nonzero `b ∈ B_dR⁺` is `ξ ^ m δ` with
`θ δ ≠ 0`. -/
theorem exists_eq_toBDeRhamPlus_xi_pow_mul_and_fontaineThetaBDeRhamPlus_ne_zero
    {b : BDeRhamPlus A p} (hb : b ≠ 0) :
    ∃ (m : ℕ) (δ : BDeRhamPlus A p), b = TauCeti.toBDeRhamPlus A p (xi p ε) ^ m * δ ∧
      fontaineThetaBDeRhamPlus A p δ ≠ 0 := by
  have hspan := ker_fontaineThetaBDeRhamPlus_eq_span A p hker
  -- `B_dR⁺` is `ξ`-adically separated, so the multiplicity of `ξ` in `b` is finite
  have : IsHausdorff (span {TauCeti.toBDeRhamPlus A p (xi p ε)}) (BDeRhamPlus A p) :=
    hspan ▸ (isAdicComplete_bDeRhamPlus_of_fg A p
      (fg_ker_fontaineThetaInvertP A p (hker ▸ Submodule.fg_span_singleton _))).toIsHausdorff
  have hfin : FiniteMultiplicity (TauCeti.toBDeRhamPlus A p (xi p ε)) b := by
    by_contra h
    exact hb (IsHausdorff.eq_zero_of_forall_pow_dvd (TauCeti.toBDeRhamPlus A p (xi p ε)) fun n ↦ by
      cases n with
      | zero => simp
      | succ n => exact not_not.mp (not_exists.mp h n))
  obtain ⟨δ, hδ, hndvd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  refine ⟨_, δ, hδ, fun h ↦ hndvd ?_⟩
  rwa [← mem_span_singleton, ← hspan, RingHom.mem_ker]

/-- Let `ξ = xi p ε` be regular modulo `p` and generate the kernel of `θ`, and let
`ι : A_max → B_dR⁺` be the map through `B⁺_max`. If `ι a + ξ ^ (m + 1) v = ξ ^ m y` in `B_dR⁺` for
some `a ∈ A_max`, then `θ (p ^ (2 m) y)` lies in the image of `A`. -/
theorem fontaineThetaBDeRhamPlus_natCast_pow_mul_mem_range {m : ℕ} {a : AMax p ε}
    {y v : BDeRhamPlus A p}
    (h : BMaxPlus.toBDeRhamPlus p hξ hker (algebraMap (AMax p ε) (BMaxPlus p ε) a) +
      TauCeti.toBDeRhamPlus A p (xi p ε) ^ (m + 1) * v =
        TauCeti.toBDeRhamPlus A p (xi p ε) ^ m * y) :
    fontaineThetaBDeRhamPlus A p ((p : BDeRhamPlus A p) ^ (2 * m) * y) ∈
      (algebraMap A (Localization.Away (p : A))).range := by
  set ξ := TauCeti.toBDeRhamPlus A p (xi p ε)
  have hθ := PreTilt.fontaineTheta_xi_eq_zero_of_ker hker
  obtain ⟨a', ha'⟩ := exists_toBDeRhamPlus_xi_pow_mul_eq_natCast_pow_mul hξ hker
    ⟨y - ξ * v, by linear_combination h⟩
  have hy : (p : BDeRhamPlus A p) ^ (2 * m) * y =
      BMaxPlus.toBDeRhamPlus p hξ hker (algebraMap (AMax p ε) (BMaxPlus p ε) a') +
        ξ * ((p : BDeRhamPlus A p) ^ (2 * m) * v) :=
    ((isRegular_toBDeRhamPlus_xi hξ hker).pow m).left
      (by linear_combination (-(p : BDeRhamPlus A p) ^ (2 * m)) * h - ha')
  refine ⟨AMax.theta p ε hξ hθ a', ?_⟩
  rw [hy, map_add, map_mul, BMaxPlus.fontaineThetaBDeRhamPlus_toBDeRhamPlus p hξ hker hθ,
    BMaxPlus.theta_algebraMap, fontaineThetaBDeRhamPlus_toBDeRhamPlus, hθ, map_zero, zero_mul,
    add_zero]

end Approximation

/-- Let `ξ = xi p ε` be regular modulo `p` and generate the kernel of `θ`, and view `B_dR⁺` as an
`A_max`-algebra through `B⁺_max`. For a finite `A_max`-module `M`, an `A_max`-linear map
`O : M → B_dR⁺` and `e ∈ A_max` with nonzero image in `B_dR⁺`, there is `κ ∈ B_dR⁺` with `θ κ ≠ 0`
such that `θ (κ z) ∈ A[1/p]` lies in the image of `A` whenever `e • z` lies in the image of `O`. -/
theorem exists_fontaineThetaBDeRhamPlus_mul_mem_range
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ span {(p : WittVector p (PreTilt A p))})
      (xi p ε))
    (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})
    [Algebra (AMax p ε) (BDeRhamPlus A p)]
    (halg : ∀ a, algebraMap (AMax p ε) (BDeRhamPlus A p) a =
      BMaxPlus.toBDeRhamPlus p hξ hker (algebraMap (AMax p ε) (BMaxPlus p ε) a))
    {M : Type*} [AddCommMonoid M] [Module (AMax p ε) M] [Module.Finite (AMax p ε) M]
    (O : M →ₗ[AMax p ε] BDeRhamPlus A p) {e : AMax p ε}
    (he : algebraMap (AMax p ε) (BDeRhamPlus A p) e ≠ 0) :
    ∃ κ : BDeRhamPlus A p, fontaineThetaBDeRhamPlus A p κ ≠ 0 ∧
      ∀ z, (∃ x, O x = e • z) →
        fontaineThetaBDeRhamPlus A p (κ * z) ∈
          (algebraMap A (Localization.Away (p : A))).range := by
  set ξ := TauCeti.toBDeRhamPlus A p (xi p ε)
  have hsmul (k : ℕ) (b : BDeRhamPlus A p) :
      (p : AMax p ε) ^ k • b = (p : BDeRhamPlus A p) ^ k * b := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  -- `e = ξ ^ m δ` with `θ δ ≠ 0`
  obtain ⟨m, δ, hδ, hθδ⟩ :=
    exists_eq_toBDeRhamPlus_xi_pow_mul_and_fontaineThetaBDeRhamPlus_ne_zero hker he
  -- the image of `O` in `B_dR⁺ ⧸ (A_max + ξ ^ (m + 1) B_dR⁺)` is a finite `p`-power torsion module,
  -- so one power `p ^ c` moves the image of `O` into `A_max + ξ ^ (m + 1) B_dR⁺`
  set P := LinearMap.range (Algebra.linearMap (AMax p ε) (BDeRhamPlus A p)) ⊔
    (span {ξ ^ (m + 1)}).restrictScalars (AMax p ε)
  obtain ⟨_, hs, hc⟩ := Module.IsTorsion'.exists_isTorsionBy_of_finite
    (M := LinearMap.range (P.mkQ ∘ₗ O)) (S := Submonoid.powers (p : AMax p ε)) <| by
      rintro ⟨_, x, rfl⟩
      obtain ⟨l, a, ha⟩ :=
        exists_xi_pow_dvd_natCast_pow_mul_sub_toBDeRhamPlus hξ hker (m + 1) (O x)
      refine ⟨⟨_, (Submonoid.mem_powers_iff _ _).mpr ⟨l, rfl⟩⟩, Subtype.ext ?_⟩
      change (p : AMax p ε) ^ l • P.mkQ (O x) = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine Submodule.mem_sup.mpr ⟨_, ⟨a, rfl⟩, _, mem_span_singleton.mpr ha, ?_⟩
      rw [Algebra.linearMap_apply, halg, hsmul, add_sub_cancel]
  obtain ⟨c, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
  have hpu : IsUnit (p : BDeRhamPlus A p) := by
    simpa using (BMaxPlus.isUnit_natCast p ε).map (BMaxPlus.toBDeRhamPlus p hξ hker)
  refine ⟨(p : BDeRhamPlus A p) ^ (2 * m + c) * δ, ?_, fun z ⟨x, hx⟩ ↦ ?_⟩
  · rw [map_mul, Ne, IsUnit.mul_right_eq_zero ((hpu.pow _).map (fontaineThetaBDeRhamPlus A p))]
    exact hθδ
  -- `p ^ c e z = a + ξ ^ (m + 1) v`
  have hcx : (p : AMax p ε) ^ c • O x ∈ P := by
    have := congrArg Subtype.val (hc (x := ⟨_, x, rfl⟩))
    change (p : AMax p ε) ^ c • P.mkQ (O x) = 0 at this
    rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  obtain ⟨_, ⟨a, rfl⟩, _, hw, hsum⟩ := Submodule.mem_sup.mp hcx
  obtain ⟨v, rfl⟩ := mem_span_singleton.mp ((Submodule.restrictScalars_mem _ _ _).mp hw)
  rw [Algebra.linearMap_apply, hx, hsmul, Algebra.smul_def, hδ, halg] at hsum
  have hy : BMaxPlus.toBDeRhamPlus p hξ hker (algebraMap (AMax p ε) (BMaxPlus p ε) a) +
      ξ ^ (m + 1) * v = ξ ^ m * ((p : BDeRhamPlus A p) ^ c * δ * z) := by
    linear_combination hsum
  convert fontaineThetaBDeRhamPlus_natCast_pow_mul_mem_range hξ hker hy using 2
  ring

end TauCeti.Perfectoid.AMax
