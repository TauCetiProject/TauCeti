/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Plus

import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.RingTheory.Perfectoid.AMax.Contraction

/-!
# Bounded denominators in `B_dR⁺`

Let `A` be a `p`-adically complete ring in which `p` is not a unit and let `ε : A♭` be such that
`ξ = xi p ε` is regular modulo `p` and generates the kernel of Fontaine's map `θ : W(A♭) → A`.
Suppose that `B_dR⁺` is a discrete valuation ring whose maximal ideal is the kernel of
`θ : B_dR⁺ → A[1/p]`, and regard `B_dR⁺` as an `A_max`-algebra through `A_max → B⁺_max → B_dR⁺`.

For a finite `A_max`-module `M` with an `A_max`-linear map `O : M → B_dR⁺` and `e ∈ A_max` with
nonzero image in `B_dR⁺`, there is `κ ∈ B_dR⁺` with `θ κ ≠ 0` such that `θ (κ z)` lies in `A`
whenever `e z` lies in the image of `O`. Writing `e = ξ ^ m δ` with `δ` a unit, a single power
`p ^ c` moves the image of `O` into `A_max + ξ ^ (m + 1) B_dR⁺`; the `A_max`-part of `p ^ c e z` is
then divisible by `ξ ^ m` in `B⁺_max`, and `p ^ (2 m)` times the quotient lies in `A_max`. One may
take `κ = p ^ (2 m + c) δ`.

## Main results

* `TauCeti.Perfectoid.AMax.exists_xi_pow_dvd_natCast_pow_mul_sub_toBDeRhamPlus`: every element of
  `B_dR⁺` has a `p`-power multiple congruent modulo `ξ ^ n` to an element of `A_max`.
* `TauCeti.Perfectoid.AMax.exists_toBDeRhamPlus_xi_pow_mul_eq_natCast_pow_mul`: dividing an element
  of `A_max` by `ξ ^ m` in `B_dR⁺` leaves `A_max` by at most the denominator `p ^ (2 m)`.
* `TauCeti.Perfectoid.AMax.exists_fontaineThetaBDeRhamPlus_mul_mem_range`: the multiplier `κ` with
  `θ κ ≠ 0` and `θ (κ z) ∈ A` whenever `e • z` lies in the image of `O`.

## Provenance

Adapted from `New.Period.exists_norm_thetaBdR_mul_le` in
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

end Approximation

/-- Let `B_dR⁺` be a discrete valuation ring whose maximal ideal is the kernel of `θ`, viewed as an
`A_max`-algebra through `B⁺_max`. For a finite `A_max`-module `M`, an `A_max`-linear map
`O : M → B_dR⁺` and `e ∈ A_max` with nonzero image in `B_dR⁺`, there is `κ ∈ B_dR⁺` with `θ κ ≠ 0`
such that `θ (κ z) ∈ A[1/p]` lies in the image of `A` whenever `e • z` lies in the image of `O`. -/
theorem exists_fontaineThetaBDeRhamPlus_mul_mem_range
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ span {(p : WittVector p (PreTilt A p))})
      (xi p ε))
    (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})
    [IsDomain (BDeRhamPlus A p)] [IsDiscreteValuationRing (BDeRhamPlus A p)]
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus A p) =
      RingHom.ker (fontaineThetaBDeRhamPlus A p))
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
  set ι := BMaxPlus.toBDeRhamPlus p hξ hker
  set ξ := TauCeti.toBDeRhamPlus A p (xi p ε)
  have hθ := PreTilt.fontaineTheta_xi_eq_zero_of_ker hker
  have hsmul (k : ℕ) (b : BDeRhamPlus A p) :
      (p : AMax p ε) ^ k • b = (p : BDeRhamPlus A p) ^ k * b := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  -- `ξ` is a uniformizer, so `e = ξ ^ m δ` with `δ` a unit
  have hirr : Irreducible ξ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ξ).mpr
    (hmax.trans (ker_fontaineThetaBDeRhamPlus_eq_span A p hker))
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible he hirr
  obtain ⟨δ, hδ⟩ := hm.symm
  -- `N = A_max + ξ ^ (m + 1) B_dR⁺`; by finite generation, one power `p ^ c` moves the image of
  -- `O` into `N`
  let N : Submodule (AMax p ε) (BDeRhamPlus A p) :=
    LinearMap.range (Algebra.linearMap (AMax p ε) (BDeRhamPlus A p)) ⊔
      (span {ξ ^ (m + 1)}).restrictScalars (AMax p ε)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ x, (p : AMax p ε) ^ c • O x ∈ N := by
    have happrox (b : BDeRhamPlus A p) : ∃ l : ℕ, (p : AMax p ε) ^ l • b ∈ N := by
      obtain ⟨l, a, ha⟩ := exists_xi_pow_dvd_natCast_pow_mul_sub_toBDeRhamPlus hξ hker (m + 1) b
      refine ⟨l, Submodule.mem_sup.mpr ⟨_, ⟨a, rfl⟩, _, mem_span_singleton.mpr ha, ?_⟩⟩
      rw [Algebra.linearMap_apply, halg, hsmul, add_sub_cancel]
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := AMax p ε) (M := M)
    choose l hl using fun x ↦ happrox (O x)
    refine ⟨s.sup l, fun x ↦ ?_⟩
    have hx : x ∈ Submodule.span (AMax p ε) (s : Set M) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rw [← Nat.sub_add_cancel (Finset.le_sup hx), pow_add, mul_smul]
      exact N.smul_mem _ (hl x)
    | zero => simp
    | add x y _ _ hx hy => simpa [smul_add] using N.add_mem hx hy
    | smul a x _ hx => simpa [smul_comm _ a] using N.smul_mem a hx
  have hpu : IsUnit (p : BDeRhamPlus A p) := by
    simpa using (BMaxPlus.isUnit_natCast p ε).map ι
  refine ⟨(p : BDeRhamPlus A p) ^ (2 * m + c) * δ, fun h ↦ ?_, fun z ⟨x, hx⟩ ↦ ?_⟩
  · exact IsLocalRing.notMem_maximalIdeal.mpr ((hpu.pow (2 * m + c)).mul δ.isUnit)
      (by rwa [hmax, RingHom.mem_ker])
  -- `p ^ c e z = a + ξ ^ (m + 1) v`, so `a = ξ ^ m (p ^ c δ z - ξ v)`
  obtain ⟨_, ⟨a, rfl⟩, _, hw, hsum⟩ := Submodule.mem_sup.mp (hc x)
  obtain ⟨v, rfl⟩ := mem_span_singleton.mp ((Submodule.restrictScalars_mem _ _ _).mp hw)
  rw [Algebra.linearMap_apply, hx, hsmul, Algebra.smul_def, ← hδ] at hsum
  have ha : ι (algebraMap (AMax p ε) (BMaxPlus p ε) a) =
      ξ ^ m * ((p : BDeRhamPlus A p) ^ c * δ * z - ξ * v) := by
    rw [← halg]
    linear_combination hsum
  -- `p ^ (2 m) (p ^ c δ z - ξ v)` is the image of some `a' ∈ A_max`, and `θ` kills `ξ`
  obtain ⟨a', ha'⟩ := exists_toBDeRhamPlus_xi_pow_mul_eq_natCast_pow_mul hξ hker ⟨_, ha⟩
  rw [ha, mul_left_comm] at ha'
  have hκz : (p : BDeRhamPlus A p) ^ (2 * m + c) * δ * z =
      ι (algebraMap (AMax p ε) (BMaxPlus p ε) a') + ξ * ((p : BDeRhamPlus A p) ^ (2 * m) * v) := by
    rw [mul_left_cancel₀ (pow_ne_zero m hirr.ne_zero) ha']
    ring
  refine ⟨AMax.theta p ε hξ hθ a', ?_⟩
  rw [hκz, map_add, map_mul, BMaxPlus.fontaineThetaBDeRhamPlus_toBDeRhamPlus p hξ hker hθ,
    BMaxPlus.theta_algebraMap, fontaineThetaBDeRhamPlus_toBDeRhamPlus, hθ, map_zero, zero_mul,
    add_zero]

end TauCeti.Perfectoid.AMax
