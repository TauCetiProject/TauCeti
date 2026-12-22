/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta

/-!
# The `t`-adic filtration and Frobenius-shifted ring homomorphisms into `B_dR`

For a `p`-adically complete ring `R` with `¬IsUnit (p : R)`, we define the `a`-fold
Frobenius-shifted ring homomorphisms `shiftedToBDeRhamPlus` and `shiftedToBDeRham` from `W(R♭)` into
`BDeRhamPlus R p` and `BDeRham R p`, together with the `t`-adic filtration
`bDeRhamFil ht n = tⁿ · BDeRhamPlus R p` on `BDeRham R p` for any `t : BDeRhamPlus R p` that
becomes a unit in `BDeRham R p`. When `t` generates `ker (fontaineThetaBDeRhamPlus R p)` (for
instance `t = toBDeRhamPlus R p ξ` when `ker (fontaineTheta R p) = (ξ)`), `bDeRhamFil ht` is the
Hodge filtration on `BDeRham R p`. The filtration depends only on the associate class of `t`, is
antitone and multiplicative, detects `φᵃ(ξ) ∣ r` via `Fil¹`, and sends `r` with `φᵃ(ξ) ∤ r` to a
unit of `BDeRhamPlus R p` when `BDeRhamPlus R p` is local with maximal ideal
`ker (fontaineThetaBDeRhamPlus R p)`.

## Provenance

Adapted from `New.Period.hodgeFil` (`src/Lib/PadicHodge/TateSen.lean`) and `New.Lift.phiInvToBdR`,
`phiInvToBdR_mem_hodgeFil_one_iff`, `mul_mem_hodgeFil_iff_of_not_frobE_dvd`
(`src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to Mathlib's native `BDeRhamPlus`/`BDeRham`.
-/

public section

open Ideal WittVector
open scoped nonZeroDivisors

namespace TauCeti

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- The `a`-fold Frobenius-shifted ring homomorphism `W(R♭) →+* BDeRhamPlus R p`, `x ↦ φ⁻ᵃ(x)`. -/
noncomputable def shiftedToBDeRhamPlus (a : ℕ) : WittVector p (PreTilt R p) →+* BDeRhamPlus R p :=
  (toBDeRhamPlus R p).comp (WittVector.frobeniusEquiv p (PreTilt R p) ^ a).symm.toRingHom

/-- Evaluation of `shiftedToBDeRhamPlus` via `toBDeRhamPlus` and `φ⁻ᵃ`. -/
theorem shiftedToBDeRhamPlus_apply (a : ℕ) (x : WittVector p (PreTilt R p)) :
    shiftedToBDeRhamPlus R p a x =
      toBDeRhamPlus R p ((WittVector.frobeniusEquiv p (PreTilt R p) ^ a).symm x) :=
  (rfl)

/-- The `a`-fold Frobenius-shifted ring homomorphism `W(R♭) →+* BDeRham R p`, `ι_a = φ⁻ᵃ`. -/
noncomputable def shiftedToBDeRham (a : ℕ) : WittVector p (PreTilt R p) →+* BDeRham R p :=
  (algebraMap (BDeRhamPlus R p) (BDeRham R p)).comp (shiftedToBDeRhamPlus R p a)

/-- Evaluation of `shiftedToBDeRham` via `algebraMap` and `shiftedToBDeRhamPlus`. -/
theorem shiftedToBDeRham_apply (a : ℕ) (x : WittVector p (PreTilt R p)) :
    shiftedToBDeRham R p a x =
      algebraMap (BDeRhamPlus R p) (BDeRham R p) (shiftedToBDeRhamPlus R p a x) :=
  (rfl)

/-- `fontaineThetaBDeRhamPlus` intertwines `shiftedToBDeRhamPlus` with `fontaineThetaShifted`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus (a : ℕ) (x : WittVector p (PreTilt R p)) :
    fontaineThetaBDeRhamPlus R p (shiftedToBDeRhamPlus R p a x) =
      algebraMap R (Localization.Away (p : R))
        (TauCeti.WittVector.fontaineThetaShifted R p a x) := by
  rw [shiftedToBDeRhamPlus_apply, fontaineThetaBDeRhamPlus_toBDeRhamPlus,
    TauCeti.WittVector.fontaineThetaShifted_apply]

section Filtration
variable {R p} {t : BDeRhamPlus R p}
  (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))

/-- The `t`-adic filtration `tⁿ · BDeRhamPlus R p ⊆ BDeRham R p` attached to any element
`t : BDeRhamPlus R p` that becomes a unit in `BDeRham R p`. When `t` generates
`ker (fontaineThetaBDeRhamPlus R p)` (e.g. `t = toBDeRhamPlus R p ξ` for a generator `ξ` of
`ker (fontaineTheta R p)`), this is the Hodge filtration on `BDeRham R p`. -/
noncomputable def bDeRhamFil (n : ℤ) : Submodule (BDeRhamPlus R p) (BDeRham R p) :=
  Submodule.span (BDeRhamPlus R p) {((ht.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p)}

/-- Membership in `bDeRhamFil ht n` is characterized as a `BDeRhamPlus R p`-multiple of `tⁿ`. -/
theorem mem_bDeRhamFil_iff {n : ℤ} {x : BDeRham R p} :
    x ∈ bDeRhamFil ht n ↔
      ∃ y : BDeRhamPlus R p,
        algebraMap (BDeRhamPlus R p) (BDeRham R p) y *
          ((ht.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p) = x := by
  simp only [bDeRhamFil, Submodule.mem_span_singleton, Algebra.smul_def]

/-- Associated elements `t` and `t'` define the same filtration on `BDeRham R p`. -/
theorem bDeRhamFil_eq_of_associated {t' : BDeRhamPlus R p}
    (ht' : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t'))
    (h : Associated t t') (n : ℤ) : bDeRhamFil ht n = bDeRhamFil ht' n := by
  obtain ⟨u, rfl⟩ := h
  have hunit : ht'.unit = Units.map (algebraMap (BDeRhamPlus R p) (BDeRham R p)) u * ht.unit := by
    ext; simp [IsUnit.unit_spec, mul_comm]
  have hu : ((ht'.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p) =
      ((u ^ n : (BDeRhamPlus R p)ˣ) : BDeRhamPlus R p) •
        ((ht.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p) := by
    rw [hunit, mul_zpow, Units.val_mul, Algebra.smul_def, ← map_zpow, Units.coe_map]
    simp
  rw [bDeRhamFil, bDeRhamFil, hu, Submodule.span_singleton_smul_eq (u ^ n).isUnit]

/-- The zeroth filtration piece `bDeRhamFil ht 0` is the image of `BDeRhamPlus R p` in
`BDeRham R p`. -/
@[simp]
theorem bDeRhamFil_zero :
    bDeRhamFil ht 0 = LinearMap.range (Algebra.linearMap (BDeRhamPlus R p) (BDeRham R p)) := by
  ext x
  simp [mem_bDeRhamFil_iff]

/-- The `t`-adic filtration is decreasing: `bDeRhamFil ht n ≤ bDeRhamFil ht m` for `m ≤ n`. -/
theorem bDeRhamFil_antitone : Antitone (bDeRhamFil ht) := by
  refine antitone_int_of_succ_le fun k x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (mem_bDeRhamFil_iff ht).mp hx
  exact (mem_bDeRhamFil_iff ht).mpr ⟨y * t, by
    rw [map_mul, mul_assoc, zpow_add_one, Units.val_mul, ht.unit_spec,
      mul_comm (algebraMap _ _ t)]⟩

/-- The `t`-adic filtration is multiplicative: `Filᵐ · Filⁿ ⊆ Filᵐ⁺ⁿ`. -/
theorem mul_mem_bDeRhamFil {m n : ℤ} {x y : BDeRham R p}
    (hx : x ∈ bDeRhamFil ht m) (hy : y ∈ bDeRhamFil ht n) : x * y ∈ bDeRhamFil ht (m + n) := by
  obtain ⟨a, rfl⟩ := (mem_bDeRhamFil_iff ht).mp hx
  obtain ⟨b, rfl⟩ := (mem_bDeRhamFil_iff ht).mp hy
  exact (mem_bDeRhamFil_iff ht).mpr ⟨a * b, by
    rw [map_mul, zpow_add, Units.val_mul]
    ring⟩

/-- When `BDeRhamPlus R p → BDeRham R p` is injective, `y ∈ bDeRhamFil ht M` iff `t ^ M ∣ y`. -/
theorem algebraMap_mem_bDeRhamFil_nat_iff
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p))) (M : ℕ)
    (y : BDeRhamPlus R p) :
    algebraMap (BDeRhamPlus R p) (BDeRham R p) y ∈ bDeRhamFil ht M ↔ t ^ M ∣ y := by
  have hpow : ((ht.unit ^ (M : ℤ) : (BDeRham R p)ˣ) : BDeRham R p) =
      algebraMap (BDeRhamPlus R p) (BDeRham R p) (t ^ M) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, ht.unit_spec, map_pow]
  rw [mem_bDeRhamFil_iff, hpow]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hinj ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rw [← hc, map_mul, mul_comm]
  · rw [hc, map_mul, mul_comm]

/-- When `t` generates `ker (fontaineThetaBDeRhamPlus R p)` and `BDeRhamPlus R p → BDeRham R p`
is injective, `y ∈ BDeRhamPlus R p` lies in `Fil¹` iff `fontaineThetaBDeRhamPlus R p y = 0`. -/
theorem algebraMap_mem_bDeRhamFil_one_iff_fontaineThetaBDeRhamPlus_eq_zero
    (htker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t})
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p)))
    (y : BDeRhamPlus R p) :
    algebraMap (BDeRhamPlus R p) (BDeRham R p) y ∈ bDeRhamFil ht 1 ↔
      fontaineThetaBDeRhamPlus R p y = 0 := by
  rw [← Nat.cast_one, algebraMap_mem_bDeRhamFil_nat_iff ht hinj 1, pow_one,
    ← Ideal.mem_span_singleton, ← htker, RingHom.mem_ker]
end Filtration

section Shifted
variable {R p} {ξ : WittVector p (PreTilt R p)}

/-- When `ker (fontaineTheta R p) = (ξ)` and `p ∈ R⁰`, `θ(φ⁻ᵃ r) = 0` in `R[1/p]` iff
`φᵃ(ξ) ∣ r`. -/
theorem fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus_eq_zero_iff
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) (hp : (p : R) ∈ R⁰)
    (a : ℕ) (r : WittVector p (PreTilt R p)) :
    fontaineThetaBDeRhamPlus R p (shiftedToBDeRhamPlus R p a r) = 0 ↔
      (WittVector.frobeniusEquiv p (PreTilt R p) ^ a) ξ ∣ r := by
  have hloc := IsLocalization.injective (Localization.Away (p : R)) (Submonoid.powers_le.mpr hp)
  rw [fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus, ← map_zero (algebraMap R _), hloc.eq_iff,
    TauCeti.WittVector.frobeniusEquiv_pow_dvd_iff_fontaineThetaShifted_eq_zero hξ]

/-- When `ker (fontaineTheta R p) = (ξ)`, `p ∈ R⁰`, and `BDeRhamPlus R p → BDeRham R p` is
injective, `ι_a(r) ∈ Fil¹` iff `φᵃ(ξ) ∣ r`. -/
theorem shiftedToBDeRham_mem_bDeRhamFil_one_iff
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) (hp : (p : R) ∈ R⁰)
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p)))
    (a : ℕ) (r : WittVector p (PreTilt R p)) :
    shiftedToBDeRham R p a r ∈ bDeRhamFil (isUnit_algebraMap_toBDeRhamPlus R p hξ) 1 ↔
      (WittVector.frobeniusEquiv p (PreTilt R p) ^ a) ξ ∣ r := by
  rw [shiftedToBDeRham_apply,
    algebraMap_mem_bDeRhamFil_one_iff_fontaineThetaBDeRhamPlus_eq_zero _
      (ker_fontaineThetaBDeRhamPlus_eq_span R p hξ) hinj,
    fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus_eq_zero_iff hξ hp]

/-- If `BDeRhamPlus R p` is local with maximal ideal `ker (fontaineThetaBDeRhamPlus R p)` and
`φᵃ(ξ) ∤ r`, then `shiftedToBDeRhamPlus R p a r` is a unit of `BDeRhamPlus R p`. -/
theorem isUnit_shiftedToBDeRhamPlus_of_not_frobeniusEquiv_pow_dvd
    [IsLocalRing (BDeRhamPlus R p)] (hξ : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p)) (hp : (p : R) ∈ R⁰) {a : ℕ}
    {r : WittVector p (PreTilt R p)} (hr : ¬(WittVector.frobeniusEquiv p (PreTilt R p) ^ a) ξ ∣ r) :
    IsUnit (shiftedToBDeRhamPlus R p a r) := by
  exact (isUnit_iff_fontaineThetaBDeRhamPlus_ne_zero R p hmax _).mpr
    ((fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus_eq_zero_iff hξ hp a r).not.mpr hr)
end Shifted

end TauCeti
