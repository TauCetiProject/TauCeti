/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta

import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# The Hodge filtration and Frobenius-shifted embeddings into `B_dR`

For a `p`-adically complete ring `R` with `¬IsUnit (p : R)`, we define `toBDeRhamPlus`, its
Frobenius-shifted variants `shiftedToBDeRhamPlus` and `shiftedToBDeRham`, and the Hodge filtration
`bDeRhamFil ht n = tⁿ · BDeRhamPlus R p` on `BDeRham R p`. When `ker (fontaineTheta R p) = (ξ)`,
`ξ` generates `ker (fontaineThetaBDeRhamPlus R p)` and becomes a unit in `BDeRham R p`; the
filtration depends only on the associate class of `t`, is antitone and multiplicative, detects
`φᵃ(ξ) ∣ r` via `Fil¹`, and sends `r` with `φᵃ(ξ) ∤ r` to a unit of `BDeRhamPlus R p` when
`BDeRhamPlus R p` is local with maximal ideal `ker (fontaineThetaBDeRhamPlus R p)`.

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

/-- The canonical ring homomorphism `W(R♭) →+* BDeRhamPlus R p`. -/
noncomputable def toBDeRhamPlus : WittVector p (PreTilt R p) →+* BDeRhamPlus R p :=
  (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)).comp
    (algebraMap (WittVector p (PreTilt R p)) (Localization.Away (p : WittVector p (PreTilt R p))))

@[simp]
theorem fontaineThetaBDeRhamPlus_toBDeRhamPlus (x : WittVector p (PreTilt R p)) :
    fontaineThetaBDeRhamPlus R p (toBDeRhamPlus R p x) =
      algebraMap R (Localization.Away (p : R)) (fontaineTheta R p x) :=
  (fontaineThetaBDeRhamPlus_of R p _).trans (by simp [fontaineThetaInvertP, Localization.awayLift])

/-- A generator `ξ` of `ker (fontaineTheta R p)` generates `ker (fontaineThetaBDeRhamPlus R p)`. -/
theorem ker_fontaineThetaBDeRhamPlus_eq_span {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) :
    RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {toBDeRhamPlus R p ξ} := by
  let a : Localization.Away (p : WittVector p (PreTilt R p)) := algebraMap _ _ ξ
  have hI : RingHom.ker (fontaineThetaInvertP R p) = span {a} := by
    rw [ker_fontaineThetaInvertP, hξ, map_span, Set.image_singleton]
  have hmap := congrArg (Ideal.map (algebraMap _ (BDeRhamPlus R p))) hI
  rw [map_span, Set.image_singleton] at hmap
  exact (ker_fontaineThetaBDeRhamPlus R p).trans
    ((AdicCompletion.ker_evalOneₐ_eq_map _ (hI ▸ Submodule.fg_span_singleton _)).trans hmap)

/-- A generator `ξ` of `ker (fontaineTheta R p)` becomes a unit in `BDeRham R p`. -/
theorem isUnit_algebraMap_toBDeRhamPlus {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) :
    IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) (toBDeRhamPlus R p ξ)) := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  let M : Submonoid (BDeRhamPlus R p) :=
    Submonoid.closure (AdicCompletion.of I _ '' {a | I = span {a}})
  let a : Localization.Away (p : WittVector p (PreTilt R p)) := algebraMap _ _ ξ
  have hI : I = span {a} := by
    dsimp [I]; rw [ker_fontaineThetaInvertP, hξ, map_span, Set.image_singleton]
  have : IsLocalization M (BDeRham R p) := inferInstanceAs (IsLocalization M (Localization M))
  exact IsLocalization.map_units (BDeRham R p)
    (⟨toBDeRhamPlus R p ξ, Submonoid.subset_closure ⟨a, hI, rfl⟩⟩ : M)

/-- The `a`-fold Frobenius-shifted embedding `W(R♭) →+* BDeRhamPlus R p`, `x ↦ φ⁻ᵃ(x)`. -/
noncomputable def shiftedToBDeRhamPlus (a : ℕ) : WittVector p (PreTilt R p) →+* BDeRhamPlus R p :=
  (toBDeRhamPlus R p).comp (WittVector.frobeniusEquiv p (PreTilt R p) ^ a).symm.toRingHom

/-- The `a`-fold Frobenius-shifted embedding `W(R♭) →+* BDeRham R p`, `x ↦ φ⁻ᵃ(x)`. -/
noncomputable def shiftedToBDeRham (a : ℕ) : WittVector p (PreTilt R p) →+* BDeRham R p :=
  (algebraMap (BDeRhamPlus R p) (BDeRham R p)).comp (shiftedToBDeRhamPlus R p a)

@[simp]
theorem fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus (a : ℕ) (x : WittVector p (PreTilt R p)) :
    fontaineThetaBDeRhamPlus R p (shiftedToBDeRhamPlus R p a x) =
      algebraMap R (Localization.Away (p : R)) (TauCeti.WittVector.fontaineThetaShifted R p a x) :=
  (fontaineThetaBDeRhamPlus_toBDeRhamPlus R p _).trans <|
    congrArg _ (TauCeti.WittVector.fontaineThetaShifted_apply a x).symm

section Filtration
variable {R p} {t : BDeRhamPlus R p} (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))

/-- The `n`-th step `tⁿ · BDeRhamPlus R p` of the Hodge filtration on `BDeRham R p`. -/
noncomputable def bDeRhamFil (n : ℤ) : Submodule (BDeRhamPlus R p) (BDeRham R p) :=
  Submodule.span (BDeRhamPlus R p) {((ht.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p)}

/-- Associated uniformizers define the same Hodge filtration on `BDeRham R p`. -/
theorem bDeRhamFil_eq_of_associated {t' : BDeRhamPlus R p}
    (ht' : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t'))
    (h : Associated t t') (n : ℤ) : bDeRhamFil ht n = bDeRhamFil ht' n := by
  obtain ⟨u, rfl⟩ := h
  have hunit : ht'.unit = Units.map (algebraMap (BDeRhamPlus R p) (BDeRham R p)) u * ht.unit := by
    ext; simp [IsUnit.unit_spec, mul_comm]
  have hu : ((ht'.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p) =
      ((u ^ n : (BDeRhamPlus R p)ˣ) : BDeRhamPlus R p) •
        ((ht.unit ^ n : (BDeRham R p)ˣ) : BDeRham R p) := by
    rw [hunit, mul_zpow, Units.val_mul, Algebra.smul_def, ← map_zpow]; rfl
  rw [bDeRhamFil, bDeRhamFil, hu, Submodule.span_singleton_smul_eq (u ^ n).isUnit]

/-- The Hodge filtration is decreasing: `Filⁿ ≤ Filᵐ` for `m ≤ n`. -/
theorem bDeRhamFil_anti : Antitone (bDeRhamFil ht) := by
  refine antitone_int_of_succ_le fun k x hx ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact Submodule.mem_span_singleton.mpr ⟨y * t, by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc, zpow_add_one, Units.val_mul,
      ht.unit_spec, mul_comm (algebraMap _ _ t)]⟩

/-- The Hodge filtration is multiplicative: `Filᵐ · Filⁿ ⊆ Filᵐ⁺ⁿ`. -/
theorem mul_mem_bDeRhamFil {m n : ℤ} {x y : BDeRham R p}
    (hx : x ∈ bDeRhamFil ht m) (hy : y ∈ bDeRhamFil ht n) : x * y ∈ bDeRhamFil ht (m + n) := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact Submodule.mem_span_singleton.mpr ⟨a * b, by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, zpow_add, Units.val_mul]
    ring⟩

/-- When `BDeRhamPlus R p → BDeRham R p` is injective, `y ∈ Fil^M` iff `t ^ M ∣ y`. -/
theorem algebraMap_mem_bDeRhamFil_nat_iff
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p))) (M : ℕ)
    (y : BDeRhamPlus R p) :
    algebraMap (BDeRhamPlus R p) (BDeRham R p) y ∈ bDeRhamFil ht M ↔ t ^ M ∣ y := by
  rw [bDeRhamFil, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hinj ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rw [← hc, Algebra.smul_def, map_mul, map_pow, mul_comm, zpow_natCast, Units.val_pow_eq_pow_val,
      ht.unit_spec]
  · rw [hc, Algebra.smul_def, map_mul, map_pow, mul_comm, zpow_natCast, Units.val_pow_eq_pow_val,
      ht.unit_spec]
end Filtration

section Shifted
variable {R p} {ξ : WittVector p (PreTilt R p)}

/-- When `ker (fontaineTheta R p) = (ξ)`, `p ∈ R⁰`, and `BDeRhamPlus R p → BDeRham R p` is
injective, `ι_a(r) ∈ Fil¹` iff `φᵃ(ξ) ∣ r`. -/
theorem shiftedToBDeRham_mem_bDeRhamFil_one_iff
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) (hp : (p : R) ∈ R⁰)
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p)))
    (a : ℕ) (r : WittVector p (PreTilt R p)) :
    shiftedToBDeRham R p a r ∈ bDeRhamFil (isUnit_algebraMap_toBDeRhamPlus R p hξ) 1 ↔
      (WittVector.frobeniusEquiv p (PreTilt R p) ^ a) ξ ∣ r := by
  have hloc := IsLocalization.injective (Localization.Away (p : R)) (Submonoid.powers_le.mpr hp)
  rw [shiftedToBDeRham, RingHom.comp_apply, ← Nat.cast_one,
    algebraMap_mem_bDeRhamFil_nat_iff _ hinj 1, pow_one, ← Ideal.mem_span_singleton,
    ← ker_fontaineThetaBDeRhamPlus_eq_span R p hξ, RingHom.mem_ker,
    fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus, ← map_zero (algebraMap R _), hloc.eq_iff,
    TauCeti.WittVector.frobeniusEquiv_pow_dvd_iff_fontaineThetaShifted_eq_zero hξ]

/-- If `BDeRhamPlus R p` is local with maximal ideal `ker (fontaineThetaBDeRhamPlus R p)` and
`φᵃ(ξ) ∤ r`, then `shiftedToBDeRhamPlus R p a r` is a unit of `BDeRhamPlus R p`. -/
theorem isUnit_shiftedToBDeRhamPlus_of_not_frobeniusEquiv_pow_dvd
    [IsLocalRing (BDeRhamPlus R p)] (hξ : RingHom.ker (fontaineTheta R p) = span {ξ})
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus R p) =
      RingHom.ker (fontaineThetaBDeRhamPlus R p)) (hp : (p : R) ∈ R⁰) {a : ℕ}
    {r : WittVector p (PreTilt R p)} (hr : ¬(WittVector.frobeniusEquiv p (PreTilt R p) ^ a) ξ ∣ r) :
    IsUnit (shiftedToBDeRhamPlus R p a r) := by
  have hloc := IsLocalization.injective (Localization.Away (p : R)) (Submonoid.powers_le.mpr hp)
  rw [← IsLocalRing.notMem_maximalIdeal, hmax, RingHom.mem_ker,
    fontaineThetaBDeRhamPlus_shiftedToBDeRhamPlus, ← map_zero (algebraMap R _), hloc.eq_iff,
    ← TauCeti.WittVector.frobeniusEquiv_pow_dvd_iff_fontaineThetaShifted_eq_zero hξ]
  exact hr
end Shifted

end TauCeti
