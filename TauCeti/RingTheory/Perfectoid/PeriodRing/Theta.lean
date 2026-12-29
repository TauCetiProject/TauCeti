/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Plus
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Ideal.ApproxKernel
import TauCeti.RingTheory.Localization.Away.NatCast.Map
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Approximation
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Mu.Principal
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Principal
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Reduction
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Level

/-!
# Fontaine's map `θ` on `A_max` and `B⁺_max`: surjectivity and kernel

Let `R` be a `p`-adically complete ring in which `p` is not a unit. In the results on the maps `θ`
on `A_max` and `B⁺_max`, `p` is also a nonzerodivisor of `R`, as in their definition. This file
shows that the extensions of `θ` to `A_max` and `B⁺_max` are surjective when Fontaine's map
`θ : W(R♭) → R` is, and determines their kernels when the kernel of Fontaine's map is principal.

## Main results

* `TauCeti.Perfectoid.AMax.theta_surjective`,
  `TauCeti.Perfectoid.BMaxPlus.theta_surjective`: the extensions are surjective when
  Fontaine's map is.
* `TauCeti.Perfectoid.AMax.ker_theta`,
  `TauCeti.Perfectoid.BMaxPlus.ker_theta`: if `ξ` generates the kernel of Fontaine's map,
  then `ξ / p` generates the kernel on `A_max`, and `ξ` generates the kernel on `B⁺_max`.
* `TauCeti.Perfectoid.BMaxPlus.mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors`: if
  moreover `p, ξ` is weakly regular, then an element of `B⁺_max` whose image under `θ` is a
  nonzerodivisor is a nonzerodivisor.
* `TauCeti.Perfectoid.BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero`: suppose that the
  element `xi p ε` generates the kernel of Fontaine's map for some `ε : R♭`. If
  `ν ∈ W(R♭)` divides every `a` with `θ (φ ^ s j a) = 0` for all `j`, then `ν` divides in `B⁺_max`
  every `y` with `θ (φ ^ s j y) = 0` for all `j`.
  `TauCeti.Perfectoid.BMaxPlus.dvd_of_forall_map_iterate_frobenius_eq_zero` is the same statement
  for any ring homomorphism from `B⁺_max` whose restriction to `W(R♭)` has the kernel of `θ`.
* `TauCeti.Perfectoid.BMaxPlus.exists_ringHom_algebraMap_eq_fontaineTheta`: if `ξ` generates the
  kernel of Fontaine's map and `p, ξ` is weakly regular, Fontaine's map extends to
  `B⁺_max → R[1/p]`, even if `R` has `p`-torsion.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.thetaBPlus_surjective`,
`New.Period.BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero`, `New.Period.thetaBPlus_eq_zero_iff`).

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
-/

public section

open _root_.WittVector TauCeti.periodMaxEnvelopeOfIdeal

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))

/-- `θ : A_max → R` is surjective when Fontaine's map `W(R♭) → R` is. -/
theorem AMax.theta_surjective (hsurj : Function.Surjective (fontaineTheta R p)) :
    Function.Surjective (AMax.theta p hp) := fun r ↦ by
  obtain ⟨w, rfl⟩ := hsurj r
  exact ⟨_, AMax.theta_algebraMap p hp w⟩

/-- If `ξ` generates the kernel of Fontaine's map on `W(R♭)`, then `ξ / p` generates the kernel of
its extension to `A_max`. -/
theorem AMax.ker_theta {ξ : RingHom.ker (fontaineTheta R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = Ideal.span {(ξ : WittVector p (PreTilt R p))}) :
    RingHom.ker (AMax.theta p hp) =
      Ideal.span {Completion.divP p (RingHom.ker (fontaineTheta R p)) ξ} := by
  rw [AMax.theta_def]
  exact Completion.ker_lift hξ hp _ rfl

namespace BMaxPlus

/-- `θ : B⁺_max → R[1/p]` is surjective when Fontaine's map `W(R♭) → R` is. -/
theorem theta_surjective (hsurj : Function.Surjective (fontaineTheta R p)) :
    Function.Surjective (theta p hp) := by
  rw [theta_def]
  exact Localization.awayNatCastMap_surjective p (AMax.theta_surjective p hp hsurj)

/-- If `ξ` generates the kernel of Fontaine's map on `W(R♭)`, then `ξ` generates the kernel of its
extension to `B⁺_max`. -/
theorem ker_theta {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ}) :
    RingHom.ker (theta p hp) =
      Ideal.span {algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) ξ} := by
  let ξ' : RingHom.ker (fontaineTheta R p) := ⟨ξ, hξ ▸ Ideal.mem_span_singleton_self ξ⟩
  rw [theta_def, Localization.ker_awayNatCastMap, AMax.ker_theta p hp (ξ := ξ') hξ, Ideal.map_span,
    Set.image_singleton, IsScalarTower.algebraMap_apply _ (AMax p R) (BMaxPlus p R) ξ,
    ← Completion.natCast_mul_divP p _ ξ', map_mul, map_natCast,
    Ideal.span_singleton_mul_left_unit (isUnit_natCast p R)]

/-- Let `ξ` generate the kernel of Fontaine's map on `W(R♭)`, with `p, ξ` weakly regular. An element
of `B⁺_max` whose image under `θ` is a nonzerodivisor of `R[1/p]` is a nonzerodivisor of `B⁺_max`.
-/
theorem mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})
    (hreg : RingTheory.Sequence.IsWeaklyRegular (WittVector p (PreTilt R p))
      [(p : WittVector p (PreTilt R p)), ξ]) {u : BMaxPlus p R}
    (hu : theta p hp u ∈ nonZeroDivisors (Localization.Away (p : R))) :
    u ∈ nonZeroDivisors (BMaxPlus p R) := by
  -- if `y u = 0`, then `θ y = 0`, so `ξ ∣ y`; cancel `ξ` and repeat
  let ξ' : RingHom.ker (fontaineTheta R p) := ⟨ξ, hξ ▸ Ideal.mem_span_singleton_self ξ⟩
  have hreg₀ := Completion.algebraMap_sub_mem_nonZeroDivisors_localizationAway (ξ := ξ') hξ hreg 0
  rw [mul_zero, sub_zero] at hreg₀
  refine mem_nonZeroDivisors_iff_right.mpr fun y hy ↦
    Completion.eq_zero_of_forall_pow_dvd (ξ := ξ') hξ hreg 0 fun m ↦ ?_
  rw [mul_zero, sub_zero]
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    obtain ⟨y₁, rfl⟩ : algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) ξ ∣ y := by
      rw [← Ideal.mem_span_singleton, ← ker_theta p hp hξ, RingHom.mem_ker]
      exact mem_nonZeroDivisors_iff_right.mp hu _ (by rw [← map_mul, hy, map_zero])
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y₁ (mem_nonZeroDivisors_iff_left.mp hreg₀ _
      (by rw [← mul_assoc]; exact hy)))

omit hp in
/-- Let `ξ` generate the kernel of Fontaine's map on `W(R♭)`, with `p, ξ` weakly regular. Then
Fontaine's map extends to a ring homomorphism `B⁺_max → R[1/p]`. If `p` is a nonzerodivisor of `R`,
the map `θ` on `B⁺_max` is such an extension. -/
theorem exists_ringHom_algebraMap_eq_fontaineTheta {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})
    (hreg : RingTheory.Sequence.IsWeaklyRegular (WittVector p (PreTilt R p))
      [(p : WittVector p (PreTilt R p)), ξ]) :
    ∃ g : BMaxPlus p R →+* Localization.Away (p : R),
      ∀ w, g (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) w) =
        algebraMap R (Localization.Away (p : R)) (fontaineTheta R p w) := by
  have hξ0 : fontaineTheta R p ξ = 0 := RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  refine ⟨Localization.awayNatCastMap p (Completion.liftOfSpanSingleton
    (ξ := ⟨ξ, hξ ▸ Ideal.mem_span_singleton_self ξ⟩) hξ hreg (fontaineTheta R p) 0
      (by simp [hξ0])), fun w ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply _ (AMax p R) (BMaxPlus p R),
    Localization.awayNatCastMap_algebraMap, Completion.liftOfSpanSingleton_algebraMap]

omit hp in
/-- Let `ε : R♭` be such that `ξ = xi p ε` generates the kernel of Fontaine's map on `W(R♭)`, and
let `g` be a ring homomorphism from `B⁺_max` whose restriction to `W(R♭)` has the kernel of
Fontaine's map. Let `ν ∈ W(R♭)` divide every `a` with `θ (φ ^ s j a) = 0` for all `j`, where `φ` is
the Frobenius. Then `ν` divides in `B⁺_max` every `y` with `g (φ ^ s j y) = 0` for all `j`. -/
theorem dvd_of_forall_map_iterate_frobenius_eq_zero {C : Type*} [CommRing C]
    (g : BMaxPlus p R →+* C)
    (hg : ∀ w, g (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) w) = 0 ↔
      fontaineTheta R p w = 0) {ε : PreTilt R p}
    (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {xi p ε})
    {ν : WittVector p (PreTilt R p)} {s : ℕ → ℕ}
    (hν : ∀ a, (∀ j, fontaineTheta R p (WittVector.frobenius^[s j] a) = 0) → ν ∣ a)
    {y : BMaxPlus p R} (hy : ∀ j, g ((frobenius p R)^[s j] y) = 0) :
    algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) ν ∣ y := by
  have hξ : fontaineTheta R p (xi p ε) = 0 :=
    RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self _)
  refine RingHom.dvd_of_forall_iterate_map_eq_zero _ WittVector.frobenius
    (frobenius p R : BMaxPlus p R →+* BMaxPlus p R) (frobenius_algebraMap_wittVector p)
    (g.comp (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R))) g
    (fun _ ↦ rfl) (p := (p : WittVector p (PreTilt R p))) (μ := mu p ε)
    ?_ (fun j ↦ ?_) ?_ (fun a ha ↦ hν a fun j ↦ (hg _).mp (ha j)) hy
  · simpa only [map_natCast] using isUnit_natCast p R
  · -- `φ ^ r μ = xiTilde_r μ` and `θ μ = θ ξ θ (φ⁻¹ μ) = 0`
    have h := iterate_frobeniusEquiv_mu_eq_xiTildeLevel_mul p ε (s j)
    simp only [WittVector.frobeniusEquiv_apply] at h
    rw [RingHom.comp_apply, hg, h, mu_eq_xi_mul_frobeniusEquiv_symm p ε, map_mul, map_mul, hξ,
      zero_mul, mul_zero]
  · simpa only [map_natCast, pow_one] using
      Completion.exists_natCast_pow_mul_eq_add_mu_pow_mul_localizationAway hker 1 y

/-- Let `ε : R♭` be such that `ξ = xi p ε` generates the kernel of Fontaine's map on `W(R♭)`. Let
`ν ∈ W(R♭)` divide every `a` with `θ (φ ^ s j a) = 0` for all `j`, where `φ` is the Frobenius. Then
`ν` divides in `B⁺_max` every `y` with `θ (φ ^ s j y) = 0` for all `j`. -/
theorem dvd_of_forall_theta_iterate_frobenius_eq_zero {ε : PreTilt R p}
    (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {xi p ε})
    {ν : WittVector p (PreTilt R p)} {s : ℕ → ℕ}
    (hν : ∀ a, (∀ j, fontaineTheta R p (WittVector.frobenius^[s j] a) = 0) → ν ∣ a)
    {y : BMaxPlus p R} (hy : ∀ j, theta p hp ((frobenius p R)^[s j] y) = 0) :
    algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) ν ∣ y :=
  have hinj : Function.Injective (algebraMap R (Localization.Away (p : R))) :=
    (IsLocalization.Away.injective_iff_isRegular _).mpr
      (isLeftRegular_iff_isRegular.mp (isLeftRegular_iff.mpr hp))
  dvd_of_forall_map_iterate_frobenius_eq_zero p (theta p hp)
    (fun w ↦ by rw [theta_algebraMap_wittVector, map_eq_zero_iff _ hinj]) hker hν hy

end BMaxPlus

end TauCeti.Perfectoid
