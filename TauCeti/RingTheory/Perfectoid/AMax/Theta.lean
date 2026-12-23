/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.SaturatedExtension
import TauCeti.RingTheory.Perfectoid.AMax.Reduction
import TauCeti.RingTheory.Ideal.ApproxKernel
import TauCeti.RingTheory.Regular.PrimePair

/-!
# Fontaine's map `θ` on `B⁺_max`: surjectivity and kernel

Let `S` be a perfect ring of characteristic `p` and `ε : S`, with `ξ = xi p ε`, `μ = mu p ε` and
`A_max = AMax p ε`, `B⁺_max = BMaxPlus p ε`. This file proves that `W(S)` approximates `A_max` and
`B⁺_max` modulo multiples of divisors of `ξ - p b`, and deduces the structure of Fontaine's map
`θ : B⁺_max → A[1/p]` when `S = A♭`.

## Main results

* `TauCeti.Perfectoid.AMax.exists_eq_aeval_add_natCast_mul`: modulo `p`, every element of `A_max`
  is a polynomial in `ξ / p` with coefficients in `W(S)`.
* `TauCeti.Perfectoid.AMax.exists_eq_algebraMap_add_xiDivP_sub_mul`:
  `A_max = W(S) + (ξ / p - b) A_max` for every `b ∈ W(S)`.
* `TauCeti.Perfectoid.AMax.exists_natCast_pow_mul_eq_algebraMap_add`: if `ν ∣ ξ - p b` in `W(S)`,
  then `p ^ n y ∈ W(S) + ν ^ n A_max` for every `y ∈ A_max`.
* `TauCeti.Perfectoid.AMax.exists_algebraMap_eq_natCast_pow_mul_sub`: every element of `A_max` is
  congruent modulo `p ^ n` to an element with a multiple `p ^ d y` in `W(S)`.
* `TauCeti.Perfectoid.AMax.exists_natCast_sq_mul_eq_algebraMap_add_mu_mul`: `p ^ 2 A_max` lies in
  `W(S) + μ A_max`.
* `TauCeti.Perfectoid.BMaxPlus.exists_natCast_pow_mul_eq_algebraMap_add_mu_mul`: every
  `y ∈ B⁺_max` has a multiple `p ^ n y` in `W(S) + μ B⁺_max`.
* `TauCeti.Perfectoid.BMaxPlus.exists_natCast_pow_mul_eq_algebraMap_add_mu_pow_mul`: more
  generally, every `y ∈ B⁺_max` has a multiple `p ^ n y` in `W(S) + μ ^ m B⁺_max`, for every `m`.
* `TauCeti.Perfectoid.BMaxPlus.exists_natCast_pow_mul_eq_algebraMap_add_natCast_pow_mul`: every
  `y ∈ B⁺_max` has a multiple `p ^ K y` in `W(S) + p ^ (K + n) A_max`, for every `n`.
* `TauCeti.Perfectoid.BMaxPlus.isLocalizedModule_toAlgHom`: `A_max → B⁺_max` is the localization
  at the powers of `p`, as a linear map over any ring `R` with `Algebra R A_max`.
* `TauCeti.Perfectoid.BMaxPlus.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero`: an additive map
  of `B⁺_max` that keeps the image of `A_max` and kills the image of `W(S)` is zero.
* `TauCeti.Perfectoid.BMaxPlus.theta_surjective`: `θ : B⁺_max → A[1/p]` is surjective when
  Fontaine's map `W(A♭) → A` is.
* `TauCeti.Perfectoid.BMaxPlus.ker_theta`: the kernel of `θ` on `B⁺_max` is `ξ B⁺_max` when the
  kernel of Fontaine's map on `W(A♭)` is `ξ W(A♭)`.
* `TauCeti.Perfectoid.BMaxPlus.mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors`: if moreover `ξ`
  generates the kernel of Fontaine's map, an element of `B⁺_max` whose image under `θ` is a
  nonzerodivisor of `A[1/p]` is a nonzerodivisor of `B⁺_max`.
* `TauCeti.Perfectoid.BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero`: for `p`-torsion-free
  `A`, if `ν ∈ W(A♭)` divides every `a` with `θ (φ ^ s j a) = 0` for all `j`, then `ν` divides in
  `B⁺_max` every `y` with `θ (φ ^ s j y) = 0` for all `j`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.thetaBPlus_surjective`,
`New.Period.Amax.exists_p_pow_mul_eq_add`, `New.Period.BPlus.exists_Ainf_approx`,
`New.Period.BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero`, `New.Period.thetaBPlus_eq_zero_iff`),
rewritten for `AMax p ε`, the `p`-adic completion of `W(S)[ξ/p] ⊆ W(S)[1/p]`, over an arbitrary
perfect ring `S`. The abstract transfer steps are `RingHom.ker_eq_span_singleton_of_approx` and
`RingHom.dvd_of_forall_iterate_map_eq_zero`. The nonzerodivisor criterion
`BMaxPlus.mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors` is not in the community repository; it
combines `BMaxPlus.ker_theta` with the `ξ`-adic separatedness `BMaxPlus.eq_zero_of_forall_pow_dvd`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
-/

public section

open _root_.WittVector Polynomial

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

namespace AMax

/-- Modulo `p`, every element of `A_max` is a polynomial in `ξ / p` with coefficients in `W(S)`. -/
theorem exists_eq_aeval_add_natCast_mul (ε : S) (z : AMax p ε) :
    ∃ (P : (WittVector p S)[X]) (w : AMax p ε),
      z = aeval (xiDivP p ε) P + (p : AMax p ε) * w := by
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p : AMaxPre p ε)) 1 z
  rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.mem_span_singleton] at hy
  obtain ⟨w, hw⟩ := hy
  have hy : y ∈ Algebra.adjoin (WittVector p S) {AMaxPre.xiDivP p ε} := by
    rw [AMaxPre.adjoin_xiDivP_eq_top]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, rfl⟩ := hy
  refine ⟨P, w, ?_⟩
  rw [← algebraMap_xiDivP, aeval_algebraMap_apply]
  exact eq_add_of_sub_eq' hw

/-- For every `b ∈ W(S)`, every element of `A_max` is `c + (ξ / p - b) w` with `c ∈ W(S)` and
`w ∈ A_max`. -/
theorem exists_eq_algebraMap_add_xiDivP_sub_mul (ε : S) (b : WittVector p S) (z : AMax p ε) :
    ∃ (c : WittVector p S) (w : AMax p ε), z = algebraMap (WittVector p S) (AMax p ε) c +
      (xiDivP p ε - algebraMap (WittVector p S) (AMax p ε) b) * w := by
  let I := Ideal.span {(p : WittVector p S)}
  let u : (WittVector p S × AMax p ε) →ₗ[WittVector p S] AMax p ε :=
    (Algebra.linearMap (WittVector p S) (AMax p ε)).coprod
      (LinearMap.mulLeft (WittVector p S) (xiDivP p ε - algebraMap (WittVector p S) (AMax p ε) b))
  have : IsAdicComplete I (AMax p ε) :=
    (IsAdicComplete.span_natCast_iff (S := AMax p ε) p).mpr inferInstance
  have hM : IsDerivedComplete I (WittVector p S × AMax p ε) :=
    .of_exact LinearMap.inl_injective Function.Exact.inl_snd LinearMap.snd_surjective
      .of_isAdicComplete .of_isAdicComplete
  -- modulo `p`, `x` is a polynomial `P` in `ξ / p`; divide `P` by `X - b`
  have happrox (x : AMax p ε) :
      ∃ (m : WittVector p S × AMax p ε) (y : AMax p ε), x = u m + (p : WittVector p S) • y := by
    obtain ⟨P, y, rfl⟩ := exists_eq_aeval_add_natCast_mul p ε x
    refine ⟨(P.eval b, aeval (xiDivP p ε) (P /ₘ (X - C b))), y, ?_⟩
    have hdiv := congrArg (aeval (xiDivP p ε)) (modByMonic_add_div P (X - C b))
    rw [modByMonic_X_sub_C_eq_C_eval, map_add, map_mul, aeval_C, map_sub, aeval_X,
      aeval_C] at hdiv
    simp [u, ← hdiv, Algebra.smul_def]
  obtain ⟨⟨c, w⟩, hcw⟩ := hM.mem_range_of_approx (Ideal.mem_span_singleton_self _)
    u.toAddMonoidHom (map_smul u _) id happrox z
  exact ⟨c, w, by simpa [u] using hcw.symm⟩

/-- If `ν ∣ ξ - p b` in `W(S)`, then for every `n` and every `y ∈ A_max` there are `a ∈ W(S)` and
`z ∈ A_max` with `p ^ n y = a + ν ^ n z`. -/
theorem exists_natCast_pow_mul_eq_algebraMap_add (ε : S) {ν b : WittVector p S}
    (hν : ν ∣ xi p ε - p * b) (n : ℕ) (y : AMax p ε) :
    ∃ (a : WittVector p S) (z : AMax p ε), (p : AMax p ε) ^ n * y =
      algebraMap (WittVector p S) (AMax p ε) a +
        algebraMap (WittVector p S) (AMax p ε) ν ^ n * z := by
  obtain ⟨g, hg⟩ := hν
  -- `p (ξ / p - b) = ν g`: each factor `p` turns a remainder modulo `ξ / p - b` into one
  -- modulo `ν`
  have hpX : (p : AMax p ε) * (xiDivP p ε - algebraMap (WittVector p S) (AMax p ε) b) =
      algebraMap (WittVector p S) (AMax p ε) ν * algebraMap (WittVector p S) (AMax p ε) g := by
    rw [mul_sub, natCast_mul_xiDivP, ← map_natCast (algebraMap (WittVector p S) (AMax p ε)) p,
      ← map_mul, ← map_sub, hg, map_mul]
  induction n with
  | zero => exact ⟨0, y, by simp⟩
  | succ n ih =>
    obtain ⟨a, z, hz⟩ := ih
    obtain ⟨c, w, rfl⟩ := exists_eq_algebraMap_add_xiDivP_sub_mul p ε b z
    refine ⟨p * (a + ν ^ n * c), algebraMap (WittVector p S) (AMax p ε) g * w, ?_⟩
    rw [pow_succ', mul_assoc, hz, map_mul, map_add, map_mul, map_pow, map_natCast]
    linear_combination (algebraMap (WittVector p S) (AMax p ε) ν ^ n * w) * hpX

/-- Every `y ∈ A_max` satisfies `p ^ 2 y = a + μ z` for some `a ∈ W(S)` and `z ∈ A_max`. -/
theorem exists_natCast_sq_mul_eq_algebraMap_add_mu_mul (ε : S) (y : AMax p ε) :
    ∃ (a : WittVector p S) (z : AMax p ε), (p : AMax p ε) ^ 2 * y =
      algebraMap (WittVector p S) (AMax p ε) a +
        algebraMap (WittVector p S) (AMax p ε) (mu p ε) * z := by
  -- `μ = ξ τ` with `τ = φ⁻¹(μ)`, and `τ ∣ ξ - p`
  set τ := (frobeniusEquiv p S).symm (mu p ε)
  obtain ⟨a₁, z₁, h₁⟩ := exists_natCast_pow_mul_eq_algebraMap_add p ε (ν := τ) (b := 1)
    (by rw [mul_one]; exact frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε) 1 y
  obtain ⟨a₂, z₂, h₂⟩ := exists_natCast_pow_mul_eq_algebraMap_add p ε (ν := xi p ε) (b := 0)
    (by simp) 1 z₁
  refine ⟨p * a₁ + τ * a₂, z₂, ?_⟩
  rw [show mu p ε = xi p ε * τ from mu_eq_xi_mul_frobeniusEquiv_symm p ε]
  simp only [map_add, map_mul, map_natCast]
  rw [pow_one] at h₁ h₂
  linear_combination (p : AMax p ε) * h₁ + algebraMap (WittVector p S) (AMax p ε) τ * h₂

/-- Every element of `A_max` is congruent modulo `p ^ n` to an element with a `p`-power multiple
in the image of `W(S)`. -/
theorem exists_algebraMap_eq_natCast_pow_mul_sub (ε : S) (n : ℕ) (y : AMax p ε) :
    ∃ (d : ℕ) (a : WittVector p S) (w : AMax p ε),
      algebraMap (WittVector p S) (AMax p ε) a =
        (p : AMax p ε) ^ d * (y - (p : AMax p ε) ^ n * w) := by
  -- `y` is congruent modulo `p ^ n` to the image of some `y₀ ∈ W(S)[ξ/p]`
  obtain ⟨y₀, hy₀⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton _) n y
  rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
    Ideal.mem_span_singleton'] at hy₀
  obtain ⟨w, hw⟩ := hy₀
  -- `y₀` lies in `W(S)[1/p]`, so a `p`-power multiple of it lies in `W(S)`
  obtain ⟨⟨a, ⟨_, d, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (p : WittVector p S))
    (y₀ : Localization.Away (p : WittVector p S))
  refine ⟨d, a, w, ?_⟩
  have h : algebraMap (WittVector p S) (AMaxPre p ε) a = (p : AMaxPre p ε) ^ d * y₀ := by
    apply Subtype.ext
    simpa [mul_comm] using ha.symm
  rw [IsScalarTower.algebraMap_apply (WittVector p S) (AMaxPre p ε) (AMax p ε), h, map_mul,
    map_pow, map_natCast, mul_comm ((p : AMax p ε) ^ n) w, hw, sub_sub_cancel]

end AMax

namespace BMaxPlus

/-- Every `y ∈ B⁺_max` has a multiple `p ^ n y` of the form `a + μ z` with `a ∈ W(S)` and
`z ∈ B⁺_max`. -/
theorem exists_natCast_pow_mul_eq_algebraMap_add_mu_mul (ε : S) (y : BMaxPlus p ε) :
    ∃ (n : ℕ) (a : WittVector p S) (z : BMaxPlus p ε), (p : BMaxPlus p ε) ^ n * y =
      algebraMap (WittVector p S) (BMaxPlus p ε) a +
        algebraMap (WittVector p S) (BMaxPlus p ε) (mu p ε) * z := by
  obtain ⟨⟨b, _, m, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (p : AMax p ε)) y
  obtain ⟨a, z, hz⟩ := AMax.exists_natCast_sq_mul_eq_algebraMap_add_mu_mul p ε b
  refine ⟨m + 2, a, algebraMap (AMax p ε) (BMaxPlus p ε) z, ?_⟩
  have h := congrArg (algebraMap (AMax p ε) (BMaxPlus p ε)) hz
  simp only [map_mul, map_add, map_pow, map_natCast,
    ← IsScalarTower.algebraMap_apply] at h hb
  rw [← h, ← hb]
  ring

/-- Every `y ∈ B⁺_max` has, for every `m`, a multiple `p ^ n y` of the form `a + μ ^ m z` with
`a ∈ W(S)` and `z ∈ B⁺_max`. -/
theorem exists_natCast_pow_mul_eq_algebraMap_add_mu_pow_mul (ε : S) (m : ℕ) (y : BMaxPlus p ε) :
    ∃ (n : ℕ) (a : WittVector p S) (z : BMaxPlus p ε), (p : BMaxPlus p ε) ^ n * y =
      algebraMap (WittVector p S) (BMaxPlus p ε) a +
        algebraMap (WittVector p S) (BMaxPlus p ε) (mu p ε) ^ m * z := by
  induction m generalizing y with
  | zero => exact ⟨0, 0, y, by simp⟩
  | succ m ih =>
    obtain ⟨n, a, z, hz⟩ := ih y
    obtain ⟨k, b, w, hw⟩ := exists_natCast_pow_mul_eq_algebraMap_add_mu_mul p ε z
    refine ⟨n + k, p ^ k * a + mu p ε ^ m * b, w, ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast]
    linear_combination (p : BMaxPlus p ε) ^ k * hz +
      algebraMap (WittVector p S) (BMaxPlus p ε) (mu p ε) ^ m * hw

/-- Every `y ∈ B⁺_max` satisfies `p ^ K y = a + p ^ (K + n) w` for some `K`, `a ∈ W(S)` and
`w ∈ A_max`. -/
theorem exists_natCast_pow_mul_eq_algebraMap_add_natCast_pow_mul (ε : S) (n : ℕ)
    (y : BMaxPlus p ε) :
    ∃ (K : ℕ) (a : WittVector p S) (w : AMax p ε),
      (p : BMaxPlus p ε) ^ K * y = algebraMap (WittVector p S) (BMaxPlus p ε) a +
        (p : BMaxPlus p ε) ^ (K + n) * algebraMap (AMax p ε) (BMaxPlus p ε) w := by
  obtain ⟨⟨y', _, k, rfl⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (p : AMax p ε)) y
  obtain ⟨d, a, w, h⟩ := AMax.exists_algebraMap_eq_natCast_pow_mul_sub p ε (k + n) y'
  refine ⟨d + k, a, w, ?_⟩
  have h' := congrArg (algebraMap (AMax p ε) (BMaxPlus p ε)) h
  dsimp only at hy
  simp only [map_pow, map_natCast, map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at h' hy
  rw [h', ← hy]
  ring

/-- `B⁺_max` is the localization of `A_max` at the powers of `p`, as a module over any ring `R`
with an algebra structure on `A_max` (`R` acts on the localization `B⁺_max` through `A_max`). -/
theorem isLocalizedModule_toAlgHom (ε : S) (R : Type*) [CommSemiring R] [Algebra R (AMax p ε)] :
    IsLocalizedModule (Submonoid.powers (p : R))
      (IsScalarTower.toAlgHom R (AMax p ε) (BMaxPlus p ε)).toLinearMap := by
  refine isLocalizedModule_iff_isLocalization.mpr ?_
  rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers, map_natCast]
  infer_instance

/-- **Density vanishing.** An additive map of `B⁺_max` that keeps the image of `A_max` and kills
the image of `W(S)` is zero. -/
theorem eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero (ε : S) {H : BMaxPlus p ε →+ BMaxPlus p ε}
    (hmaps : Set.MapsTo H (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))))
    (hH : ∀ a : WittVector p S, H (algebraMap (WittVector p S) (BMaxPlus p ε) a) = 0) :
    H = 0 := by
  let l := (IsScalarTower.toAlgHom (WittVector p S) (AMax p ε) (BMaxPlus p ε)).toLinearMap
  have := isLocalizedModule_toAlgHom p ε (WittVector p S)
  have : IsAdicComplete (Ideal.span {(p : AMax p ε)}) (AMax p ε) :=
    AdicCompletion.isAdicComplete_span_natCast p
  have : IsHausdorff (Ideal.span {(p : WittVector p S)}) (AMax p ε) :=
    (IsHausdorff.span_natCast_iff (R := WittVector p S) (S := AMax p ε) (M := AMax p ε) p).mpr
      inferInstance
  refine IsLocalizedModule.eq_zero_of_mapsTo_range_of_comp_eq_zero_of_natCast (n := p) l l
    (i := Algebra.linearMap (WittVector p S) (AMax p ε)) (fun x y h ↦ ?_) (fun y ↦ ?_) hmaps
    (fun a ↦ ?_)
  · simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at h
    exact AMax.isSMulRegular_natCast p ε h
  · obtain ⟨d, a, w, h⟩ := AMax.exists_algebraMap_eq_natCast_pow_mul_sub p ε 1 y
    exact ⟨d, a, w, by simpa [Algebra.smul_def] using h⟩
  · simpa [l, ← IsScalarTower.algebraMap_apply] using hH a

end BMaxPlus

namespace BMaxPlus

section Theta

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  (ε : PreTilt A p)
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
    (xi p ε))
  (hθ : fontaineTheta A p (xi p ε) = 0)

/-- `θ : B⁺_max → A[1/p]` is surjective when Fontaine's map `W(A♭) → A` is. -/
theorem theta_surjective (hsurj : Function.Surjective (fontaineTheta A p)) :
    Function.Surjective (theta p ε hξ hθ) := by
  have : IsLocalization.Away (fontaineTheta A p (p : WittVector p (PreTilt A p)))
      (Localization.Away (p : A)) := by
    rw [map_natCast]
    infer_instance
  refine RingHom.surjective_of_surjective_of_isLocalizationAway _
    (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)) (fontaineTheta A p)
    (p := (p : WittVector p (PreTilt A p))) (theta_algebraMap_wittVector p ε hξ hθ) hsurj
    (by simpa only [map_natCast] using isUnit_natCast p ε)

/-- The kernel of `θ : B⁺_max → A[1/p]` is `ξ B⁺_max` when the kernel of Fontaine's map on
`W(A♭)` is `ξ W(A♭)`. -/
theorem ker_theta (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε}) :
    RingHom.ker (theta p ε hξ hθ) =
      Ideal.span {algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (xi p ε)} := by
  have hker' (a : WittVector p (PreTilt A p)) : fontaineTheta A p a = 0 ↔ xi p ε ∣ a := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
  refine RingHom.ker_eq_span_singleton_of_approx _ _
    ((algebraMap A (Localization.Away (p : A))).comp (fontaineTheta A p))
    (theta_algebraMap_wittVector p ε hξ hθ) (p := (p : WittVector p (PreTilt A p))) ?_ ?_
    (fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩) fun y ↦ by
      simpa only [map_natCast] using exists_natCast_pow_mul_eq_algebraMap_add_mu_mul p ε y
  · simpa only [map_natCast] using isUnit_natCast p ε
  · rw [RingHom.comp_apply, (hker' _).mpr ⟨_, mu_eq_xi_mul_frobeniusEquiv_symm p ε⟩, map_zero]
  · -- `θ a` dies in `A[1/p]`, so `p ^ k θ a = 0`, and `ξ ∣ p ^ k a` gives `ξ ∣ a`
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : A)) _ _).mp ha
    exact dvd_of_dvd_pow_mul_of_isSMulRegular_quotient WittVector.isRegular_natCast.left hξ
      ((hker' _).mp (by simpa only [map_mul, map_pow, map_natCast] using hk))
  · rw [RingHom.comp_apply, (hker' a).mpr ha, map_zero]

/-- Let `ξ` generate the kernel of Fontaine's map on `W(A♭)`. An element `u` of `B⁺_max` whose
image under `θ` is a nonzerodivisor of `A[1/p]` is a nonzerodivisor of `B⁺_max`: if `u y = 0`,
then `θ y = 0`, so `ξ ∣ y`, and cancelling `ξ` and repeating shows that every power of `ξ`
divides `y`. -/
theorem mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε}) {u : BMaxPlus p ε}
    (hu : theta p ε hξ hθ u ∈ nonZeroDivisors (Localization.Away (p : A))) :
    u ∈ nonZeroDivisors (BMaxPlus p ε) := by
  set ξ := algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (xi p ε)
  refine mem_nonZeroDivisors_iff_right.mpr fun y hy ↦
    eq_zero_of_forall_pow_dvd p ε hξ 0 fun m ↦ ?_
  rw [mul_zero, sub_zero]
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    obtain ⟨y₁, rfl⟩ : ξ ∣ y := by
      rw [← Ideal.mem_span_singleton, ← ker_theta p ε hξ hθ hker, RingHom.mem_ker]
      exact mem_nonZeroDivisors_iff_right.mp hu _ (by rw [← map_mul, hy, map_zero])
    rw [pow_succ']
    exact mul_dvd_mul_left ξ (ih y₁ (mem_nonZeroDivisors_iff_left.mp
      (algebraMap_xi_mem_nonZeroDivisors p ε hξ) _ (by rw [← mul_assoc, hy])))

/-- Let `ν ∈ W(A♭)` divide every `a` with `θ (φ ^ s j a) = 0` for all `j`, where `φ` is the
Frobenius. If `A` is `p`-torsion-free, then `ν` divides in `B⁺_max` every `y` with
`θ (φ ^ s j y) = 0` for all `j`. -/
theorem dvd_of_forall_theta_iterate_frobenius_eq_zero (hA : (p : A) ∈ nonZeroDivisors A)
    {ν : WittVector p (PreTilt A p)} {s : ℕ → ℕ}
    (hν : ∀ a, (∀ j, fontaineTheta A p ((frobeniusEquiv p (PreTilt A p))^[s j] a) = 0) → ν ∣ a)
    {y : BMaxPlus p ε} (hy : ∀ j, theta p ε hξ hθ ((frobenius p ε)^[s j] y) = 0) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ν ∣ y := by
  have hinj : Function.Injective (algebraMap A (Localization.Away (p : A))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hA)
  refine RingHom.dvd_of_forall_iterate_map_eq_zero _
    (frobeniusEquiv p (PreTilt A p) : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p))
    (frobenius p ε) (fun a ↦ ?_) ((algebraMap A (Localization.Away (p : A))).comp
      (fontaineTheta A p)) (theta p ε hξ hθ) (theta_algebraMap_wittVector p ε hξ hθ)
    (p := (p : WittVector p (PreTilt A p))) (μ := mu p ε) ?_ (fun j ↦ ?_)
    (by simpa only [map_natCast] using exists_natCast_pow_mul_eq_algebraMap_add_mu_mul p ε y)
    (fun a ha ↦ hν a fun j ↦ hinj (by simpa using ha j)) hy
  · rw [IsScalarTower.algebraMap_apply _ (AMax p ε), frobenius_algebraMap,
      AMax.frobenius_algebraMap, ← IsScalarTower.algebraMap_apply, RingHom.coe_coe]
  · simpa only [map_natCast] using isUnit_natCast p ε
  · -- `φ ^ r μ = xiTilde_r μ` and `θ μ = θ ξ θ (φ⁻¹ μ) = 0`
    have h := iterate_frobeniusEquiv_mu_eq_xiTildeLevel_mul p ε (s j)
    simp only [RingHom.comp_apply, RingHom.coe_coe] at h ⊢
    rw [h, mu_eq_xi_mul_frobeniusEquiv_symm p ε]
    simp only [map_mul, hθ, zero_mul, mul_zero, map_zero]

end Theta

end BMaxPlus

end TauCeti.Perfectoid
