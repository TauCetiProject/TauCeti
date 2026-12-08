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
import TauCeti.RingTheory.Ideal.ApproxKernel

/-!
# Fontaine's map `θ` on `B⁺_max`: surjectivity and kernel

Let `S` be a perfect ring of characteristic `p` and `ε : S`, with `ξ = xi p ε`, `μ = mu p ε` and
`A_max = AMax p ε`, `B⁺_max = BMaxPlus p ε`. This file proves that `W(S)` approximates `A_max` and
`B⁺_max` modulo multiples of divisors of `ξ - p b`, and deduces the structure of Fontaine's map
`θ : B⁺_max → A[1/p]` when `S = A♭`.

## Main results

* `TauCeti.Perfectoid.xi_dvd_of_xi_dvd_natCast_mul`: if `ξ` is regular modulo `p` in `W(S)`, then
  `ξ ∣ p c` implies `ξ ∣ c`.
* `TauCeti.Perfectoid.AMax.exists_eq_aeval_add_natCast_mul`: modulo `p`, every element of `A_max`
  is a polynomial in `ξ / p` with coefficients in `W(S)`.
* `TauCeti.Perfectoid.AMax.exists_eq_algebraMap_add_xiDivP_sub_mul`:
  `A_max = W(S) + (ξ / p - b) A_max` for every `b ∈ W(S)`.
* `TauCeti.Perfectoid.AMax.exists_natCast_pow_mul_eq_algebraMap_add`: if `ν ∣ ξ - p b` in `W(S)`,
  then `p ^ n y ∈ W(S) + ν ^ n A_max` for every `y ∈ A_max`.
* `TauCeti.Perfectoid.AMax.exists_natCast_sq_mul_eq_algebraMap_add_mu_mul`: `p ^ 2 A_max` lies in
  `W(S) + μ A_max`.
* `TauCeti.Perfectoid.BMaxPlus.isUnit_natCast`,
  `TauCeti.Perfectoid.BMaxPlus.exists_natCast_pow_mul_eq_algebraMap_add_mu_mul`: `p` is a unit of
  `B⁺_max`, and every `y ∈ B⁺_max` has a multiple `p ^ n y` in `W(S) + μ B⁺_max`.
* `TauCeti.Perfectoid.BMaxPlus.theta_algebraMap_wittVector`: on `W(A♭)`, `θ` is Fontaine's map.
* `TauCeti.Perfectoid.BMaxPlus.theta_surjective`: `θ : B⁺_max → A[1/p]` is surjective when
  Fontaine's map `W(A♭) → A` is.
* `TauCeti.Perfectoid.BMaxPlus.ker_theta`: the kernel of `θ` on `B⁺_max` is `ξ B⁺_max` when the
  kernel of Fontaine's map on `W(A♭)` is `ξ W(A♭)`.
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
`RingHom.dvd_of_forall_iterate_map_eq_zero`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
-/

public section

open _root_.WittVector Polynomial

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- If `ξ` is regular modulo `p` in `W(S)`, then `ξ ∣ p c` implies `ξ ∣ c`. -/
theorem xi_dvd_of_xi_dvd_natCast_mul {ε : S}
    (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))
    {c : WittVector p S} (h : xi p ε ∣ p * c) : xi p ε ∣ c := by
  obtain ⟨d, hd⟩ := h
  -- `ξ d ∈ (p)`, so `d = p d'` by `hξ`, and `p` cancels
  have hd₀ : Ideal.Quotient.mk (Ideal.span {(p : WittVector p S)}) d = 0 := hξ (by
    dsimp only
    rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← hd,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  obtain ⟨d', rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hd₀)
  exact ⟨d', WittVector.isRegular_natCast.left (by linear_combination hd)⟩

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

end AMax

namespace BMaxPlus

/-- `p` is a unit of `B⁺_max = A_max[1/p]`. -/
theorem isUnit_natCast (ε : S) : IsUnit (p : BMaxPlus p ε) := by
  simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := BMaxPlus p ε)
    (p : AMax p ε)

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

end BMaxPlus

namespace BMaxPlus

section Theta

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  (ε : PreTilt A p)
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
    (xi p ε))
  (hθ : fontaineTheta A p (xi p ε) = 0)

/-- On `W(A♭)`, `BMaxPlus.theta` is Fontaine's map followed by `A → A[1/p]`. -/
@[simp]
theorem theta_algebraMap_wittVector (a : WittVector p (PreTilt A p)) :
    theta p ε hξ hθ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap A (Localization.Away (p : A)) (fontaineTheta A p a) := by
  rw [IsScalarTower.algebraMap_apply _ (AMax p ε), theta_algebraMap, AMax.theta_algebraMap]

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
    have hdvd : xi p ε ∣ (p : WittVector p (PreTilt A p)) ^ k * a :=
      (hker' _).mp (by simpa only [map_mul, map_pow, map_natCast] using hk)
    clear hk
    induction k with
    | zero => simpa using hdvd
    | succ k ih =>
      exact ih (xi_dvd_of_xi_dvd_natCast_mul p hξ (by rwa [pow_succ', mul_assoc] at hdvd))
  · rw [RingHom.comp_apply, (hker' a).mpr ha, map_zero]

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
      AMax.frobenius_algebraMap, ← IsScalarTower.algebraMap_apply, RingEquiv.coe_toRingHom]
  · simpa only [map_natCast] using isUnit_natCast p ε
  · -- `φ ^ r μ = xiTilde_r μ` and `θ μ = θ ξ θ (φ⁻¹ μ) = 0`
    have h := iterate_frobeniusEquiv_mu_eq_xiTildeLevel_mul p ε (s j)
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at h ⊢
    rw [h, mu_eq_xi_mul_frobeniusEquiv_symm p ε]
    simp only [map_mul, hθ, zero_mul, mul_zero, map_zero]

end Theta

end BMaxPlus

end TauCeti.Perfectoid
