/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Completion
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.SaturatedExtension
import TauCeti.RingTheory.Ideal.Quotient.Ker.OfRepresentatives
import TauCeti.RingTheory.Localization.Away.NatCast.Algebra
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Principal

/-!
# Approximation in the completed maximal period envelope

Let `I` be an ideal of a commutative ring `A` and `Â` the `p`-adic completion of `A[I/p]`. This file
proves that `A` approximates `Â` and `Â[1/p]`.

For every ideal `I`, an element of `Â` is congruent modulo `p ^ n` to an element with a `p`-power
multiple in `A`. If `A` is `p`-adically complete and `ξ` generates `I`, then
`Â = A + (ξ / p - b) Â` for every `b ∈ A`, and consequently `p ^ n Â ⊆ A + ν ^ n Â` for every
divisor `ν` of `ξ - p b`. No regularity of `ξ` is needed.

## Main results

* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.exists_algebraMap_eq_natCast_pow_mul_sub`: density
  of the `p`-saturation of `A` in `Â`, and
  `TauCeti.periodMaxEnvelopeOfIdeal.Completion.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero`:
  an additive map of `Â[1/p]` which keeps `Â` and kills `A` is zero.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.exists_eq_aeval_add_natCast_mul`: modulo `p`, every
  element of `Â` is a polynomial in `ξ / p`.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.exists_eq_algebraMap_add_divP_sub_mul`:
  `Â = A + (ξ / p - b) Â`.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.ker_lift`: `ξ / p` generates the kernel of the
  extension to `Â` of a map with kernel `I`.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.exists_natCast_pow_mul_eq_algebraMap_add`:
  `p ^ n Â ⊆ A + ν ^ n Â`. Such inclusions pass to `Â[1/p]` by
  `TauCeti.periodMaxEnvelopeOfIdeal.Completion.exists_natCast_pow_mul_eq_add_mul_localizationAway`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.Amax.exists_p_pow_mul_eq_add`,
`New.Period.BPlus.exists_Ainf_approx`), generalized from `A_inf` to an ideal of a commutative ring.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
-/

public section

open Ideal Polynomial

namespace TauCeti.periodMaxEnvelopeOfIdeal.Completion

variable {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A}

section Density

/-- Every element of the completion of `A[I/p]` is congruent modulo `p ^ n` to an element with a
`p`-power multiple in the image of `A`. -/
theorem exists_algebraMap_eq_natCast_pow_mul_sub (n : ℕ) (y : Completion p I) :
    ∃ (d : ℕ) (a : A) (w : Completion p I), algebraMap A (Completion p I) a =
      (p : Completion p I) ^ d * (y - (p : Completion p I) ^ n * w) := by
  -- `y` is congruent modulo `p ^ n` to the image of some `y₀ ∈ A[I/p] ⊆ A[1/p]`
  obtain ⟨y₀, w, hw⟩ := AdicCompletion.exists_algebraMap_pow_dvd_sub y n
  rw [map_natCast] at hw
  obtain ⟨⟨a, _, d, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (p : A))
    (y₀ : Localization.Away (p : A))
  refine ⟨d, a, w, ?_⟩
  have h : algebraMap A (periodMaxEnvelopeOfIdeal p I) a = p ^ d * y₀ :=
    Subtype.ext (by simpa [mul_comm] using ha.symm)
  rw [IsScalarTower.algebraMap_apply A (periodMaxEnvelopeOfIdeal p I) (Completion p I), h, map_mul,
    map_pow, map_natCast, ← hw, sub_sub_cancel]

/-- Every `y` in the localization at `p` of the completion `Â` of `A[I/p]` satisfies
`p ^ K y = a + p ^ (K + n) w` for some `K`, `a ∈ A` and `w ∈ Â`. -/
theorem exists_natCast_pow_mul_eq_algebraMap_add_natCast_pow_mul (n : ℕ)
    (y : Localization.Away (p : Completion p I)) :
    ∃ (K : ℕ) (a : A) (w : Completion p I),
      (p : Localization.Away (p : Completion p I)) ^ K * y = algebraMap A _ a +
        (p : Localization.Away (p : Completion p I)) ^ (K + n) *
          algebraMap (Completion p I) _ w := by
  obtain ⟨k, y', hy⟩ := IsLocalization.Away.surj (p : Completion p I) y
  obtain ⟨d, a, w, h⟩ := exists_algebraMap_eq_natCast_pow_mul_sub (k + n) y'
  refine ⟨d + k, a, w, ?_⟩
  have h' := congrArg (algebraMap _ (Localization.Away (p : Completion p I))) h
  simp only [map_pow, map_natCast, map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at h' hy
  linear_combination (p : Localization.Away (p : Completion p I)) ^ d * hy - h'

/-- Let `Â` be the completion of `A[I/p]` and `ν ∈ A`. If `p ^ k Â ⊆ A + ν Â`, then every element of
`Â[1/p]` has a `p`-power multiple in `A + ν Â[1/p]`. -/
theorem exists_natCast_pow_mul_eq_add_mul_localizationAway {ν : A} {k : ℕ}
    (h : ∀ y : Completion p I, ∃ (a : A) (z : Completion p I),
      (p : Completion p I) ^ k * y = algebraMap A _ a + algebraMap A _ ν * z)
    (y : Localization.Away (p : Completion p I)) :
    ∃ (n : ℕ) (a : A) (z : Localization.Away (p : Completion p I)),
      (p : Localization.Away (p : Completion p I)) ^ n * y =
        algebraMap A _ a + algebraMap A _ ν * z := by
  obtain ⟨m, y', hy⟩ := IsLocalization.Away.surj (p : Completion p I) y
  obtain ⟨a, z, hz⟩ := h y'
  refine ⟨k + m, a, algebraMap _ _ z, ?_⟩
  have h := congrArg (algebraMap _ (Localization.Away (p : Completion p I))) hz
  simp only [map_mul, map_add, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply] at h hy
  linear_combination h + (p : Localization.Away (p : Completion p I)) ^ k * hy

/-- **Density vanishing.** Let `Â` be the completion of `A[I/p]`. An additive map of `Â[1/p]` which
keeps the image of `Â` and kills the image of `A` is zero. -/
theorem eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero
    {H : Localization.Away (p : Completion p I) →+ Localization.Away (p : Completion p I)}
    (hmaps : Set.MapsTo H (Set.range (algebraMap (Completion p I) _))
      (Set.range (algebraMap (Completion p I) _)))
    (hH : ∀ a : A, H (algebraMap A _ a) = 0) : H = 0 := by
  let l := (IsScalarTower.toAlgHom A (Completion p I)
    (Localization.Away (p : Completion p I))).toLinearMap
  have := Localization.isLocalizedModule_toAlgHom_awayNatCast A p (Completion p I)
  have : IsHausdorff (span {(p : A)}) (Completion p I) :=
    (IsHausdorff.span_natCast_iff (S := Completion p I) p).mpr inferInstance
  refine IsLocalizedModule.eq_zero_of_mapsTo_range_of_comp_eq_zero_of_natCast (n := p) l l
    (i := Algebra.linearMap A (Completion p I)) (fun x y h ↦ ?_) (fun y ↦ ?_) hmaps (fun a ↦ ?_)
  · simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at h
    exact isSMulRegular_natCast p I h
  · obtain ⟨d, a, w, h⟩ := exists_algebraMap_eq_natCast_pow_mul_sub 1 y
    exact ⟨d, a, w, by simpa [Algebra.smul_def] using h⟩
  · simpa [l, ← IsScalarTower.algebraMap_apply] using hH a

end Density

variable {ξ : I} (hI : I = span {(ξ : A)})

include hI

/-- Let `ξ` generate `I`. Modulo `p`, every element of the completion of `A[I/p]` is a polynomial in
`ξ / p` with coefficients in `A`. -/
theorem exists_eq_aeval_add_natCast_mul (y : Completion p I) :
    ∃ (P : A[X]) (w : Completion p I), y = aeval (divP p I ξ) P + p * w := by
  obtain ⟨y₀, w, hw⟩ := AdicCompletion.exists_algebraMap_pow_dvd_sub y 1
  rw [pow_one, map_natCast] at hw
  obtain ⟨P, rfl⟩ : ∃ P : A[X], aeval (periodMaxEnvelopeOfIdeal.divP p I ξ) P = y₀ := by
    refine (AlgHom.mem_range _).mp ?_
    rw [← Algebra.adjoin_singleton_eq_range_aeval, adjoin_divP_eq_top hI]
    exact Algebra.mem_top
  refine ⟨P, w, ?_⟩
  rw [← algebraMap_divP, aeval_algebraMap_apply]
  exact eq_add_of_sub_eq' hw

section Complete

variable [IsAdicComplete (span {(p : A)}) A]

/-- Let `A` be `p`-adically complete and let `ξ` generate `I`. For every `b ∈ A`, every element of
the completion of `A[I/p]` is of the form `c + (ξ / p - b) w` with `c ∈ A`. -/
theorem exists_eq_algebraMap_add_divP_sub_mul (b : A) (y : Completion p I) :
    ∃ (c : A) (w : Completion p I), y = algebraMap A (Completion p I) c +
      (divP p I ξ - algebraMap A (Completion p I) b) * w := by
  let u : (A × Completion p I) →ₗ[A] Completion p I :=
    (Algebra.linearMap A (Completion p I)).coprod
      (LinearMap.mulLeft A (divP p I ξ - algebraMap A (Completion p I) b))
  have : IsAdicComplete (span {(p : A)}) (Completion p I) :=
    (IsAdicComplete.span_natCast_iff (S := Completion p I) p).mpr inferInstance
  have hM : IsDerivedComplete (span {(p : A)}) (A × Completion p I) :=
    .of_exact LinearMap.inl_injective Function.Exact.inl_snd LinearMap.snd_surjective
      .of_isAdicComplete .of_isAdicComplete
  -- modulo `p`, `x` is a polynomial `P` in `ξ / p`; divide `P` by `X - b`
  have happrox (x : Completion p I) :
      ∃ (m : A × Completion p I) (y : Completion p I), x = u m + (p : A) • y := by
    obtain ⟨P, y, rfl⟩ := exists_eq_aeval_add_natCast_mul hI x
    refine ⟨(P.eval b, aeval (divP p I ξ) (P /ₘ (X - C b))), y, ?_⟩
    have hdiv := congrArg (aeval (divP p I ξ)) (modByMonic_add_div P (X - C b))
    rw [modByMonic_X_sub_C_eq_C_eval, map_add, map_mul, aeval_C, map_sub, aeval_X,
      aeval_C] at hdiv
    simp [u, ← hdiv, Algebra.smul_def]
  obtain ⟨⟨c, w⟩, hcw⟩ := hM.mem_range_of_approx (mem_span_singleton_self _)
    u.toAddMonoidHom (map_smul u _) id happrox y
  exact ⟨c, w, by simpa [u] using hcw.symm⟩

/-- Let `A` be `p`-adically complete and `T` a `p`-adically complete ring without `p`-torsion. Let
`f : A →+* T` have kernel `I`, generated by `ξ`. Then `ξ / p` generates the kernel of the extension
of `f` to the completion of `A[I/p]`. -/
theorem ker_lift {T : Type*} [CommRing T] [IsAdicComplete (span {(p : T)}) T]
    (hp : IsSMulRegular T (p : T)) (f : A →+* T) (hker : RingHom.ker f = I) :
    RingHom.ker (lift hp f (((Ideal.map_eq_bot_iff_le_ker f).mpr hker.ge).trans_le bot_le)) =
      span {divP p I ξ} := by
  have hf := ((Ideal.map_eq_bot_iff_le_ker f).mpr hker.ge).trans_le (bot_le (a := span {(p : T)}))
  have hξ : lift hp f hf (divP p I ξ) = 0 := by
    rw [lift_divP_eq_iff, RingHom.mem_ker.mp (hker.ge ξ.property), mul_zero]
  refine RingHom.ker_eq_of_ker_comp_le_of_exists_sub_mem (algebraMap A (Completion p I)) _
    ((span_singleton_le_iff_mem _).mpr hξ) (fun c hc ↦ ?_) fun y ↦ ?_
  · -- an element of `A` in the kernel lies in `I`, so it is a multiple of `ξ = p (ξ / p)`
    have hcI : c ∈ I := by simpa [RingHom.mem_ker, ← hker] using hc
    obtain ⟨d, rfl⟩ := mem_span_singleton.mp (hI ▸ hcI)
    rw [mem_comap, mem_span_singleton, map_mul, ← natCast_mul_divP]
    exact (dvd_mul_left _ _).mul_right _
  · obtain ⟨c, w, hw⟩ := exists_eq_algebraMap_add_divP_sub_mul hI 0 y
    exact ⟨c, mem_span_singleton.mpr ⟨w, by rw [hw]; simp⟩⟩

variable {ν b : A} (hν : ν ∣ (ξ : A) - p * b)

include hν

/-- Let `A` be `p`-adically complete, let `ξ` generate `I`, and let `ν ∣ ξ - p b`. Then for every
`n` and every `y` in the completion `Â` of `A[I/p]` there are `a ∈ A` and `z ∈ Â` with
`p ^ n y = a + ν ^ n z`. -/
theorem exists_natCast_pow_mul_eq_algebraMap_add (n : ℕ) (y : Completion p I) :
    ∃ (a : A) (z : Completion p I), (p : Completion p I) ^ n * y =
      algebraMap A (Completion p I) a + algebraMap A (Completion p I) ν ^ n * z := by
  obtain ⟨g, hg⟩ := hν
  -- `p (ξ / p - b) = ν g`: each factor `p` turns a remainder modulo `ξ / p - b` into one
  -- modulo `ν`
  have hpX : (p : Completion p I) * (divP p I ξ - algebraMap A (Completion p I) b) =
      algebraMap A (Completion p I) ν * algebraMap A (Completion p I) g := by
    rw [mul_sub, natCast_mul_divP, ← map_natCast (algebraMap A (Completion p I)) p, ← map_mul,
      ← map_sub, hg, map_mul]
  induction n with
  | zero => exact ⟨0, y, by simp⟩
  | succ n ih =>
    obtain ⟨a, z, hz⟩ := ih
    obtain ⟨c, w, rfl⟩ := exists_eq_algebraMap_add_divP_sub_mul hI b z
    refine ⟨p * (a + ν ^ n * c), algebraMap A (Completion p I) g * w, ?_⟩
    rw [pow_succ', mul_assoc, hz, map_mul, map_add, map_mul, map_pow, map_natCast]
    linear_combination (algebraMap A (Completion p I) ν ^ n * w) * hpX

end Complete

end TauCeti.periodMaxEnvelopeOfIdeal.Completion
