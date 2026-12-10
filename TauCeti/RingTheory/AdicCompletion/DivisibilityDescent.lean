/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Algebra.Divisibility.PowCancel
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.AdicCompletion.Principal

/-!
# Divisibility descent in adically complete rings

Divisibility-descent criteria from an extension ring `B` (such as `B⁺`) back to an `I`-adically
complete base ring `R` (such as `A_inf`) via quotient extensions `A →+* R ⧸ (y, p ^ n)`.

## Main results

* `IsAdicComplete.dvd_of_forall_mem_span_pair_pow`: in an `I`-adically complete ring with `p ∈ I`
  and `y ∣ p * x → y ∣ x`, the principal ideal `(y)` is `p`-adically closed:
  `⋂ n, (y, p ^ n) = (y)`.
* `IsAdicComplete.dvd_of_map_dvd`: divisibility descent of `g (f y) ∣ g (f a)` to `y ∣ a` along
  `R → A → B` when `p ∈ I`, `y ∣ p * x → y ∣ x`, `g` is injective, denominators in `B` are cleared
  by powers of `g (f p)`, and each quotient map `R → R ⧸ (y, p ^ n)` extends along `f` to `A`.
* `IsAdicComplete.dvd_of_map_dvd_pow_mul`: the same divisibility descent with an extra factor
  `E ^ k` when `y ∣ E * x → y ∣ x`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.dvd_of_algebraMap_BPlus_dvd`)
and `src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`New.Lift.Chart.dvd_of_dvd_E_pow_mul`).
-/

public section

open scoped Pointwise in
/-- In an `I`-adically complete ring with `p ∈ I`, if `y ∣ p * x → y ∣ x` for every `x`, then the
principal ideal `(y)` is closed for the `p`-adic filtration: `⋂ n, (y, p ^ n) = (y)`. -/
theorem IsAdicComplete.dvd_of_forall_mem_span_pair_pow {R : Type*} [CommRing R]
    {I : Ideal R} [IsAdicComplete I R] {p y a : R} (hp : p ∈ I)
    (hreg : ∀ x, y ∣ p * x → y ∣ x) (hmem : ∀ n : ℕ, a ∈ Ideal.span {y, p ^ n}) : y ∣ a := by
  have hy_top : (y • (⊤ : Submodule R R) : Submodule R R) = Ideal.span {y} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  have : IsAdicComplete (Ideal.span {p}) R := IsAdicComplete.span_singleton_of_mem hp
  have hp_reg : IsSMulRegular (QuotSMulTop y R) p := by
    intro q₁ q₂ h
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    dsimp only at h
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq, hy_top, Ideal.mem_span_singleton] at h
    rw [Submodule.Quotient.eq, hy_top, Ideal.mem_span_singleton]
    exact hreg (x₁ - x₂) (by simpa only [smul_eq_mul, mul_sub] using h)
  have : IsHausdorff (Ideal.span {p}) (QuotSMulTop y R) :=
    (TauCeti.IsDerivedComplete.isAdicComplete_quotSMulTop_of_isSMulRegular
      (TauCeti.IsDerivedComplete.of_isAdicComplete (I := Ideal.span {p})) hp_reg).toIsHausdorff
  have hzero : (Submodule.Quotient.mk a : QuotSMulTop y R) = 0 := by
    refine IsHausdorff.haus' (I := Ideal.span {p}) _ fun n ↦ ?_
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hmem n)
    rw [SModEq.zero]
    have ha : (Submodule.Quotient.mk a : QuotSMulTop y R) = p ^ n • Submodule.Quotient.mk v := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hy_top, Ideal.mem_span_singleton]
      exact ⟨u, by rw [smul_eq_mul, ← huv]; ring⟩
    rw [ha]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self p) n)
      Submodule.mem_top
  simpa only [Submodule.Quotient.mk_eq_zero, hy_top, Ideal.mem_span_singleton] using hzero

/-- Divisibility descent along `R → A → B`: in an `I`-adically complete ring `R` with `p ∈ I` and
`y ∣ p * x → y ∣ x`, if `g` is injective, denominators in `B` are cleared by powers of `g (f p)`,
and each quotient map `R → R ⧸ (y, p ^ n)` extends along `f` to `A`, then `g (f y) ∣ g (f a)`
descends to `y ∣ a`. -/
theorem IsAdicComplete.dvd_of_map_dvd {R A B : Type*} [CommRing R] [CommSemiring A] [CommSemiring B]
    {I : Ideal R} [IsAdicComplete I R] {p y a : R} (hp : p ∈ I) (hreg : ∀ x, y ∣ p * x → y ∣ x)
    (f : R →+* A) (g : A →+* B) (hg : Function.Injective g)
    (hclear : ∀ v : B, ∃ (k : ℕ) (w : A), g (f p) ^ k * v = g w)
    (hlift : ∀ n : ℕ, ∃ F : A →+* R ⧸ Ideal.span {y, p ^ n},
      F.comp f = Ideal.Quotient.mk (Ideal.span {y, p ^ n}))
    (hdvd : g (f y) ∣ g (f a)) : y ∣ a := by
  obtain ⟨v, hv⟩ := hdvd
  obtain ⟨k, w, hw⟩ := hclear v
  have hA : f (p ^ k * a) = f y * w := hg <| by
    simp only [map_mul, map_pow]
    rw [hv, mul_left_comm, hw]
  have hmem : ∀ n : ℕ, p ^ k * a ∈ Ideal.span {y, p ^ n} := fun n ↦ by
    obtain ⟨F, hF⟩ := hlift n
    have hy0 : Ideal.Quotient.mk (Ideal.span {y, p ^ n}) y = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert y _))
    have hF' : ∀ x, F (f x) = Ideal.Quotient.mk (Ideal.span {y, p ^ n}) x := RingHom.congr_fun hF
    exact Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [← hF', hA, map_mul, hF', hy0, zero_mul]
  exact TauCeti.dvd_of_dvd_pow_mul hreg
    (IsAdicComplete.dvd_of_forall_mem_span_pair_pow hp hreg hmem)

/-- Divisibility descent with an extra regular power factor `E ^ k`: under the hypotheses of
`IsAdicComplete.dvd_of_map_dvd` (`p ∈ I`, `y ∣ p * x → y ∣ x`, `g` injective, denominators cleared
by powers of `g (f p)`, and each quotient map `R → R ⧸ (y, p ^ n)` extending along `f` to `A`)
together with `y ∣ E * x → y ∣ x`, `g (f y) ∣ g (f (E ^ k * a))` descends to `y ∣ a`. -/
theorem IsAdicComplete.dvd_of_map_dvd_pow_mul {R A B : Type*} [CommRing R] [CommSemiring A]
    [CommSemiring B] {I : Ideal R} [IsAdicComplete I R] {p y E a : R} {k : ℕ} (hp : p ∈ I)
    (hreg_p : ∀ x, y ∣ p * x → y ∣ x) (hreg_E : ∀ x, y ∣ E * x → y ∣ x)
    (f : R →+* A) (g : A →+* B) (hg : Function.Injective g)
    (hclear : ∀ v : B, ∃ (m : ℕ) (w : A), g (f p) ^ m * v = g w)
    (hlift : ∀ n : ℕ, ∃ F : A →+* R ⧸ Ideal.span {y, p ^ n},
      F.comp f = Ideal.Quotient.mk (Ideal.span {y, p ^ n}))
    (hdvd : g (f y) ∣ g (f (E ^ k * a))) : y ∣ a :=
  TauCeti.dvd_of_dvd_pow_mul hreg_E
    (IsAdicComplete.dvd_of_map_dvd hp hreg_p f g hg hclear hlift hdvd)
