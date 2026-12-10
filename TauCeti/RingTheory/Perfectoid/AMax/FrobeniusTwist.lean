/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
public import TauCeti.RingTheory.Perfectoid.AMax
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt

import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Perfectoid.FontaineTheta
import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Frobenius-twisted `W(S)`-algebra structures on `A_max` and `factorialDvdPowIdeal` quotients

For a perfect ring `S` of characteristic `p` and an element `ε : S`, precomposing the canonical
structure map `W(S) →+* A_max` with the `k`-th iterate of Witt vector Frobenius produces the
Frobenius-twisted ring homomorphism `AMax.frobeniusTwistHom p ε k : W(S) →+* A_max`.

Because `p ∣ ξ` in `A_max`, every element of `(p, ξ) ^ n` in `W(S)` maps to a multiple of `p ^ n`
in `A_max`. In particular, `frobeniusTwistHom p ε k` sends `ξ` into `(p)` and `μ = [ε] - 1` into
`(p ^ (k + 1))` (hence into `(p ^ 3)` once `2 ≤ k`). When `S = PreTilt A p` for a `p`-adically
complete ring `A` with `¬IsUnit (p : A)` and Fontaine's map `θ : W(A♭) →+* A` surjective with
`ker θ ≤ (ξ)`, the composite `W(A♭) → A_max → A_max ⧸ factorialDvdPowIdeal (A_max)` factors
uniquely through `θ` (`AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist`). If moreover `A` is
integral perfectoid and `x ↦ x ^ p` is surjective on `A`, then for any `y : A` with `p ∣ y ^ N`
this quotient map kills `y` whenever `N ≤ p ^ k`.

## Main definitions and results

* `TauCeti.Perfectoid.AMax.natCast_pow_dvd_algebraMap_of_mem_span_pow`,
  `TauCeti.Perfectoid.AMax.natCast_dvd_algebraMap_of_mem_span`: elements of `(p, ξ) ^ n` (resp.
  `(p, ξ)`) in `W(S)` map to multiples of `p ^ n` (resp. `p`) in `A_max`.
* `TauCeti.Perfectoid.AMax.frobeniusTwistHom`: the `k`-fold Frobenius-twisted homomorphism
  `W(S) →+* A_max`, with `frobeniusTwistHom_apply`, `frobeniusTwistHom_eq_iterate_frobenius`,
  `frobeniusTwistHom_zero`, `frobeniusTwistHom_teichmuller`, `frobenius_frobeniusTwistHom`, and
  `frobeniusTwistHom_comm_of_comm`.
* `TauCeti.Perfectoid.AMax.natCast_dvd_frobeniusTwistHom_xi`: `p` divides the image of `ξ` under
  `frobeniusTwistHom p ε k`.
* `TauCeti.Perfectoid.AMax.natCast_pow_dvd_frobeniusTwistHom_mu`: `p ^ (k + 1)` divides the image
  of `μ` under `frobeniusTwistHom p ε k`.
* `TauCeti.Perfectoid.AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist`: the induced ring
  homomorphism `A →+* A_max ⧸ factorialDvdPowIdeal (A_max)` factoring through Fontaine's map `θ`,
  with `toQuotFactorialDvdPowIdealOfFrobeniusTwist_fontaineTheta`,
  `toQuotFactorialDvdPowIdealOfFrobeniusTwist_unique`, and
  `toQuotFactorialDvdPowIdealOfFrobeniusTwist_untilt`.
* `TauCeti.Perfectoid.AMax.toQuotFactorialDvdPowIdealOfFrobeniusTwist_eq_zero_of_dvd_pow`: for
  integral perfectoid `A` with surjective `p`-th power map, if `p ∣ y ^ N` and `N ≤ p ^ k`, then
  `toQuotFactorialDvdPowIdealOfFrobeniusTwist` kills `y`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` (`New.Variety.integersToPdQuotient`,
`New.Variety.integersToPdQuotient_untilt`, `New.Variety.exists_crysPeriodAlgebra`).
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid.AMax

section General

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- Elements of `(p, ξ) ^ n` in `W(S)` map to multiples of `p ^ n` in `A_max`. -/
theorem natCast_pow_dvd_algebraMap_of_mem_span_pow {n : ℕ} {a : WittVector p S}
    (ha : a ∈ Ideal.span {(p : WittVector p S), xi p ε} ^ n) :
    (p : AMax p ε) ^ n ∣ algebraMap (WittVector p S) (AMax p ε) a := by
  have hle : Ideal.span {(p : WittVector p S), xi p ε} ≤
      (Ideal.span {(p : AMax p ε)}).comap (algebraMap (WittVector p S) (AMax p ε)) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
      exact Ideal.subset_span rfl
    · rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton, ← natCast_mul_xiDivP p ε]
      exact dvd_mul_right _ _
  have hpow : Ideal.span {(p : WittVector p S), xi p ε} ^ n ≤
      (Ideal.span {(p : AMax p ε)} ^ n).comap (algebraMap (WittVector p S) (AMax p ε)) :=
    (pow_le_pow_left' hle n).trans (Ideal.le_comap_pow _ n)
  simpa only [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hpow ha

/-- Elements of `(p, ξ)` in `W(S)` map to multiples of `p` in `A_max`. -/
theorem natCast_dvd_algebraMap_of_mem_span {a : WittVector p S}
    (ha : a ∈ Ideal.span {(p : WittVector p S), xi p ε}) :
    (p : AMax p ε) ∣ algebraMap (WittVector p S) (AMax p ε) a := by
  simpa only [pow_one] using
    natCast_pow_dvd_algebraMap_of_mem_span_pow p ε (n := 1) (by simpa only [pow_one] using ha)

/-- The `k`-fold Frobenius-twisted ring homomorphism `W(S) →+* A_max`, sending `a` to
`algebraMap (φ ^ k a)`. -/
noncomputable def frobeniusTwistHom (k : ℕ) : WittVector p S →+* AMax p ε :=
  (algebraMap (WittVector p S) (AMax p ε)).comp ((frobeniusEquiv p S ^ k : _ ≃+* _).toRingHom)

/-- Evaluation of `frobeniusTwistHom p ε k`. -/
@[simp]
theorem frobeniusTwistHom_apply (k : ℕ) (a : WittVector p S) :
    frobeniusTwistHom p ε k a =
      algebraMap (WittVector p S) (AMax p ε) (((frobeniusEquiv p S)^[k]) a) := by
  simp [frobeniusTwistHom]

/-- `frobeniusTwistHom p ε k` agrees with the `k`-th iterate of `AMax.frobenius` applied to
`algebraMap`. -/
theorem frobeniusTwistHom_eq_iterate_frobenius (k : ℕ) (a : WittVector p S) :
    frobeniusTwistHom p ε k a =
      ((frobenius p ε)^[k]) (algebraMap (WittVector p S) (AMax p ε) a) := by
  rw [frobeniusTwistHom_apply]
  exact Function.Semiconj.iterate_right (fun x ↦ (frobenius_algebraMap p ε x).symm) k a

/-- At `k = 0`, `frobeniusTwistHom` is the canonical structure map `W(S) →+* A_max`. -/
@[simp]
theorem frobeniusTwistHom_zero :
    frobeniusTwistHom p ε 0 = algebraMap (WittVector p S) (AMax p ε) := by
  ext a
  simp

-- Not `@[simp]`: `simp` already derives this from `frobeniusTwistHom_apply`,
-- `WittVector.frobeniusEquiv_apply`, `WittVector.iterate_frobenius_teichmuller`, and `map_pow`.
/-- On a Teichmüller lift `[t]`, `frobeniusTwistHom p ε k` evaluates to
`algebraMap [t] ^ p ^ k`. -/
theorem frobeniusTwistHom_teichmuller (k : ℕ) (t : S) :
    frobeniusTwistHom p ε k (teichmuller p t) =
      algebraMap (WittVector p S) (AMax p ε) (teichmuller p t) ^ p ^ k := by
  simp only [frobeniusTwistHom_apply, WittVector.frobeniusEquiv_apply,
    iterate_frobenius_teichmuller, map_pow]

/-- `AMax.frobenius` intertwines `frobeniusTwistHom p ε k` with Witt vector Frobenius. -/
theorem frobenius_frobeniusTwistHom (k : ℕ) (a : WittVector p S) :
    frobenius p ε (frobeniusTwistHom p ε k a) =
      frobeniusTwistHom p ε k (frobeniusEquiv p S a) := by
  simp only [frobeniusTwistHom_apply, frobenius_algebraMap, Function.iterate_succ_apply',
    ← Function.iterate_succ_apply]

/-- Any pair of endomorphisms `(σ, τ)` on `(W(S), A_max)` compatible with `algebraMap` such that
`σ` commutes with Witt vector Frobenius is also intertwined by `frobeniusTwistHom p ε k`. -/
theorem frobeniusTwistHom_comm_of_comm (k : ℕ) {σ : WittVector p S →+* WittVector p S}
    {τ : AMax p ε →+* AMax p ε}
    (hσ : ∀ a, σ (frobeniusEquiv p S a) = frobeniusEquiv p S (σ a))
    (hτ : ∀ a, τ (algebraMap (WittVector p S) (AMax p ε) a) =
      algebraMap (WittVector p S) (AMax p ε) (σ a)) (a : WittVector p S) :
    τ (frobeniusTwistHom p ε k a) = frobeniusTwistHom p ε k (σ a) := by
  rw [frobeniusTwistHom_apply, hτ, Function.Semiconj.iterate_right hσ k a, frobeniusTwistHom_apply]

/-- For every `k : ℕ`, `p` divides the image of `ξ` under `frobeniusTwistHom p ε k`. -/
theorem natCast_dvd_frobeniusTwistHom_xi (k : ℕ) :
    (p : AMax p ε) ∣ frobeniusTwistHom p ε k (xi p ε) := by
  rw [frobeniusTwistHom_eq_iterate_frobenius, ← natCast_mul_xiDivP, iterate_map_mul,
    Function.iterate_fixed (map_natCast (frobenius p ε) p) k]
  exact dvd_mul_right _ _

/-- For every `k : ℕ`, `p ^ (k + 1)` divides the image of `μ = [ε] - 1` under
`frobeniusTwistHom p ε k`. -/
theorem natCast_pow_dvd_frobeniusTwistHom_mu (k : ℕ) :
    (p : AMax p ε) ^ (k + 1) ∣ frobeniusTwistHom p ε k (mu p ε) := by
  have hbase : teichmuller p ε - 1 ∈ Ideal.span {(p : WittVector p S), xi p ε} := by
    rw [← mu_eq, mu_eq_xi_mul_frobeniusEquiv_symm]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hpow := Ideal.pow_pow_sub_pow_pow_mem_pow_succ (n := p)
    (Ideal.subset_span (Set.mem_insert (p : WittVector p S) _)) (Commute.all _ _) hbase k
  rw [frobeniusTwistHom_apply, iterate_frobeniusEquiv_mu, mu_eq, map_pow]
  simpa only [one_pow] using natCast_pow_dvd_algebraMap_of_mem_span_pow p ε hpow

end General

section FactorialDvdPowQuotient

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] (ε : PreTilt A p)

/-- The ring homomorphism `A →+* A_max ⧸ factorialDvdPowIdeal (A_max)` induced by
`frobeniusTwistHom p ε k` via Fontaine's surjection `θ : W(A♭) →+* A`. -/
noncomputable def toQuotFactorialDvdPowIdealOfFrobeniusTwist (k : ℕ)
    (hθ_surj : Function.Surjective (WittVector.fontaineTheta A p))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε}) :
    A →+* AMax p ε ⧸ TauCeti.factorialDvdPowIdeal (AMax p ε) :=
  RingHom.liftOfSurjective (WittVector.fontaineTheta A p) hθ_surj
    ⟨(Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal (AMax p ε))).comp
        (frobeniusTwistHom p ε k), by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hker ha)
      rw [RingHom.mem_ker, RingHom.comp_apply, map_mul]
      exact TauCeti.mk_factorialDvdPowIdeal_eq_zero_of_natCast_dvd
        (dvd_mul_of_dvd_left (natCast_dvd_frobeniusTwistHom_xi p ε k) _)⟩

/-- `toQuotFactorialDvdPowIdealOfFrobeniusTwist` composed with `fontaineTheta` is
`frobeniusTwistHom` modulo `factorialDvdPowIdeal`. -/
@[simp]
theorem toQuotFactorialDvdPowIdealOfFrobeniusTwist_fontaineTheta (k : ℕ)
    (hθ_surj : Function.Surjective (WittVector.fontaineTheta A p))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε})
    (a : WittVector p (PreTilt A p)) :
    toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k hθ_surj hker (WittVector.fontaineTheta A p a) =
      Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal (AMax p ε))
        (frobeniusTwistHom p ε k a) :=
  RingHom.liftOfSurjective_comp_apply (WittVector.fontaineTheta A p) hθ_surj _ a

/-- Uniqueness of `toQuotFactorialDvdPowIdealOfFrobeniusTwist`: any ring homomorphism out of `A`
whose precomposition with `fontaineTheta A p` agrees with `frobeniusTwistHom p ε k` modulo
`factorialDvdPowIdeal` equals `toQuotFactorialDvdPowIdealOfFrobeniusTwist`. -/
theorem toQuotFactorialDvdPowIdealOfFrobeniusTwist_unique (k : ℕ)
    (hθ_surj : Function.Surjective (WittVector.fontaineTheta A p))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε})
    (g : A →+* AMax p ε ⧸ TauCeti.factorialDvdPowIdeal (AMax p ε))
    (hg : ∀ a, g (WittVector.fontaineTheta A p a) =
      Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal (AMax p ε))
        (frobeniusTwistHom p ε k a)) :
    g = toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k hθ_surj hker := by
  ext x
  obtain ⟨a, rfl⟩ := hθ_surj x
  rw [hg, toQuotFactorialDvdPowIdealOfFrobeniusTwist_fontaineTheta]

/-- On an untilt `t♯`, `toQuotFactorialDvdPowIdealOfFrobeniusTwist` evaluates to the class of
`algebraMap [t] ^ p ^ k`. -/
@[simp]
theorem toQuotFactorialDvdPowIdealOfFrobeniusTwist_untilt (k : ℕ)
    (hθ_surj : Function.Surjective (WittVector.fontaineTheta A p))
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε})
    (t : PreTilt A p) :
    toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k hθ_surj hker t.untilt =
      Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal (AMax p ε))
        (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) (teichmuller p t) ^ p ^ k) := by
  rw [← WittVector.fontaineTheta_teichmuller (R := A) (p := p) t,
    toQuotFactorialDvdPowIdealOfFrobeniusTwist_fontaineTheta, frobeniusTwistHom_teichmuller]

/-- If `A` is integral perfectoid with every element admitting a `p`-th root, `ker θ ≤ (ξ)`, and
`p ∣ y ^ N` in `A`, then `toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k` kills `y` whenever
`N ≤ p ^ k`. -/
theorem toQuotFactorialDvdPowIdealOfFrobeniusTwist_eq_zero_of_dvd_pow [IsIntegralPerfectoid p A]
    (k N : ℕ) (hk : N ≤ p ^ k)
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {xi p ε})
    (hroot : Function.Surjective fun x : A ↦ x ^ p)
    {y : A} (hy : (p : A) ∣ y ^ N) :
    toQuotFactorialDvdPowIdealOfFrobeniusTwist p ε k
      IsIntegralPerfectoid.surjective_fontaineTheta hker y = 0 := by
  have hξ₀ : ((xi p ε).coeff 0).untilt ∣ (p : A) :=
    WittVector.untilt_coeff_zero_dvd_natCast hker hroot
  obtain ⟨t, rfl⟩ := PreTilt.untilt_surjective hroot y
  rw [toQuotFactorialDvdPowIdealOfFrobeniusTwist_untilt, ← map_pow, ← map_pow]
  have hdvd_untilt : ((xi p ε).coeff 0).untilt ∣ (t ^ p ^ k).untilt := by
    rw [map_pow]
    exact hξ₀.trans (hy.trans (pow_dvd_pow _ hk))
  have hdvd : (xi p ε).coeff 0 ∣ t ^ p ^ k :=
    (IsIntegralPerfectoid.dvd_iff_untilt_dvd hξ₀).mpr hdvd_untilt
  exact TauCeti.mk_factorialDvdPowIdeal_eq_zero_of_natCast_dvd
    (natCast_dvd_algebraMap_of_mem_span p ε
      (WittVector.teichmuller_mem_span_natCast_of_coeff_zero_dvd
        (_root_.frobeniusEquiv (PreTilt A p) p).surjective hdvd))

end FactorialDvdPowQuotient

end TauCeti.Perfectoid.AMax
