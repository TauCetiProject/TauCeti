/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.FontaineThetaReduction
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Frobenius twists of maps through Fontaine's `θ`

Let `A` be an integral perfectoid ring with Fontaine map `θ : W(A♭) → A`, let `D` be a ring and let
`f : W(A♭) → D` be a ring homomorphism such that `p` divides `f x` for every `x ∈ ker θ`. An example
is the structure map of `D = A_max`, the `p`-adic completion of `W(A♭)[ker θ / p]`. Then the twist
`f ∘ φ ^ k` by the `k`-th iterate of the Witt vector Frobenius has the same property. The map
`A → D ⧸ factorialDvdPowIdeal D` which it induces kills `y` if `p ∣ y ^ N` for some `N ≤ p ^ k`.

## Main results

* `TauCeti.ker_fontaineTheta_le_comap_comp_frobenius_pow`: `f ∘ φ ^ k` sends `ker θ` into
  `factorialDvdPowIdeal D`.
* `TauCeti.toQuotFactorialDvdPowIdealOfFontaineTheta_comp_frobenius_pow_eq_zero`: the induced map
  kills `y` if `p ∣ y ^ N` for some `N ≤ p ^ k`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` (`New.Variety.exists_crysPeriodAlgebra`),
where `D` is `A_max`.
-/

public section

open WittVector TauCeti.Perfectoid

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {A D : Type*} [CommRing A] [CommRing D] [Fact ¬IsUnit (p : A)]

/-- `p` vanishes in `D ⧸ factorialDvdPowIdeal D` for every ring `D` under `W(A♭)`. -/
private theorem natCast_quotient_factorialDvdPowIdeal_eq_zero
    (f : WittVector p (PreTilt A p) →+* D) : (p : D ⧸ factorialDvdPowIdeal D) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, ← map_natCast f]
  exact map_mem_factorialDvdPowIdeal f (span_natCast_le_factorialDvdPowIdeal _ p
    (Ideal.mem_span_singleton_self _))

/-- Modulo `factorialDvdPowIdeal D`, the twist of `f` by `φ ^ k` is the `p ^ k`-th power of `f`. -/
private theorem mk_comp_frobenius_pow (f : WittVector p (PreTilt A p) →+* D) (k : ℕ)
    (x : WittVector p (PreTilt A p)) :
    Ideal.Quotient.mk (factorialDvdPowIdeal D) (f.comp (WittVector.frobenius ^ k) x) =
      Ideal.Quotient.mk (factorialDvdPowIdeal D) (f x) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ, pow_mul, ← ih]
    exact (WittVector.isFrobeniusLift_frobenius p _).map_apply_eq_pow
      (natCast_quotient_factorialDvdPowIdeal_eq_zero f) ((Ideal.Quotient.mk _).comp f) _

section Kernel

variable [IsAdicComplete (Ideal.span {(p : A)}) A]

variable {f : WittVector p (PreTilt A p) →+* D}
  (hf : ∀ x ∈ RingHom.ker (fontaineTheta A p), (p : D) ∣ f x)

include hf

/-- The hypothesis of the file implies that `f` kills `ker θ` modulo `factorialDvdPowIdeal D`. -/
private theorem mk_eq_zero_of_mem_ker {x : WittVector p (PreTilt A p)}
    (hx : x ∈ RingHom.ker (fontaineTheta A p)) :
    Ideal.Quotient.mk (factorialDvdPowIdeal D) (f x) = 0 := by
  have h := map_dvd (Ideal.Quotient.mk (factorialDvdPowIdeal D)) (hf x hx)
  rwa [map_natCast, natCast_quotient_factorialDvdPowIdeal_eq_zero f, zero_dvd_iff] at h

/-- If `p` divides `f x` for every `x ∈ ker θ`, then the twist of `f` by an iterate of the Frobenius
sends `ker θ` into `factorialDvdPowIdeal D`. -/
theorem ker_fontaineTheta_le_comap_comp_frobenius_pow (k : ℕ) :
    RingHom.ker (fontaineTheta A p) ≤
      (factorialDvdPowIdeal D).comap (f.comp (WittVector.frobenius ^ k)) := fun x hx ↦ by
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, mk_comp_frobenius_pow,
    mk_eq_zero_of_mem_ker hf hx, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

end Kernel

/-- Let `A` be integral perfectoid, let `p` divide `f x` for every `x ∈ ker θ`, and let `p ∣ y ^ N`
in `A` with `N ≤ p ^ k`. Then the map `A → D ⧸ factorialDvdPowIdeal D` induced by the twist of `f`
by `φ ^ k` kills `y`. -/
theorem toQuotFactorialDvdPowIdealOfFontaineTheta_comp_frobenius_pow_eq_zero
    [IsIntegralPerfectoid p A] {f : WittVector p (PreTilt A p) →+* D}
    (hf : ∀ x ∈ RingHom.ker (fontaineTheta A p), (p : D) ∣ f x)
    {k N : ℕ} (hk : N ≤ p ^ k) {y : A} (hy : (p : A) ∣ y ^ N) :
    toQuotFactorialDvdPowIdealOfFontaineTheta p (f.comp (WittVector.frobenius ^ k))
      IsIntegralPerfectoid.surjective_fontaineTheta
      (ker_fontaineTheta_le_comap_comp_frobenius_pow hf k) y = 0 := by
  obtain ⟨w, hw⟩ := IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := p) (A := A)
  rw [Ideal.submodule_span_eq] at hw
  have hw₀ := IsIntegralPerfectoid.untilt_coeff_zero_dvd_natCast hw.le
  -- `y ≡ t♯` modulo `p` for some `t`, and `p` dies in the quotient
  obtain ⟨t, c, hc⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_untilt (p := p) y
  have ht : (p : A) ∣ t.untilt ^ N := by
    simpa only [sub_sub_cancel] using
      dvd_sub hy ((Dvd.intro c hc.symm).trans (sub_dvd_pow_sub_pow _ _ N))
  rw [← sub_add_cancel y t.untilt, hc, map_add, map_mul, map_natCast,
    natCast_quotient_factorialDvdPowIdeal_eq_zero f, zero_mul, zero_add,
    toQuotFactorialDvdPowIdealOfFontaineTheta_untilt, mk_comp_frobenius_pow, ← map_pow, ← map_pow,
    ← map_pow]
  -- `w₀ ∣ t ^ p ^ k`, so `[t ^ p ^ k]` lies in `(p, w)`
  have hdvd : w.coeff 0 ∣ t ^ p ^ k := by
    rw [IsIntegralPerfectoid.dvd_iff_untilt_dvd hw₀, map_pow]
    exact hw₀.trans (ht.trans (pow_dvd_pow _ hk))
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp
    (WittVector.teichmuller_mem_span_natCast_of_coeff_zero_dvd
      (_root_.frobeniusEquiv (PreTilt A p) p).surjective hdvd)
  rw [← hab, map_add, map_mul, map_mul, map_natCast, map_add, map_mul, map_mul, map_natCast,
    natCast_quotient_factorialDvdPowIdeal_eq_zero f, mul_zero, zero_add,
    mk_eq_zero_of_mem_ker hf (x := w) (hw ▸ Ideal.mem_span_singleton_self w), mul_zero]

end TauCeti
