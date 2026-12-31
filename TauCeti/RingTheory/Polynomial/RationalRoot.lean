/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.Algebra.Polynomial.Div

/-!
# Reduction of rational roots and integral values of `p(t) / t`

Over an integrally closed ring, multiplying a root in the total ring of fractions by the
leading coefficient gives an element of the ring. This lets us reduce roots to a field where
the leading coefficient remains nonzero. For monic polynomials the root itself lies in the ring.

Let `A` be an integrally closed domain with fraction field `K`, and let `p ∈ A[X]` be monic of
degree at least two. For a nonzero `t ∈ K`, the quotient `p(t) / t` lies in `A` exactly when `t`
lies in `A` and divides the constant coefficient `p(0)`.

If `p(t) / t = n ∈ A`, then `t` is a root of the monic polynomial `p - n X`, whose constant
coefficient is still `p(0)`. So `t` is integral over `A`, hence lies in `A`, and as a root it
divides `p(0)` (`Polynomial.IsRoot.dvd_coeff_zero`). Conversely, an element `t ∈ A` dividing
`p(0)` divides `p(t)` (`Polynomial.dvd_eval_self_iff`).

The degree hypothesis is necessary: for `p = X + 1` over `ℤ` and `t = 1 / 2`, the quotient
`p(t) / t = 3` is an integer, but `t` is not.

This is the step that makes the integral values of a rational function `p(t) / t` on a genus-zero
modular curve finite and explicit (Lemos, §2).

## Main results

* `Polynomial.exists_isRoot_map_of_isRoot_map_algebraMap` applies when `O` is integrally closed in
  its total ring of fractions `K`. A root of `g ∈ O[X]` in `K` gives a root of its image under any
  map from `O` to a field that does not kill the leading coefficient.
* `Polynomial.Monic.isInteger_aeval_div_iff`: for `p` monic of degree at least two and `t ≠ 0`,
  `p(t) / t ∈ A` if and only if `t ∈ A` and `t ∣ p(0)`.

## References

* P. Lemos, *Serre's uniformity conjecture for elliptic curves with rational cyclic isogenies*,
  Trans. Amer. Math. Soc. 371 (2019), 137–146; arXiv:1702.01985v2, §2, pp. 6–7.
-/

public section

open IsLocalization

namespace Polynomial

/-- **The exact quotient `p(a) / a`.** If `p(a) = a n` for an element `a` of `A` with nonzero
image in `K`, then `p(a) / a = n` in `K`. -/
theorem aeval_algebraMap_div_of_eval_eq_mul {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    {p : A[X]} {a n : A} (hn : p.eval a = a * n) (ha : algebraMap A K a ≠ 0) :
    aeval (algebraMap A K a) p / algebraMap A K a = algebraMap A K n := by
  simp [aeval_algebraMap_apply_eq_algebraMap_eval, hn, ha]

variable {A K : Type*} [CommRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- **Integral values of `p(t) / t`.** For a monic polynomial `p` of degree at least two over an
integrally closed domain `A` and a nonzero `t` in its fraction field, `p(t) / t` lies in `A` if
and only if `t` is an element of `A` dividing the constant coefficient of `p`. -/
theorem Monic.isInteger_aeval_div_iff {p : A[X]} (hp : p.Monic) (hdeg : 2 ≤ p.natDegree)
    {t : K} (ht : t ≠ 0) :
    IsInteger A (aeval t p / t) ↔ ∃ a : A, t = algebraMap A K a ∧ a ∣ p.coeff 0 := by
  constructor
  · rintro ⟨n, hn⟩
    -- `t` is a root of the monic polynomial `p - n X`, which has the same constant coefficient.
    have hq : (p - C n * X).Monic := hp.sub_of_left <| (degree_C_mul_X_le n).trans_lt <| by
      rw [degree_eq_natDegree (by rintro rfl; simp at hdeg)]
      exact_mod_cast hdeg
    have hroot : aeval t (p - C n * X) = 0 := by
      simp [hn, div_mul_cancel₀ _ ht]
    obtain ⟨a, rfl⟩ := (isIntegrallyClosed_iff K).1 ‹_› ⟨_, hq, hroot⟩
    have ha : (p - C n * X).IsRoot a := IsFractionRing.injective A K <| by
      rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval, hroot]
    exact ⟨a, rfl, by simpa [coeff_C_mul_X] using ha.dvd_coeff_zero⟩
  · rintro ⟨a, rfl, ha⟩
    obtain ⟨n, hn⟩ := dvd_eval_self_iff.2 ha
    exact ⟨n, (aeval_algebraMap_div_of_eval_eq_mul hn ht).symm⟩

/-- Let `O` be integrally closed in its total ring of fractions `K` and `φ` a ring homomorphism from
`O` to a field that does not kill the leading coefficient of `g ∈ O[X]`. If `g` has a root in `K`,
then the image of `g` under `φ` has a root. -/
theorem exists_isRoot_map_of_isRoot_map_algebraMap {O K k : Type*} [CommRing O]
    [IsIntegrallyClosed O] [CommRing K] [Algebra O K] [IsFractionRing O K] [Field k]
    (g : O[X]) (φ : O →+* k) (hg : φ g.leadingCoeff ≠ 0) {z : K}
    (hz : (g.map (algebraMap O K)).IsRoot z) :
    ∃ w, (g.map φ).IsRoot w := by
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  rw [IsRoot.def, eval_map] at hz
  have hdeg : 1 ≤ g.natDegree := by
    by_contra! h
    rw [eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.1 h), eval₂_C, map_eq_zero_iff _ hinj] at hz
    rw [leadingCoeff, Nat.lt_one_iff.1 h, hz, map_zero] at hg
    exact hg rfl
  -- The product `u` of the root and the leading coefficient is a root in `O` of a monic polynomial.
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul g z hz)
  have hu0 : g.integralNormalization.eval u = 0 := hinj <| by
    rw [map_zero, ← eval₂_at_apply, hu, Algebra.smul_def,
      integralNormalization_eval₂_leadingCoeff_mul hdeg, hz, mul_zero]
  refine ⟨(φ g.leadingCoeff)⁻¹ * φ u, ?_⟩
  have h := integralNormalization_eval₂_leadingCoeff_mul hdeg φ ((φ g.leadingCoeff)⁻¹ * φ u)
  rw [mul_inv_cancel_left₀ hg, eval₂_at_apply, hu0, map_zero, eq_comm, mul_eq_zero] at h
  rw [IsRoot.def, eval_map]
  exact h.resolve_left (pow_ne_zero _ hg)

end Polynomial
