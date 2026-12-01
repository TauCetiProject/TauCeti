/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic

/-!
# The jet pairing on polynomials

When both arguments are polynomials, the jet pairing is symmetric. Conjugating the first
argument gives the Fischer pairing over the real or complex numbers; its quadratic form
is positive on every nonzero polynomial.
-/

public section

namespace MvPolynomial

/-- The jet pairing can be computed over any finite set containing the first polynomial's
support. -/
theorem jetPairing_eq_sum_of_support_subset {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (q : MvPowerSeries σ R) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    jetPairing p q =
      ∑ d ∈ s, p.coeff d * (d.prod fun _ k ↦ (k.factorial : R)) * MvPowerSeries.coeff d q := by
  rw [jetPairing_eq_sum]
  exact Finset.sum_subset hs fun d _ hd ↦ by simp [notMem_support_iff.mp hd]

/-- Restricting the two arguments of the jet pairing to polynomials gives a symmetric pairing. -/
theorem jetPairing_comm {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) :
    jetPairing p (q : MvPowerSeries σ R) = jetPairing q (p : MvPowerSeries σ R) := by
  classical
  rw [jetPairing_eq_sum_of_support_subset _ _ (Finset.subset_union_left (s₂ := q.support)),
    jetPairing_eq_sum_of_support_subset _ _ (Finset.subset_union_right (s₁ := p.support))]
  simp only [coeff_coe]
  exact Finset.sum_congr rfl fun d _ ↦ by ac_rfl

/-- The Fischer quadratic form is strictly positive on nonzero polynomials. -/
theorem re_jetPairing_map_star_self_pos {σ 𝕜 : Type*} [RCLike 𝕜] {p : MvPolynomial σ 𝕜}
    (hp : p ≠ 0) :
    0 < RCLike.re (jetPairing (map (starRingEnd 𝕜) p) (p : MvPowerSeries σ 𝕜)) := by
  rw [jetPairing_eq_sum_of_support_subset _ _ (support_map_subset (starRingEnd 𝕜) p), map_sum]
  have he (d : σ →₀ ℕ) :
      RCLike.re ((map (starRingEnd 𝕜) p).coeff d *
        (d.prod fun _ k ↦ (k.factorial : 𝕜)) * MvPowerSeries.coeff d p) =
      ‖p.coeff d‖ ^ 2 * (d.prod fun _ k ↦ (k.factorial : ℝ)) := by
    simp only [coeff_map, coeff_coe]
    rw [mul_right_comm, RCLike.conj_mul]
    have hcast : RCLike.ofReal (K := 𝕜) (d.prod fun _ k ↦ (k.factorial : ℝ)) =
        d.prod fun _ k ↦ (k.factorial : 𝕜) := by
      simp only [Finsupp.prod, RCLike.ofReal_prod, RCLike.ofReal_natCast]
    rw [← hcast, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  simp only [he]
  obtain ⟨d, hd⟩ := support_nonempty.mpr hp
  have hfac (e : σ →₀ ℕ) : 0 < e.prod (fun _ k ↦ (k.factorial : ℝ)) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact Finset.sum_pos' (fun e _ ↦ mul_nonneg (sq_nonneg _) (hfac e).le)
    ⟨d, hd, mul_pos (pow_pos (norm_pos_iff.mpr (mem_support_iff.mp hd)) _) (hfac d)⟩

end MvPolynomial
