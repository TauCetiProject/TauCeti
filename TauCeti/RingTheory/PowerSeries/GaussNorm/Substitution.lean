/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.GaussNorm.CoeffBound
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Recovering coefficient bounds from a substitution

If `g` starts in degree `d > 0` with a coefficient of norm one, then the bound on
`f(g)` through degree `d * n` bounds `f` through degree `n`, provided the coefficients
of `g` through degree `d * n` are integral. This permits testing the divisibility
of a polynomial in a formal coordinate by looking at only finitely many Taylor
coefficients.
-/

public section

namespace PowerSeries

/-- In a substitution at a series `g` of order `d > 0` with leading coefficient of norm one,
coefficient bounds can be pulled back: degrees through `d * n` in the composite control degree
`n` in the outer series. Only the coefficients of `g` through degree `d * n` need be integral. -/
theorem norm_coeff_le_of_norm_coeff_subst_le {R : Type*} [SeminormedCommRing R]
    [NormMulClass R] [IsUltrametricDist R] {f g : R⟦X⟧} {d n : ℕ} {r : ℝ}
    (hd : 0 < d) (ho : (d : ℕ∞) ≤ g.order) (hu : ‖coeff d g‖ = 1)
    (hg : ∀ i ≤ d * n, ‖coeff i g‖ ≤ 1)
    (hf : ∀ i ≤ d * n, ‖coeff i (f.subst g)‖ ≤ r) : ‖coeff n f‖ ≤ r := by
  have hg0 : constantCoeff g = 0 :=
    one_le_order_iff_constCoeff_eq_zero.mp ((Nat.one_le_cast.mpr hd).trans ho)
  have hn1 : ‖(1 : R)‖ = 1 := by
    simpa [hu] using (norm_mul (1 : R) (coeff d g)).symm
  have : NormOneClass R := ⟨hn1⟩
  have hr : 0 ≤ r := (norm_nonneg _).trans (hf 0 (Nat.zero_le _))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let t : R⟦X⟧ := ↑(trunc n f)
    have ht (i : ℕ) : ‖coeff i t‖ ≤ r := by
      dsimp only [t]
      rw [Polynomial.coeff_coe, coeff_trunc]
      split_ifs with hi
      · exact ih i hi (fun j hj ↦ hg j (hj.trans (Nat.mul_le_mul_left d hi.le)))
          fun j hj ↦ hf j (hj.trans (Nat.mul_le_mul_left d hi.le))
      · simpa using hr
    -- Only the degree `n` term can contribute to the coefficient of degree `d * n`
    -- in the substituted tail.
    have htail : coeff (d * n) ((f - t).subst g) = coeff n f * coeff d g ^ n := by
      rw [coeff_subst' (.of_constantCoeff_zero' hg0), finsum_eq_single _ n]
      · simp [t, coeff_trunc, coeff_pow_mul_of_le_order ho n, smul_eq_mul]
      intro i hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · simp [t, coeff_trunc, hlt]
      · have hdvd : X ^ d ∣ g := X_pow_dvd_iff.mpr fun j hj ↦
          coeff_of_lt_order j ((Nat.cast_lt.mpr hj).trans_le ho)
        have hpow : X ^ (d * i) ∣ g ^ i := by
          rw [pow_mul]
          exact pow_dvd_pow_of_dvd hdvd i
        rw [X_pow_dvd_iff.mp hpow _ (Nat.mul_lt_mul_of_pos_left hgt hd), smul_zero]
    have htSubst := norm_coeff_subst_le_of_le hg0 hg (f := t) (by simpa using ht)
    have hkey : ‖coeff n f‖ = ‖coeff (d * n) (f.subst g) - coeff (d * n) (t.subst g)‖ := by
      rw [← map_sub (coeff (d * n)), ← subst_sub (.of_constantCoeff_zero' hg0), htail]
      simp [norm_mul, norm_pow, hu]
    rw [hkey, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf _ le_rfl) (by simpa only [norm_neg] using htSubst))

end PowerSeries
