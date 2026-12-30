/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Homogeneous polynomials modulo `F - 1`

This file relates polynomials to homogeneous ones modulo `F - 1`, for a homogeneous polynomial `F`.

Let `F` be a linear form, that is, a homogeneous polynomial of degree `1`. Multiplying each
homogeneous component of degree `d` of a polynomial `p` by `F ^ (N - d)` gives a form of degree
`N`, congruent to `p` modulo `F - 1` when `p` has total degree at most `N`
(`TauCeti.exists_isHomogeneous_sub_one_dvd_sub`). For `F = X c` this is homogenization in the
affine chart `X c = 1`.

Now let `F` be homogeneous of degree `n` and not a zero divisor. Multiplying by `F` identifies a
homogeneous polynomial of degree `d` with one of degree `d + n` modulo `F - 1`. There are no other
relations between different degrees: homogeneous polynomials whose degrees are pairwise distinct
modulo `n` are linearly independent modulo `F - 1` (`TauCeti.eq_zero_of_sub_one_dvd_sum`).

## References

* Ported from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), file
  `src/Lib/General/Algebra/MultivariatePolynomials.lean`
  (`New.exists_isHomogeneous_sub_one_dvd_sub`), for `TauCeti.exists_isHomogeneous_sub_one_dvd_sub`.
-/

public section

open MvPolynomial

namespace TauCeti

/-- Homogenization by a linear form `F`: a polynomial `p` of total degree at most `N` is congruent
modulo `F - 1` to a form of degree `N`. -/
theorem exists_isHomogeneous_sub_one_dvd_sub {σ R : Type*} [CommRing R] {N : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous 1) (p : MvPolynomial σ R)
    (hp : p.totalDegree ≤ N) :
    ∃ G : MvPolynomial σ R, G.IsHomogeneous N ∧ F - 1 ∣ G - p := by
  refine ⟨p.homogenizeWith F N, isHomogeneous_homogenizeWith hF, ?_⟩
  -- modulo `F - 1`, `F` becomes `1`, and the homogenization becomes `p` again
  have hF1 : Ideal.Quotient.mkₐ R (Ideal.span {F - 1}) F = 1 := by
    rw [← map_one (Ideal.Quotient.mkₐ R (Ideal.span {F - 1})), Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk R]
  exact apply_homogenizeWith_eq_of_map_eq_one _ hF1 hp

/-- Let `F` be homogeneous of degree `n` and not a zero divisor. If `F - 1` divides a sum of
homogeneous polynomials `p i` whose degrees are pairwise distinct modulo `n`, then all `p i` vanish.
For `n = 0`, where `F` is constant, this needs `F = 1`. -/
theorem eq_zero_of_sub_one_dvd_sum {σ R ι : Type*} [CommRing R] [Fintype ι] {n : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous n) (hF₀ : F ∈ nonZeroDivisors (MvPolynomial σ R))
    (hF₁ : n = 0 → F = 1) {d : ι → ℕ} (hd : Function.Injective fun i ↦ (d i : ZMod n))
    {p : ι → MvPolynomial σ R} (hp : ∀ i, (p i).IsHomogeneous (d i)) (h : F - 1 ∣ ∑ i, p i)
    (i : ι) : p i = 0 := by
  classical
  obtain ⟨q, hq⟩ := h
  -- Compare homogeneous components in the degrees congruent to `d i` modulo `n`.
  have hsum (m : ℕ) (hm : (m : ZMod n) = d i) :
      homogeneousComponent m (∑ j, p j) = if m = d i then p i else 0 := by
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · exact homogeneousComponent_of_mem (hp i)
    · rw [homogeneousComponent_of_mem (hp j), ite_eq_right]
      rintro rfl
      exact hj (hd hm)
  rcases eq_or_ne n 0 with hn | hn
  · have h₀ := hsum (d i) rfl
    rwa [hq, hF₁ hn, sub_self, zero_mul, map_zero, ite_eq_left rfl, eq_comm] at h₀
  have hrec (m : ℕ) (hm : (m : ZMod n) = d i) : homogeneousComponent m q =
      (if n ≤ m then homogeneousComponent (m - n) q * F else 0) - if m = d i then p i else 0 := by
    rw [← hsum m hm, hq, sub_mul, one_mul, map_sub, mul_comm F,
      hF.homogeneousComponent_mul_right, sub_sub_cancel]
  have hlow (m : ℕ) : (m : ZMod n) = d i → m < d i → homogeneousComponent m q = 0 := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hlt
      rw [hrec m hm, ite_eq_right hlt.ne, sub_zero]
      split_ifs with hnm
      · rw [ih (m - n) (by omega) (by rw [Nat.cast_sub hnm, ZMod.natCast_self, sub_zero, hm])
          (by omega), zero_mul]
      · rfl
  have hhigh (k : ℕ) : homogeneousComponent (d i + n * k) q = -(p i * F ^ k) := by
    induction k with
    | zero =>
      rw [mul_zero, add_zero, hrec _ rfl, ite_eq_left rfl, pow_zero, mul_one, ite_eq_right_iff.mpr,
        zero_sub]
      intro hle
      rw [hlow _ (by rw [Nat.cast_sub hle, ZMod.natCast_self, sub_zero]) (by omega), zero_mul]
    | succ k ih =>
      have hnk : 0 < n * (k + 1) := by positivity
      rw [hrec _ (by simp), ite_eq_left (by nlinarith), ite_eq_right (by omega), sub_zero,
        mul_add_one, ← add_assoc, Nat.add_sub_cancel, ih, pow_succ, neg_mul, mul_assoc]
  have hz := hhigh (q.totalDegree + 1)
  rw [homogeneousComponent_eq_zero, eq_comm, neg_eq_zero] at hz
  · exact (mem_nonZeroDivisors_iff_right.mp (pow_mem hF₀ _)) _ hz
  · nlinarith [Nat.pos_of_ne_zero hn]

end TauCeti
