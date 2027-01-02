/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Sums of homogeneous polynomials modulo `F - 1`

Let `F` be a homogeneous polynomial of degree `n > 0` which is not a zero divisor. Multiplying by
`F` identifies a homogeneous polynomial of degree `d` with one of degree `d + n` modulo `F - 1`.
There are no other relations between different degrees: if a sum of homogeneous polynomials whose
degrees are pairwise distinct modulo `n` is divisible by `F - 1`, then every summand vanishes. For
`n = 0` this holds if `F = 1`.

## Main results

* `MvPolynomial.IsHomogeneous.eq_zero_of_sub_one_dvd_sum`: homogeneous polynomials vanish if their
  degrees are pairwise distinct modulo `n` and `F - 1` divides their sum.
-/

public section

namespace MvPolynomial

/-- Let `F` be homogeneous of degree `n` and not a zero divisor. If `F - 1` divides a sum of
homogeneous polynomials `p i` whose degrees are pairwise distinct modulo `n`, then all `p i` vanish.
For `n = 0`, where `F` is constant, this needs `F = 1`. -/
theorem IsHomogeneous.eq_zero_of_sub_one_dvd_sum {σ R ι : Type*} [CommRing R] [Fintype ι] {n : ℕ}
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
    simpa [hq, hF₁ hn, eq_comm] using h₀
  have hrec (m : ℕ) (hm : (m : ZMod n) = d i) : homogeneousComponent m q =
      (if n ≤ m then homogeneousComponent (m - n) q * F else 0) - if m = d i then p i else 0 := by
    have h := hsum m hm
    rw [hq, sub_one_mul, map_sub, mul_comm F, hF.homogeneousComponent_mul_right] at h
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h).symm
  have hlow (m : ℕ) : (m : ZMod n) = d i → m < d i → homogeneousComponent m q = 0 := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hlt
      have h (hnm : n ≤ m) : homogeneousComponent (m - n) q = 0 :=
        ih (m - n) (by omega) (by simp [Nat.cast_sub hnm, hm]) (by omega)
      simp +contextual [hrec m hm, hlt.ne, h]
  have hhigh (k : ℕ) : homogeneousComponent (d i + n * k) q = -(p i * F ^ k) := by
    induction k with
    | zero =>
      have h (hle : n ≤ d i) : homogeneousComponent (d i - n) q = 0 :=
        hlow _ (by simp [Nat.cast_sub hle]) (by omega)
      simp +contextual [hrec (d i) rfl, h]
    | succ k ih =>
      have hm : d i + n * (k + 1) = d i + n * k + n := by ring
      have hne : d i + n * k + n ≠ d i := by omega
      rw [hm, hrec _ (by simp)]
      simp [hne, ih, pow_succ, mul_assoc]
  have hz := hhigh (q.totalDegree + 1)
  rw [homogeneousComponent_eq_zero, eq_comm, neg_eq_zero] at hz
  · exact (mem_nonZeroDivisors_iff_right.mp (pow_mem hF₀ _)) _ hz
  · nlinarith [Nat.pos_of_ne_zero hn]

end MvPolynomial
