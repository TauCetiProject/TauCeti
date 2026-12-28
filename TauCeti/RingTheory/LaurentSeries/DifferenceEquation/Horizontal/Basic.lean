/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
public import Mathlib.Data.Matrix.Mul

/-!
# Horizontal maps between diagonal monomial difference systems

For systems with diagonal entries `A i * X^(u i)` and `B j * X^(v j)`, a horizontal
matrix `Y` satisfies `Y(qX) diag(B X^v) = diag(A X^u) Y(X)`. Here the exponents are
the negatives of the slopes in the convention of `scaleRowsBySlope`.

* Entries between distinct slopes vanish when the coefficient at the smaller exponent
  acts injectively. At equal slopes the degree-`k` coefficient intertwines `q^k B j` and `A i`.
* Over a ring, if the differences are regular outside one prescribed degree per entry,
  each entry is a monomial in that degree. Taking all degrees zero gives constant maps.
* Over a domain with `q` of infinite order and nonzero diagonal data, the degrees can be
  chosen simultaneously for all horizontal maps. In particular every map is Laurent polynomial.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ENS **36**
  (2003), 925–968, Lemma 2.1.3.2, for the resonant coefficient criterion in the constant case.
-/

public section

open scoped LaurentSeries
open HahnSeries Matrix

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommSemiring R] {q : Rˣ} {m n : ℤ} {a b : R} {f : R⸨X⸩}

/-- A scalar horizontal Laurent series vanishes between different powers of `X`
when the coefficient at the smaller exponent is left regular.
At equal powers the equation separates by degree. -/
theorem rescale_mul_single_eq_single_mul_iff
    (ha : m < n → IsLeftRegular a) (hb : n < m → IsLeftRegular b) :
    rescale q f * single n b = single m a * f ↔
      (m ≠ n → f = 0) ∧ (m = n → ∀ k : ℤ, (↑(q ^ k) * b) * f.coeff k = a * f.coeff k) := by
  rw [mul_comm (rescale q f)]
  constructor
  · intro h
    constructor
    · intro hne
      apply coeff_order_eq_zero.mp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hh := congrArg (fun x : R⸨X⸩ ↦ x.coeff (f.order + m)) h
        rw [coeff_single_mul, coeff_single_mul, add_sub_cancel_right, coeff_rescale,
          coeff_eq_zero_of_lt_order (show f.order + m - n < f.order by omega),
          mul_zero, mul_zero] at hh
        exact ha hlt (hh.symm.trans (mul_zero a).symm)
      · have hh := congrArg (fun x : R⸨X⸩ ↦ x.coeff (f.order + n)) h
        rw [coeff_single_mul, coeff_single_mul, add_sub_cancel_right, coeff_rescale,
          coeff_eq_zero_of_lt_order (show f.order + n - m < f.order by omega), mul_zero] at hh
        exact (q ^ f.order).isUnit.isRegular.left ((hb hgt (hh.trans (mul_zero b).symm)).trans
          (mul_zero _).symm)
    · rintro rfl k
      have hh := congrArg (fun x : R⸨X⸩ ↦ x.coeff (k + m)) h
      rw [coeff_single_mul, coeff_single_mul, add_sub_cancel_right, coeff_rescale] at hh
      rw [mul_comm _ b, mul_assoc, hh]
  · rintro ⟨hne, heq⟩
    by_cases h : m = n
    · subst n
      ext k
      rw [coeff_single_mul, coeff_single_mul, coeff_rescale, ← heq rfl]
      ac_rfl
    · simp [hne h]

section Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {u : ι → ℤ} {v : κ → ℤ} {A : ι → R} {B : κ → R} {Y : Matrix ι κ R⸨X⸩}

/-- If the coefficient at the smaller exponent in each unequal pair is left regular,
horizontal matrices between diagonal monomial systems are supported on equal exponents,
with each coefficient satisfying its own intertwining equation. -/
theorem map_rescale_mul_diagonal_single_eq_iff
    (hA : ∀ i j, u i < v j → IsLeftRegular (A i))
    (hB : ∀ i j, v j < u i → IsLeftRegular (B j)) :
    Y.map (rescale q) * diagonal (fun j ↦ single (v j) (B j)) =
        diagonal (fun i ↦ single (u i) (A i)) * Y ↔
      ∀ i j, (u i ≠ v j → Y i j = 0) ∧ (u i = v j → ∀ k : ℤ,
        (↑(q ^ k) * B j) * (Y i j).coeff k = A i * (Y i j).coeff k) := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply,
    rescale_mul_single_eq_single_mul_iff (hA i j) (hB i j)]

end Matrix

section Nonresonant

variable {S : Type*} [CommRing S] {p : Sˣ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {u : ι → ℤ} {v : κ → ℤ} {A : ι → S} {B : κ → S} {Y : Matrix ι κ S⸨X⸩}

/-- When the eigenvalue differences act injectively away from the prescribed degrees,
the remaining coefficients range exactly over their respective annihilators at equal slopes. -/
theorem map_rescale_mul_diagonal_single_eq_iff_of_nonresonant
    (hA : ∀ i j, u i < v j → IsLeftRegular (A i))
    (hB : ∀ i j, v j < u i → IsLeftRegular (B j))
    (d : ι → κ → ℤ)
    (hd : ∀ i j, u i = v j → ∀ k : ℤ, k ≠ d i j → IsLeftRegular (↑(p ^ k) * B j - A i)) :
    Y.map (rescale p) * diagonal (fun j ↦ single (v j) (B j)) =
        diagonal (fun i ↦ single (u i) (A i)) * Y ↔
      ∃ D : Matrix ι κ S, ∀ i j, Y i j = single (d i j) (D i j) ∧
        (u i ≠ v j → D i j = 0) ∧ (↑(p ^ d i j) * B j - A i) * D i j = 0 := by
  rw [map_rescale_mul_diagonal_single_eq_iff hA hB]
  constructor
  · intro h
    refine ⟨Matrix.of fun i j ↦ (Y i j).coeff (d i j), fun i j ↦ ?_⟩
    rw [Matrix.of_apply]
    obtain ⟨hne, heq⟩ := h i j
    by_cases huv : u i = v j
    · have hcoeff (k : ℤ) : (↑(p ^ k) * B j - A i) * (Y i j).coeff k = 0 := by
        rw [sub_mul, heq huv k, sub_self]
      refine ⟨?_, fun h ↦ False.elim (h huv), hcoeff _⟩
      ext k
      by_cases hk : k = d i j
      · rw [hk, coeff_single_same]
      rw [coeff_single_of_ne hk]
      exact hd i j huv k hk ((hcoeff k).trans (mul_zero _).symm)
    · simp [hne huv]
  · rintro ⟨D, hD⟩ i j
    obtain ⟨h, hne, hcoeff⟩ := hD i j
    rw [h]
    refine ⟨fun h ↦ by simp [hne h], fun _ k ↦ ?_⟩
    by_cases hk : k = d i j
    · rw [hk, coeff_single_same, ← sub_eq_zero, ← sub_mul, hcoeff]
    simp [coeff_single_of_ne hk]

/-- Over a domain, an infinite-order shift selects at most one degree per entry.
The choice of degrees works simultaneously for every horizontal map between the systems. -/
theorem exists_map_rescale_mul_diagonal_single_eq_iff [IsDomain S]
    (hp : ¬ IsOfFinOrder p) (hA : ∀ i j, u i < v j → A i ≠ 0)
    (hB : ∀ i j, v j < u i → B j ≠ 0)
    (hne : ∀ i j, u i = v j → A i ≠ 0 ∨ B j ≠ 0) :
    ∃ d : ι → κ → ℤ, ∀ Y : Matrix ι κ S⸨X⸩,
      Y.map (rescale p) * diagonal (fun j ↦ single (v j) (B j)) =
        diagonal (fun i ↦ single (u i) (A i)) * Y ↔
      ∃ D : Matrix ι κ S, ∀ i j, Y i j = single (d i j) (D i j) ∧
        (D i j ≠ 0 → u i = v j ∧ ↑(p ^ d i j) * B j = A i) := by
  have hex (i : ι) (j : κ) : ∃ d : ℤ, u i = v j → ∀ k : ℤ,
      ↑(p ^ k) * B j = A i → k = d := by
    by_cases h : ∃ k : ℤ, ↑(p ^ k) * B j = A i
    · obtain ⟨d, hd⟩ := h
      refine ⟨d, fun huv k hk ↦ injective_zpow_iff_not_isOfFinOrder.mpr hp (Units.ext ?_)⟩
      have hb : B j ≠ 0 := (hne i j huv).elim (fun ha hb ↦ ha (by rw [← hd, hb, mul_zero])) id
      exact mul_right_cancel₀ hb (hk.trans hd.symm)
    exact ⟨0, fun _ k hk ↦ (h ⟨k, hk⟩).elim⟩
  choose d hd using hex
  refine ⟨d, fun Y ↦ ?_⟩
  rw [map_rescale_mul_diagonal_single_eq_iff_of_nonresonant
    (fun i j h ↦ (isRegular_iff_ne_zero.mpr (hA i j h)).left)
    (fun i j h ↦ (isRegular_iff_ne_zero.mpr (hB i j h)).left)
    d (fun i j huv k hk ↦ (isRegular_iff_ne_zero.mpr
      (sub_ne_zero.mpr (fun he ↦ hk (hd i j huv k he)))).left)]
  refine exists_congr fun D ↦ forall_congr' fun i ↦ forall_congr' fun j ↦ and_congr_right' ?_
  rw [mul_eq_zero, sub_eq_zero]
  tauto

end Nonresonant
end TauCeti.LaurentSeries
