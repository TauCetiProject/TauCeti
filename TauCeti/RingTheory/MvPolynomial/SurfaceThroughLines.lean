/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Data.Nat.Cast.Order.Field
import TauCeti.Combinatorics.Enumerative.RandomOrder
import TauCeti.LinearAlgebra.AffineSpace.Transverse
import TauCeti.RingTheory.MvPolynomial.Bezout.LineIntersection
import TauCeti.RingTheory.MvPolynomial.VanishingOnFinset

/-!
# Surfaces of low degree through lines

A line of `Kⁿ` is an affine subspace of `σ → K` whose direction has dimension one, and the zero
set of a polynomial `P` is Mathlib's `MvPolynomial.zeroLocus K (Ideal.span {P})`. A polynomial of
total degree `d` that vanishes at `d + 1` points of a line vanishes on the whole line. This turns
vanishing on lines into finitely many linear conditions, and so gives basic facts about zero
sets of polynomials of low degree containing given lines, over every field:

* finitely many lines lie in the zero set of a nonzero polynomial of total degree at most `b` as
  soon as `b + 1` times their number is less than `(b + n choose n)`, the dimension of the space of
  polynomials of total degree at most `b`; in particular, for `n ≥ 3`, any `L` lines of `Kⁿ` lie in
  the zero set of a nonzero polynomial of total degree at most `√(6 L)`, and any three lines in that
  of one of total degree at most two;
* a polynomial that vanishes on more pairwise disjoint sets than its total degree vanishes on
  every line meeting all of them; in particular a polynomial of total degree at most two that
  vanishes on three pairwise disjoint lines vanishes on every line that meets all three.

The degree can be lowered when the lines meet one another in many points: this is the *degree
reduction* of Guth and Katz. If each of `L` lines of `Kⁿ`, `n ≥ 3`, contains at least `A > 0` points
that lie on other lines of the family, then the lines lie in the zero set of a nonzero polynomial of
total degree at most `3 L / A`.

Guth and Katz choose a random subset of the lines, use the polynomial for the subset and repeat the
argument for the lines on which it does not vanish. Here all the lines are treated at once, in a
suitable order. Take the lines from the last to the first. When the turn of a line comes, the
polynomial already vanishes where the line meets later ones, so for a line with `d` points on later
lines, `b + 1 - d` further points suffice in degree `b`. In a uniformly random order, `d` takes at
least `a + 1` values with equal probability for a line with at least `a` points on other lines, so
the mean number of further points on a line is at most `(b + 1) (b + 2) / (2 (a + 1))`
(`Numbering.exists_sum_sub_card_filter_lt_le`). This gives an explicit constant and holds over every
field, finite fields included.

Together, three pairwise disjoint lines of `Kⁿ`, `n ≥ 3`, lie in the zero set of a nonzero
polynomial of total degree at most two, and that zero set contains every line meeting all three.
Informally, over `ℝ` this is the quadric through three skew lines that is used, for instance, in
Guth and Katz's work on the Erdős distinct distances problem; nothing here proves that the zero set
is a surface.

## Main results

* `MvPolynomial.line_subset_zeroLocus_of_totalDegree_lt_card`: a polynomial vanishing at more
  points of a line than its total degree vanishes on the line.
* `TauCeti.exists_card_le_forall_line_subset_zeroLocus`: for a polynomial of total degree at most
  `b` that vanishes at given points of a line, `b + 1` minus their number further points suffice.
* `TauCeti.exists_ne_zero_totalDegree_le_lines_subset_zeroLocus`: finitely many lines lie in
  the zero set of a nonzero polynomial of total degree at most `b` when
  `(number of lines) * (b + 1) < (b + n choose n)`.
* `TauCeti.exists_ne_zero_totalDegree_le_lines_subset_zeroLocus_of_le_card`: the same when each
  line contains at least `a` points on other lines and
  `(number of lines) * (b + 1) * (b + 2) / 2 < (a + 1) * (b + n choose n)`.
* `TauCeti.exists_ne_zero_totalDegree_le_sqrt_lines_subset_zeroLocus`: for `n ≥ 3`, any `L` lines
  lie in the zero set of a nonzero polynomial of total degree at most `√(6 L)`.
* `TauCeti.exists_ne_zero_totalDegree_le_div_lines_subset_zeroLocus`: **degree reduction**, the
  bound `3 L / A` when each line contains at least `A` points on other lines.
* `TauCeti.exists_ne_zero_totalDegree_le_two_three_lines_subset_zeroLocus`: for `n ≥ 3`, any three
  lines of `Kⁿ` lie in the zero set of a nonzero polynomial of total degree at most `2`.
* `MvPolynomial.line_subset_zeroLocus_of_pairwise_disjoint`: a polynomial vanishing on pairwise
  disjoint sets, more of them than its total degree, vanishes on every line meeting all of them.

## References

* L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math.
  181 (2015), 155–190; degree reduction is in the proof of Theorem 2.10, in Section 3.
* L. Guth, *Algebraic structure and degree reduction*, lecture notes, 2012: the bound of order `√L`
  for `L` lines and a sketch of degree reduction by random sampling.
-/

public section

open Finset Function

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- A polynomial that vanishes at more points of a line than its total degree vanishes at every
point of the line. Here a line is an affine subspace whose direction has dimension one. -/
theorem line_subset_zeroLocus_of_totalDegree_lt_card (P : MvPolynomial σ K)
    {ℓ : AffineSubspace K (σ → K)} (hℓ : Module.finrank K ℓ.direction = 1) {S : Finset (σ → K)}
    (hSℓ : (S : Set (σ → K)) ⊆ ℓ) (hSP : (S : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}))
    (hS : P.totalDegree < #S) : (ℓ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}) := by
  have hZ : zeroLocus K (Ideal.span {P}) = zeroSet P := by
    ext x
    simp [zeroLocus_span]
  rw [hZ] at hSP ⊢
  by_contra h
  have hℓP : ((ℓ : Set (σ → K)) ∩ zeroSet P).encard ≤ P.totalDegree := by
    simpa only [AffineMap.coe_id, Set.preimage_id] using
      encard_line_inter_zeroSet_le (AffineMap.id K (σ → K)) hℓ (f := P)
        (by simpa only [AffineMap.coe_id, Set.preimage_id] using h)
  have hle := (Set.encard_le_encard (Set.subset_inter hSℓ hSP)).trans hℓP
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hle
  exact hS.not_ge hle

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- Let `X` be a finite set of points of a line. A polynomial of total degree at most `b` that
vanishes on `X` and at `b + 1 - #X` further points, suitably chosen on the line and independent of
the polynomial, vanishes on the whole line. The field is arbitrary: over a finite field the line may
have fewer than `b + 1` points, and then the further points are all the remaining ones. -/
theorem exists_card_le_forall_line_subset_zeroLocus {ℓ : AffineSubspace K (σ → K)}
    (hℓ : Module.finrank K ℓ.direction = 1) (b : ℕ) {X : Finset (σ → K)}
    (hX : (X : Set (σ → K)) ⊆ ℓ) :
    ∃ R : Finset (σ → K), #R ≤ b + 1 - #X ∧ ∀ Q : MvPolynomial σ K, Q.totalDegree ≤ b →
      (X : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) →
      (R : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) →
      (ℓ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
  classical
  by_cases h : ∃ Y : Finset (σ → K), X ⊆ Y ∧ (Y : Set (σ → K)) ⊆ ℓ ∧ b + 1 ≤ #Y
  · -- Complete `X` to a set `Y'` of `b + 1` points of the line, or take `X` if it is larger.
    obtain ⟨Y, hXY, hYℓ, hY⟩ := h
    obtain ⟨Y', hXY', hY'Y, hY'⟩ :=
      exists_subsuperset_card_eq hXY (le_max_right (b + 1) #X) (max_le hY (card_le_card hXY))
    refine ⟨Y' \ X, by rw [card_sdiff_of_subset hXY', hY']; omega, fun Q hQ hQX hQR ↦ ?_⟩
    refine line_subset_zeroLocus_of_totalDegree_lt_card Q hℓ
      ((coe_subset.2 hY'Y).trans hYℓ) (fun x hx ↦ ?_) (by omega)
    by_cases hxX : x ∈ X
    · exact hQX hxX
    · exact hQR (mem_sdiff.2 ⟨hx, hxX⟩)
  · -- The line has at most `b` points.
    have hfin : (ℓ : Set (σ → K)).Finite := by
      by_contra hinf
      obtain ⟨Y, hYfin, hXY, hYℓ, hY⟩ := Set.Infinite.exists_superset_ncard_eq hinf hX
        X.finite_toSet (k := max (b + 1) #X) (by simp)
      lift Y to Finset (σ → K) using hYfin
      rw [Set.ncard_coe_finset] at hY
      exact h ⟨Y, coe_subset.1 hXY, hYℓ, by omega⟩
    have hXfin : X ⊆ hfin.toFinset := fun x hx ↦ hfin.mem_toFinset.2 (hX hx)
    refine ⟨hfin.toFinset \ X, ?_, fun Q _ hQX hQR x hx ↦ ?_⟩
    · have : ¬ b + 1 ≤ #hfin.toFinset := fun hb ↦ h ⟨_, hXfin, by simp, hb⟩
      rw [card_sdiff_of_subset hXfin]
      omega
    · by_cases hxX : x ∈ X
      · exact hQX hxX
      · exact hQR (mem_sdiff.2 ⟨hfin.mem_toFinset.2 hx, hxX⟩)

/-- Finitely many lines of `Kⁿ`, where `n = card σ`, lie in the zero set of a nonzero polynomial of
total degree at most `b` as soon as `b + 1` times their number is less than `(b + n choose n)`,
the dimension of the space of polynomials of total degree at most `b`. The field `K` is
arbitrary. -/
theorem exists_ne_zero_totalDegree_le_lines_subset_zeroLocus [Fintype σ] {ι : Type*} [Fintype ι]
    (ℓ : ι → AffineSubspace K (σ → K)) (hℓ : ∀ i, Module.finrank K (ℓ i).direction = 1) (b : ℕ)
    (hcard : Fintype.card ι * (b + 1) < (b + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ Q.totalDegree ≤ b ∧
      ∀ i, (ℓ i : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
  classical
  -- On each line, `b + 1` points at which vanishing in degree at most `b` forces vanishing on it.
  choose S hSb hS using fun i ↦
    exists_card_le_forall_line_subset_zeroLocus (hℓ i) b (X := ∅) (by simp)
  obtain ⟨Q, hQ, hQb, hQS⟩ := exists_ne_zero_totalDegree_le_eval_eq_zero (univ.biUnion S) b
    ((card_biUnion_le_card_mul _ _ _ fun i _ ↦ hSb i).trans_lt hcard)
  refine ⟨Q, hQ, hQb, fun i ↦ hS i Q hQb (by simp) fun x hx ↦ ?_⟩
  simpa [zeroLocus_span] using hQS x (mem_biUnion.2 ⟨i, mem_univ i, hx⟩)

/-- **Degree reduction for lines with many intersection points.** Let each of finitely many lines of
`Kⁿ`, where `n = card σ`, contain at least `a` points that lie on other lines of the family. Then
the lines lie in the zero set of a nonzero polynomial of total degree at most `b` as soon as
`(b + 1) (b + 2) / 2` times their number is less than `a + 1` times `(b + n choose n)`. Compared
with `TauCeti.exists_ne_zero_totalDegree_le_lines_subset_zeroLocus`, the number of lines may be
larger by a factor of about `2 a / b`. The field `K` is arbitrary. -/
theorem exists_ne_zero_totalDegree_le_lines_subset_zeroLocus_of_le_card [Fintype σ] {ι : Type*}
    [Fintype ι] (ℓ : ι → AffineSubspace K (σ → K))
    (hℓ : ∀ i, Module.finrank K (ℓ i).direction = 1) {a : ℕ}
    (ha : ∀ i, ∃ S : Finset (σ → K), a ≤ #S ∧ ∀ y ∈ S, y ∈ ℓ i ∧ ∃ j, ℓ j ≠ ℓ i ∧ y ∈ ℓ j) (b : ℕ)
    (hcard : Fintype.card ι * (b + 2).choose 2 <
      (a + 1) * (b + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ Q.totalDegree ≤ b ∧
      ∀ i, (ℓ i : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
  classical
  -- Through each of the given points `T i` of the line `ℓ i` choose another line `ℓ (c i y)`.
  choose T hTa hTℓ using ha
  have hc (i : ι) (y : σ → K) : ∃ j, y ∈ T i → ℓ j ≠ ℓ i ∧ y ∈ ℓ j := by
    by_cases hy : y ∈ T i
    · obtain ⟨j, hj⟩ := (hTℓ i y hy).2
      exact ⟨j, fun _ ↦ hj⟩
    · exact ⟨i, fun h ↦ absurd h hy⟩
  choose c hc using hc
  -- Two distinct lines share at most one point, so these other lines are distinct.
  have hinj (i : ι) : Set.InjOn (c i) (T i) := fun y hy z hz hyz ↦
    AffineSubspace.subsingleton_inter_of_finrank_direction_eq_one (hℓ i) (hℓ (c i y))
      (hc i y hy).1.symm ⟨(hTℓ i y hy).1, (hc i y hy).2⟩ ⟨(hTℓ i z hz).1, hyz ▸ (hc i z hz).2⟩
  -- Order the lines so that many of these points lie on later lines.
  obtain ⟨f, hf⟩ := Numbering.exists_sum_sub_card_filter_lt_le (N := fun i ↦ (T i).image (c i))
    (a := a) (fun i hi ↦ by
      obtain ⟨y, hy, hyi⟩ := mem_image.1 hi
      exact (hc i y hy).1 (congrArg ℓ hyi))
    (fun i ↦ by rw [card_image_of_injOn (hinj i)]; exact hTa i) (b + 1)
  let X (i : ι) : Finset (σ → K) := {y ∈ T i | f i < f (c i y)}
  have hX (i : ι) : #{j ∈ (T i).image (c i) | f i < f j} = #(X i) := by
    rw [filter_image, card_image_of_injOn ((hinj i).mono (filter_subset _ _))]
  simp only [hX] at hf
  -- On each line choose enough further points for vanishing in degree at most `b`.
  choose R hRb hR using fun i ↦ exists_card_le_forall_line_subset_zeroLocus (hℓ i) b
    (X := X i) fun y hy ↦ (hTℓ i y (mem_filter.1 hy).1).1
  have hRcard : #(univ.biUnion R) < (b + Fintype.card σ).choose (Fintype.card σ) := by
    refine lt_of_mul_lt_mul_left (hcard.trans_le' (hf.trans' ?_)) (Nat.zero_le (a + 1))
    exact Nat.mul_le_mul_left _ (card_biUnion_le.trans (sum_le_sum fun i _ ↦ hRb i))
  obtain ⟨Q, hQ, hQb, hQR⟩ := exists_ne_zero_totalDegree_le_eval_eq_zero _ b hRcard
  -- The polynomial vanishes on the last line, then on the one before it, and so on.
  have key (k : Fin (Fintype.card ι)) :
      (ℓ (f.symm k) : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
    induction k using WellFoundedGT.induction with
    | ind k ih =>
      refine hR _ Q hQb (fun y hy ↦ ?_) fun x hx ↦ ?_
      · obtain ⟨hyT, hlt⟩ := mem_filter.1 hy
        rw [Equiv.apply_symm_apply] at hlt
        have := ih _ hlt
        rw [Equiv.symm_apply_apply] at this
        exact this (hc _ y hyT).2
      · simpa [zeroLocus_span] using hQR x (mem_biUnion.2 ⟨_, mem_univ _, hx⟩)
  exact ⟨Q, hQ, hQb, fun i ↦ f.symm_apply_apply i ▸ key (f i)⟩

/-- For `n ≥ 3`, `(b + 1) (b + 2) (b + 3) / 6` is at most `(b + n choose n)`. -/
private theorem mul_le_six_mul_choose {n : ℕ} (hn : 3 ≤ n) (b : ℕ) :
    (b + 1) * (b + 2) * (b + 3) ≤ 6 * (b + n).choose n := by
  have h : (b + 3).choose 3 ≤ (b + n).choose n := by
    rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
    exact Nat.choose_le_choose b (by omega)
  calc (b + 1) * (b + 2) * (b + 3) = (b + 3).descFactorial 3 := by
        simp only [Nat.descFactorial, Nat.add_one_sub_one, Nat.sub_zero,
          show b + 3 - 2 = b + 1 by omega]
        ring
    _ = 6 * (b + 3).choose 3 := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ 6 * (b + n).choose n := Nat.mul_le_mul_left 6 h

/-- For `n = card σ ≥ 3`, any `L` lines of `Kⁿ` lie in the zero set of a nonzero polynomial of total
degree at most `√(6 L)`, which is at most `4 √L`. The field `K` is arbitrary. -/
theorem exists_ne_zero_totalDegree_le_sqrt_lines_subset_zeroLocus [Fintype σ]
    (hσ : 3 ≤ Fintype.card σ) {ι : Type*} [Fintype ι] (ℓ : ι → AffineSubspace K (σ → K))
    (hℓ : ∀ i, Module.finrank K (ℓ i).direction = 1) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ (Q.totalDegree : ℝ) ≤ √(6 * Fintype.card ι) ∧
      ∀ i, (ℓ i : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
  obtain ⟨Q, hQ, hQb, hQℓ⟩ := exists_ne_zero_totalDegree_le_lines_subset_zeroLocus ℓ hℓ
    (Nat.sqrt (6 * Fintype.card ι)) (by
      have h := Nat.lt_succ_sqrt (6 * Fintype.card ι)
      have h' := mul_le_six_mul_choose hσ (Nat.sqrt (6 * Fintype.card ι))
      rw [Nat.succ_eq_add_one] at h
      nlinarith)
  refine ⟨Q, hQ, ?_, hQℓ⟩
  exact (Nat.cast_le.2 hQb).trans
    (by simpa using Real.nat_sqrt_le_real_sqrt (a := 6 * Fintype.card ι))

/-- **Degree reduction.** For `n = card σ ≥ 3`, let each of `L` lines of `Kⁿ` contain at least
`A > 0` points that lie on other lines of the family. Then the lines lie in the zero set of a
nonzero polynomial of total degree at most `3 L / A`. The hypothesis counts points, not lines: many
lines through one common point give `A = 1`. The field `K` is arbitrary. -/
theorem exists_ne_zero_totalDegree_le_div_lines_subset_zeroLocus [Fintype σ]
    (hσ : 3 ≤ Fintype.card σ) {ι : Type*} [Fintype ι] (ℓ : ι → AffineSubspace K (σ → K))
    (hℓ : ∀ i, Module.finrank K (ℓ i).direction = 1) {A : ℝ} (hA : 0 < A)
    (h : ∀ i, ∃ S : Finset (σ → K), A ≤ #S ∧ ∀ y ∈ S, y ∈ ℓ i ∧ ∃ j, ℓ j ≠ ℓ i ∧ y ∈ ℓ j) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ (Q.totalDegree : ℝ) ≤ 3 * Fintype.card ι / A ∧
      ∀ i, (ℓ i : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
  set L := Fintype.card ι
  set b := 3 * L / (⌈A⌉₊ + 1)
  obtain ⟨Q, hQ, hQb, hQℓ⟩ := exists_ne_zero_totalDegree_le_lines_subset_zeroLocus_of_le_card ℓ hℓ
    (a := ⌈A⌉₊) (fun i ↦ (h i).imp fun S hS ↦ ⟨Nat.ceil_le.2 hS.1, hS.2⟩) b (by
      have hb : 3 * L < (⌈A⌉₊ + 1) * (b + 1) := Nat.lt_mul_div_succ _ (Nat.succ_pos _)
      have hc : (b + 2).choose 2 * 2 = (b + 1) * (b + 2) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
        simp [Nat.mul_comm]
      have h6 := mul_le_six_mul_choose hσ b
      refine lt_of_mul_lt_mul_left (a := 6) ?_ (Nat.zero_le 6)
      calc 6 * (L * (b + 2).choose 2) = 3 * L * ((b + 1) * (b + 2)) := by rw [← hc]; ring
        _ < (⌈A⌉₊ + 1) * (b + 1) * ((b + 1) * (b + 2)) := by gcongr
        _ ≤ (⌈A⌉₊ + 1) * ((b + 1) * (b + 2) * (b + 3)) := by
          rw [mul_assoc, mul_comm (b + 1) ((b + 1) * (b + 2))]
          gcongr
          omega
        _ ≤ (⌈A⌉₊ + 1) * (6 * (b + Fintype.card σ).choose (Fintype.card σ)) := by gcongr
        _ = _ := by ring)
  refine ⟨Q, hQ, (Nat.cast_le.2 hQb).trans ?_, hQℓ⟩
  calc (b : ℝ) ≤ (3 * L : ℕ) / (⌈A⌉₊ + 1 : ℕ) := Nat.cast_div_le
    _ ≤ 3 * L / A := by
      push_cast
      gcongr
      linarith [Nat.le_ceil A]

/-- For `n = card σ ≥ 3`, any three lines of `Kⁿ` lie in the zero set of a nonzero polynomial of
total degree at most `2`. This is the case of three lines and degree two of
`TauCeti.exists_ne_zero_totalDegree_le_lines_subset_zeroLocus`, as `3 * 3 < (n + 2 choose 2)`. -/
theorem exists_ne_zero_totalDegree_le_two_three_lines_subset_zeroLocus [Fintype σ]
    (hσ : 3 ≤ Fintype.card σ) {ℓ₁ ℓ₂ ℓ₃ : AffineSubspace K (σ → K)}
    (h₁ : Module.finrank K ℓ₁.direction = 1) (h₂ : Module.finrank K ℓ₂.direction = 1)
    (h₃ : Module.finrank K ℓ₃.direction = 1) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
      (ℓ₁ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) ∧
      (ℓ₂ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) ∧
      (ℓ₃ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {Q}) := by
  have hcard : Fintype.card (Fin 3) * (2 + 1) < (2 + Fintype.card σ).choose (Fintype.card σ) := by
    rw [Nat.choose_symm_of_eq_add (add_comm 2 _)]
    calc Fintype.card (Fin 3) * (2 + 1) < Nat.choose 5 2 := by decide
      _ ≤ (2 + Fintype.card σ).choose 2 := Nat.choose_le_choose 2 (by omega)
  obtain ⟨Q, hQ, hQ2, hQℓ⟩ := exists_ne_zero_totalDegree_le_lines_subset_zeroLocus ![ℓ₁, ℓ₂, ℓ₃]
    (fun i ↦ by fin_cases i <;> assumption) 2 hcard
  exact ⟨Q, hQ, hQ2, hQℓ 0, hQℓ 1, hQℓ 2⟩

end TauCeti

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- A polynomial that vanishes on pairwise disjoint sets `s i`, more of them than its total degree,
vanishes on every line that meets all of them. In particular a polynomial of total degree at most
`2` that vanishes on three pairwise disjoint lines vanishes on every line meeting all three. -/
theorem line_subset_zeroLocus_of_pairwise_disjoint {ι : Type*} [Fintype ι] (P : MvPolynomial σ K)
    {s : ι → Set (σ → K)} (hs : Pairwise (Disjoint on s))
    (hsP : ∀ i, s i ⊆ zeroLocus K (Ideal.span {P})) (hP : P.totalDegree < Fintype.card ι)
    {ℓ : AffineSubspace K (σ → K)} (hℓ : Module.finrank K ℓ.direction = 1)
    (hℓs : ∀ i, ((ℓ : Set (σ → K)) ∩ s i).Nonempty) :
    (ℓ : Set (σ → K)) ⊆ zeroLocus K (Ideal.span {P}) := by
  classical
  choose x hxℓ hxs using hℓs
  -- The chosen meeting points are distinct, since the sets `s i` are pairwise disjoint.
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hs hne) (hxs i) (hij ▸ hxs j)
  refine line_subset_zeroLocus_of_totalDegree_lt_card P hℓ (S := univ.image x) ?_ ?_ ?_
  · simpa [Set.range_subset_iff] using hxℓ
  · simpa [Set.range_subset_iff] using fun i ↦ hsP i (hxs i)
  · rwa [card_image_of_injective _ hinj, card_univ]

end MvPolynomial
