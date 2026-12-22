/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.FixedPoint

import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.Order.Group.Finite

/-!
# The orbit zeta function of closed words in signed letters

Let `J` be a finite alphabet whose letters `j` carry exponents `A j` of positive period
`N (A j) > 0` and integer weights `β j`, and let `b = ∑ⱼ β j e^(A j)` be the series of the letters.
A closed word is a periodic point of the shift `shift 1` on the sequences `ℕ → J`; one of period
`n` reads the word `y 0 ⋯ y (n - 1)` repeated forever. Give it the sum of the exponents and the
product of the weights of its first `n` letters. Weighting each closed word by `c / n` times its
weight, the closed words of length `n` together contribute `c bⁿ / n`, so all of them sum to

`∑_{n > 0} c bⁿ / n = -c log (1 - b)`

(`TauCeti.NovikovSeries.hasSum_single_div_neg_zsmul_log_one_sub`).

Sorted by periodic orbit, this is an orbit logarithm (`TauCeti.NovikovSeries.orbitLog`). A
primitive closed word, a periodic orbit of the shift represented by a sequence `x i` of least
period `d i`, has the class `∑_{m < d i} A (x i m)`, and its `k`-fold iterate has the sign
`c (∏_{m < d i} β (x i m)) ^ k`. The orbit logarithm of these classes and signs is
`-c log (1 - b)` (`TauCeti.NovikovSeries.orbitLog_shift_eq_neg_zsmul_log_one_sub`). So the orbit
zeta function of the closed words is `(1 - b) ^ (-c)`: its product with `(1 - b) ^ c` is `1` for
`c ≥ 0` (`TauCeti.NovikovSeries.orbitZeta_shift_mul_one_sub_pow_eq_one`), and it is `(1 - b) ^ c`
when the signs are those of `-c` (`TauCeti.NovikovSeries.orbitZeta_shift_neg_eq_one_sub_pow`).
For `c = 1` these are `(1 - b)⁻¹` and `1 - b`.

This is the algebraic part of the change of a zeta function of closed orbits at the cancellation of
two critical points of a circle-valued Morse function, or of two generators of a Floer complex.
Once the closed orbits created or destroyed with the pair are identified with the closed words in
the flow lines that leave the pair and return to it, letters weighted by their signs, they
contribute the factor `(1 - b)^(∓1)` by which the zeta function jumps, `b` being the signed count
of the returns. That identification is geometric and is not part of this file. Added to a family
of other closed orbits, whose zeta function is multiplied by theirs
(`TauCeti.NovikovSeries.orbitZeta_sumElim`), the closed words with the letters weighted by `-β`
change the zeta function by `(1 + b)⁻¹`, and with the signs negated by `1 + b`
(`TauCeti.NovikovSeries.orbitZeta_sumElim_shift_mul_one_add`,
`TauCeti.NovikovSeries.orbitZeta_sumElim_shift_neg_eq_mul_one_add`). This is the form in which the
entry joining a cancelling pair of generators is `1 + b`.

## Main results

* `TauCeti.NovikovSeries.period_shift_pos`, `TauCeti.NovikovSeries.tendsto_period_shift`: the
  classes of the primitive closed words have positive periods, only finitely many below each
  cutoff, as an orbit family must.
* `TauCeti.NovikovSeries.hasSum_single_div_neg_zsmul_log_one_sub`: the closed words sum to
  `-c log (1 - b)`.
* `TauCeti.NovikovSeries.orbitLog_shift_eq_neg_zsmul_log_one_sub`: the orbit logarithm of the
  primitive closed words is `-c log (1 - b)`.
* `TauCeti.NovikovSeries.orbitZeta_shift_mul_one_sub_pow_eq_one`,
  `TauCeti.NovikovSeries.orbitZeta_shift_neg_eq_one_sub_pow`: their orbit zeta function is
  `(1 - b) ^ (-c)`.
* `TauCeti.NovikovSeries.orbitZeta_sumElim_shift_mul_one_add`,
  `TauCeti.NovikovSeries.orbitZeta_sumElim_shift_neg_eq_mul_one_add`: adding the closed words to a
  family of orbits, with the letters weighted by `-β`, multiplies its zeta function by
  `(1 + b)⁻¹`, and with the signs negated by `1 + b`.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  the change of the zeta function at a birth or death of a pair of critical points.
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
-/

public section

noncomputable section

open Filter Finset Function SymbolicDynamics.FullShift

namespace TauCeti.NovikovSeries

section Word

variable {J : Type*}

/-- The pairs `(n, y)` of a period `n > 0` and a periodic point `y` of period `n` of the shift. -/
private abbrev PeriodicPair (J : Type*) :=
  {q : ℕ × (ℕ → J) // 0 < q.1 ∧ IsPeriodicPt (shift (1 : ℕ)) q.1 q.2}

end Word

variable {J H : Type*} [AddCommMonoid H] {N : H →+ ℝ} (K : Type*) [CommRing K] [Algebra ℚ K]
  {A : J → H}

/-- The exponent of a periodic pair `(n, y)`: the sum of the exponents of the first `n` letters. -/
private def pairExponent (A : J → H) (q : PeriodicPair J) : H :=
  ∑ m ∈ range q.val.1, A (q.val.2 m)

/-- The sign of a periodic pair `(n, y)`: `c` times the product of the weights of the first `n`
letters. -/
private def pairSign (β : J → ℤ) (c : ℤ) (q : PeriodicPair J) : ℤ :=
  c * ∏ m ∈ range q.val.1, β (q.val.2 m)

/-- The term of the closed word of a word `w` of length `n + 1`: `c / (n + 1)` times the product of
the monomials of its letters. -/
private theorem single_wordEquivPeriodicPair (β : J → ℤ) (c : ℤ) {n : ℕ} (w : Fin (n + 1) → J) :
    (single (pairExponent A (wordEquivPeriodicPair ⟨n, w⟩))
        (algebraMap ℚ K ((pairSign β c (wordEquivPeriodicPair ⟨n, w⟩) : ℚ) /
          (wordEquivPeriodicPair ⟨n, w⟩).val.1)) : NovikovSeries K H N) =
      ((c : ℚ) / (n + 1 : ℕ)) • ∏ i, (single (A (w i)) (β (w i) : K) : NovikovSeries K H N) := by
  have hprod : ∏ i, (single (A (w i)) (β (w i) : K) : NovikovSeries K H N) =
      single (∑ i, A (w i)) (∏ i, (β (w i) : K)) := by
    simp only [← ofAddMonoidAlgebra_single, ← map_prod, AddMonoidAlgebra.prod_single]
  have hlen : (wordEquivPeriodicPair ⟨n, w⟩).val.1 = n + 1 := by simp
  rw [hprod, smul_single]
  simp only [pairExponent, pairSign, hlen, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ A ((wordEquivPeriodicPair ⟨n, w⟩).val.2 m)), ← Fin.prod_univ_eq_prod_range
    (fun m ↦ β ((wordEquivPeriodicPair ⟨n, w⟩).val.2 m)), wordEquivPeriodicPair_apply_snd_coe]
  congr 1
  rw [Algebra.smul_def, ← Int.cast_prod, ← map_intCast (algebraMap ℚ K),
    ← (algebraMap ℚ K).map_mul]
  congr 1
  push_cast
  ring

/-- A word of length `n + 1` has period at least `(n + 1) a` when every letter has period at least
`a`. -/
private theorem le_period_pairExponent {a : ℝ} (ha : ∀ j, a ≤ N (A j)) (q : PeriodicPair J) :
    q.val.1 * a ≤ N (pairExponent A q) := by
  rw [pairExponent, map_sum]
  simpa using card_nsmul_le_sum (range q.val.1) (fun m ↦ N (A (q.val.2 m))) a fun m _ ↦ ha _

/-- Only finitely many periodic pairs have an exponent of period below a given bound. -/
private theorem finite_setOf_period_pairExponent_lt [Finite J] (hA : ∀ j, 0 < N (A j)) (C : ℝ) :
    {q : PeriodicPair J | N (pairExponent A q) < C}.Finite := by
  obtain ⟨a, ha, haA⟩ := exists_pos_forall_add_le_of_forall_lt hA
  simp only [zero_add] at haA
  refine (finite_setOf_periodicPair_fst_lt ⌈C / a⌉₊).subset fun q hq ↦ Nat.lt_ceil.2 ?_
  rw [lt_div_iff₀ ha]
  exact (le_period_pairExponent haA q).trans_lt hq

/-- The terms of the closed words, indexed by the periodic pairs, are summable. -/
private theorem summable_single_pair [Finite J] (hA : ∀ j, 0 < N (A j)) (β : J → ℤ) (c : ℤ) :
    Summable fun q : PeriodicPair J ↦ (single (pairExponent A q)
      (algebraMap ℚ K ((pairSign β c q : ℚ) / q.val.1)) : NovikovSeries K H N) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (hasBasis_nhds_zero.tendsto_right_iff.2 fun C _ ↦ eventually_cofinite.2 ?_)
  -- A term outside the period filtration at `C` comes from a pair of period below `C`.
  exact (finite_setOf_period_pairExponent_lt hA C).subset fun q hq ↦
    not_le.1 fun hC ↦ hq (antitone_periodFiltration hC (single_mem_periodFiltration _ _))

omit [Algebra ℚ K] in
/-- The series of the letters lies in the nonnegative subring. -/
private theorem sum_single_mem_nonnegSubring [Fintype J] (hA : ∀ j, 0 < N (A j)) (β : J → ℤ) :
    ∑ j, (single (A j) (β j : K) : NovikovSeries K H N) ∈ nonnegSubring K N :=
  sum_mem fun j _ ↦ single_mem_nonnegSubring (hA j).le _

omit [Algebra ℚ K] in
/-- The series of the letters lies in the positive ideal. -/
private theorem sum_single_mem_posIdeal [Fintype J] (hA : ∀ j, 0 < N (A j)) (β : J → ℤ) :
    (⟨_, sum_single_mem_nonnegSubring K hA β⟩ : nonnegSubring K N) ∈ posIdeal K N := by
  have he : (⟨_, sum_single_mem_nonnegSubring K hA β⟩ : nonnegSubring K N) =
      ∑ j, ⟨single (A j) (β j : K), single_mem_nonnegSubring (hA j).le _⟩ :=
    Subtype.ext (by simp)
  exact he ▸ Ideal.sum_mem (posIdeal K N) fun j _ ↦ single_mem_posIdeal (hA j) (β j : K)

variable [Fintype J]

/-- `exp (n • log (1 - b)) = (1 - b) ^ n` for the series `b` of the letters and an integer `n`,
`1 - b` being a principal unit of the positive ideal. -/
private theorem exp_zsmul_log_one_sub_sum_single (hA : ∀ j, 0 < N (A j))
    (β : J → ℤ) (n : ℤ) :
    NormedSpace.exp (n • NormedSpace.log (1 - ∑ j, single (A j) (β j : K))) =
      ((↑(unitsOneSub (sum_single_mem_posIdeal K hA β) ^ n) : nonnegSubring K N) :
        NovikovSeries K H N) := by
  have hu : unitsOneSub (sum_single_mem_posIdeal K hA β) ∈ (posIdeal K N).principalUnitGroup :=
    Ideal.mem_principalUnitGroup.2 (by simpa using neg_mem (sum_single_mem_posIdeal K hA β))
  simpa using congrArg Subtype.val (Ideal.exp_zsmul_log (posIdeal K N)
    (fun _ ↦ isTopologicallyNilpotent_of_mem_posIdeal') ⟨_, hu⟩ n)

/-- **The closed words sum to `-c log (1 - b)`.** For a finite alphabet whose letters `j` have
exponents `A j` of positive period and integer weights `β j`, let `b = ∑ⱼ β j e^(A j)`. Give the
periodic point `y` of period `n` of the shift the exponent `∑_{m < n} A (y m)` and the sign
`c ∏_{m < n} β (y m)`. Then the terms `sign / n · e^exponent` of the pairs `(n, y)` sum to
`-c log (1 - b)`. -/
theorem hasSum_single_div_neg_zsmul_log_one_sub (hA : ∀ j, 0 < N (A j)) (β : J → ℤ) (c : ℤ) :
    HasSum (fun q : {q : ℕ × (ℕ → J) // 0 < q.1 ∧ IsPeriodicPt (shift (1 : ℕ)) q.1 q.2} ↦
        (single (∑ m ∈ range q.val.1, A (q.val.2 m))
          (algebraMap ℚ K (((c * ∏ m ∈ range q.val.1, β (q.val.2 m) : ℤ) : ℚ) / q.val.1)) :
            NovikovSeries K H N))
      (-(c • NormedSpace.log (1 - ∑ j, single (A j) (β j : K)))) := by
  rw [← wordEquivPeriodicPair.hasSum_iff]
  have hsum := wordEquivPeriodicPair.summable_iff.2 (summable_single_pair K hA β c)
  -- The words of length `n + 1` contribute `c bⁿ⁺¹ / (n + 1)`.
  have hfib (n : ℕ) : HasSum (fun w : Fin (n + 1) → J ↦
      (single (pairExponent A (wordEquivPeriodicPair ⟨n, w⟩))
        (algebraMap ℚ K ((pairSign β c (wordEquivPeriodicPair ⟨n, w⟩) : ℚ) /
          (wordEquivPeriodicPair ⟨n, w⟩).val.1)) : NovikovSeries K H N))
      (((c : ℚ) / (n + 1 : ℕ)) •
        (∑ j, (single (A j) (β j : K) : NovikovSeries K H N)) ^ (n + 1)) := by
    simp only [single_wordEquivPeriodicPair, Fintype.sum_pow, smul_sum]
    exact hasSum_fintype _
  -- Summed over `n`, these are the terms of the series `-c log (1 - b)`.
  have hlog : HasSum (fun n : ℕ ↦ ((c : ℚ) / (n + 1 : ℕ)) •
      (∑ j, (single (A j) (β j : K) : NovikovSeries K H N)) ^ (n + 1))
      (-(c • NormedSpace.log (1 - ∑ j, single (A j) (β j : K)))) := by
    convert (hasSum_log_one_sub (sum_single_mem_posIdeal K hA β)).const_smul (-(c : ℚ)) using 1
    · funext n
      simp only [smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, div_eq_mul_inv]
    · simp only [neg_smul, Int.cast_smul_eq_zsmul]
  have h := hsum.hasSum
  rw [(h.sigma hfib).unique hlog] at h
  simpa only [pairExponent, pairSign, Function.comp_def] using h

variable {ι : Type*} {x : ι → ℕ → J}

omit [Fintype J] in
/-- **The closed words have positive periods.** If `x i` repeats a primitive word, the class
`∑_{m < d i} A (x i m)` of its `d i > 0` letters has positive period. -/
theorem period_shift_pos (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ))) (hA : ∀ j, 0 < N (A j))
    (i : ι) : 0 < N (∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m)) := by
  rw [map_sum]
  exact sum_pos (fun _ _ ↦ hA _)
    (nonempty_range_iff.2 (minimalPeriod_pos_of_mem_periodicPts (hx i)).ne')

omit [Fintype J] in
/-- **Only finitely many closed words lie below each cutoff.** If the `x i` represent the periodic
orbits of the shift, one for each orbit, the periods of their classes `∑_{m < d i} A (x i m)` tend
to infinity. -/
theorem tendsto_period_shift [Finite J] (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) :
    Tendsto (fun i ↦ N (∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m)))
      cofinite atTop := by
  -- Distinct orbits have distinct representatives, so they give distinct periodic pairs.
  let e : ι → PeriodicPair J := fun i ↦ ⟨(minimalPeriod (shift (1 : ℕ)) (x i), x i),
    minimalPeriod_pos_of_mem_periodicPts (hx i), isPeriodicPt_minimalPeriod _ _⟩
  have he : Injective e := fun i i' h ↦
    injective_of_existsUnique_iterate hx hrep (congrArg (fun q ↦ q.val.2) h)
  exact tendsto_atTop.2 fun C ↦ eventually_cofinite.2 <|
    ((finite_setOf_period_pairExponent_lt hA C).preimage he.injOn).subset fun _ hi ↦ not_le.1 hi

/-- **The orbit logarithm of the closed words.** For a finite alphabet whose letters `j` have
exponents `A j` of positive period and integer weights `β j`, let `b = ∑ⱼ β j e^(A j)`. Let `x i`
represent the periodic orbits of the shift on `ℕ → J`, one for each orbit, so that `x i` repeats a
primitive word of length `d i`, its least period. Give the orbit of `x i` the class
`∑_{m < d i} A (x i m)` and its `k`-fold iterate the sign `c (∏_{m < d i} β (x i m)) ^ k`. Then the
orbit logarithm of these classes and signs is `-c log (1 - b)`. -/
theorem orbitLog_shift_eq_neg_zsmul_log_one_sub (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) (β : J → ℤ) (c : ℤ) :
    orbitLog K N (fun i ↦ ∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m))
        (fun i k ↦ c * (∏ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), β (x i m)) ^ k) =
      -(c • NormedSpace.log (1 - ∑ j, single (A j) (β j : K))) := by
  set d : ι → ℕ := fun i ↦ minimalPeriod (shift (1 : ℕ)) (x i)
  have hd (i : ι) : 0 < d i := minimalPeriod_pos_of_mem_periodicPts (hx i)
  have hper (i : ι) : Periodic (x i) (d i) :=
    isPeriodicPt_shift_one_iff.1 (isPeriodicPt_minimalPeriod (shift (1 : ℕ)) (x i))
  refine (hasSum_single_div_orbitLog (f := shift (1 : ℕ)) (x := x) (d := d) K (fun i ↦ rfl) hd
    hrep (period_shift_pos hx hA) (tendsto_period_shift hx hrep hA)
    (fun q ↦ ∑ m ∈ range q.val.1, A (q.val.2 m))
    (fun q ↦ c * ∏ m ∈ range q.val.1, β (q.val.2 m)) _ (fun i k j _ ↦ ?_)
    (fun i k j _ ↦ ?_)).unique (hasSum_single_div_neg_zsmul_log_one_sub K hA β c)
  -- The `(k + 1)`-fold iterate, read from the `j`-th letter on, is `k + 1` copies of the word.
  · simp only [shift_iterate, shift_apply, smul_eq_mul, mul_one]
    exact sum_range_mul_eq_nsmul_of_periodic ((hper i).comp A) j (k + 1)
  · simp only [shift_iterate, shift_apply, smul_eq_mul, mul_one]
    exact congrArg (c * ·) (prod_range_mul_eq_pow_of_periodic ((hper i).comp β) j (k + 1))

/-- **The orbit zeta function of the closed words is `(1 - b) ^ (-c)`.** With the classes and the
signs `c (∏_{m < d i} β (x i m)) ^ k` of
`TauCeti.NovikovSeries.orbitLog_shift_eq_neg_zsmul_log_one_sub`, for a natural number `c`, the
orbit zeta function times `(1 - b) ^ c` is `1`. -/
theorem orbitZeta_shift_mul_one_sub_pow_eq_one (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) (β : J → ℤ) (c : ℕ) :
    orbitZeta K N (fun i ↦ ∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m))
        (fun i k ↦ c * (∏ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), β (x i m)) ^ k) *
      (1 - ∑ j, single (A j) (β j : K)) ^ c = 1 := by
  have h := orbitLog_shift_eq_neg_zsmul_log_one_sub K hx hrep hA β c
  have hU : ((1 - ∑ j, single (A j) (β j : K)) ^ c : NovikovSeries K H N) =
      ((↑(unitsOneSub (sum_single_mem_posIdeal K hA β) ^ c) : nonnegSubring K N) :
        NovikovSeries K H N) := by
    simp
  rw [orbitZeta_def, h, ← neg_smul, exp_zsmul_log_one_sub_sum_single K hA β, hU]
  norm_cast
  simp [zpow_neg]

/-- **With negated signs, the orbit zeta function of the closed words is `(1 - b) ^ c`.** With the
classes and the signs `-c (∏_{m < d i} β (x i m)) ^ k` of
`TauCeti.NovikovSeries.orbitLog_shift_eq_neg_zsmul_log_one_sub`, for a natural number `c`, the
orbit zeta function is `(1 - b) ^ c`. -/
theorem orbitZeta_shift_neg_eq_one_sub_pow (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) (β : J → ℤ) (c : ℕ) :
    orbitZeta K N (fun i ↦ ∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m))
        (fun i k ↦ -(c * (∏ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), β (x i m)) ^ k)) =
      (1 - ∑ j, single (A j) (β j : K)) ^ c := by
  have h := orbitLog_shift_eq_neg_zsmul_log_one_sub K hx hrep hA β (-c)
  simp only [neg_mul, neg_smul, neg_neg] at h
  rw [orbitZeta_def, h, exp_zsmul_log_one_sub_sum_single K hA β]
  simp

variable {κ : Type*} {γ : κ → H}

/-- **Adding the closed words to a family of orbits, with the letters negated.** Let
`b = ∑ⱼ β j e^(A j)` for letters `j` of positive period, and let `x i` represent the periodic
orbits of the shift on `ℕ → J`, one for each orbit. Adding to a family of orbits `γ` of positive
periods, only finitely many below each cutoff, the primitive closed words `x i`, with the `k`-fold
iterate of a word `w` of length `d` signed by `(∏_{m < d} -β (w m)) ^ k`, multiplies its zeta
function by `(1 + b)⁻¹`. This is the jump of the zeta function at the death of a pair of
generators of odd degree joined by `1 + b`. -/
theorem orbitZeta_sumElim_shift_mul_one_add (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop)
    (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) (β : J → ℤ) (σ : κ → ℕ → ℤ) :
    orbitZeta K N
        (Sum.elim γ fun i ↦ ∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m))
        (Sum.elim σ fun i k ↦
          (∏ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), -β (x i m)) ^ k) *
      (1 + ∑ j, single (A j) (β j : K)) = orbitZeta K N γ σ := by
  have h := orbitZeta_shift_mul_one_sub_pow_eq_one K hx hrep hA (fun j ↦ -β j) 1
  simp only [Nat.cast_one, one_mul, pow_one, Int.cast_neg, single_neg, sum_neg_distrib,
    sub_neg_eq_add] at h
  rw [orbitZeta_sumElim hpos hfin (period_shift_pos hx hA) (tendsto_period_shift hx hrep hA),
    mul_assoc, h, mul_one]

/-- **Adding the closed words to a family of orbits, with the signs negated.** Let
`b = ∑ⱼ β j e^(A j)` for letters `j` of positive period, and let `x i` represent the periodic
orbits of the shift on `ℕ → J`, one for each orbit. Adding to a family of orbits `γ` of positive
periods, only finitely many below each cutoff, the primitive closed words `x i`, with the `k`-fold
iterate of a word `w` of length `d` signed by `-(∏_{m < d} -β (w m)) ^ k`, multiplies its zeta
function by `1 + b`. This is the jump of the zeta function at the death of a pair of generators of
even degree joined by `1 + b`. -/
theorem orbitZeta_sumElim_shift_neg_eq_mul_one_add (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop)
    (hx : ∀ i, x i ∈ periodicPts (shift (1 : ℕ)))
    (hrep : ∀ y ∈ periodicPts (shift (1 : ℕ)), ∃! i, ∃ j, (shift (1 : ℕ))^[j] (x i) = y)
    (hA : ∀ j, 0 < N (A j)) (β : J → ℤ) (σ : κ → ℕ → ℤ) :
    orbitZeta K N
        (Sum.elim γ fun i ↦ ∑ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), A (x i m))
        (Sum.elim σ fun i k ↦
          -(∏ m ∈ range (minimalPeriod (shift (1 : ℕ)) (x i)), -β (x i m)) ^ k) =
      orbitZeta K N γ σ * (1 + ∑ j, single (A j) (β j : K)) := by
  have h := orbitZeta_shift_neg_eq_one_sub_pow K hx hrep hA (fun j ↦ -β j) 1
  simp only [Nat.cast_one, one_mul, pow_one, Int.cast_neg, single_neg, sum_neg_distrib,
    sub_neg_eq_add] at h
  rw [orbitZeta_sumElim hpos hfin (period_shift_pos hx hA) (tendsto_period_shift hx hrep hA), h]

end TauCeti.NovikovSeries
