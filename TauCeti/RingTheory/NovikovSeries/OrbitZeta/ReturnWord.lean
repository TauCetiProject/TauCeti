/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.FixedPoint

import TauCeti.Algebra.BigOperators.Finset.Periodic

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
of the returns. That identification is geometric and is not part of this file.

## Main results

* `TauCeti.NovikovSeries.hasSum_single_div_neg_zsmul_log_one_sub`: the closed words sum to
  `-c log (1 - b)`.
* `TauCeti.NovikovSeries.orbitLog_shift_eq_neg_zsmul_log_one_sub`: the orbit logarithm of the
  primitive closed words is `-c log (1 - b)`.
* `TauCeti.NovikovSeries.orbitZeta_shift_mul_one_sub_pow_eq_one`,
  `TauCeti.NovikovSeries.orbitZeta_shift_neg_eq_one_sub_pow`: their orbit zeta function is
  `(1 - b) ^ (-c)`.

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

/-- The periodic sequence repeating a word `w` of length `n + 1`. -/
private def periodicWord {n : ℕ} (w : Fin (n + 1) → J) : ℕ → J :=
  fun m ↦ w ⟨m % (n + 1), Nat.mod_lt _ n.succ_pos⟩

private theorem periodic_periodicWord {n : ℕ} (w : Fin (n + 1) → J) :
    Periodic (periodicWord w) (n + 1) := fun m ↦ by
  simp only [periodicWord, Nat.add_mod_right]

private theorem periodicWord_val {n : ℕ} (w : Fin (n + 1) → J) (i : Fin (n + 1)) :
    periodicWord w i = w i := by
  simp only [periodicWord, Nat.mod_eq_of_lt i.isLt]

/-- The pairs `(n, y)` of a period `n > 0` and a periodic point `y` of period `n` of the shift. -/
private abbrev PeriodicPair (J : Type*) :=
  {q : ℕ × (ℕ → J) // 0 < q.1 ∧ IsPeriodicPt (shift (1 : ℕ)) q.1 q.2}

/-- The words of length `n + 1`, for all `n`, are the periodic pairs: the word `w` of length
`n + 1` gives the period `n + 1` and the periodic sequence repeating `w`. -/
private def wordPair (s : (n : ℕ) × (Fin (n + 1) → J)) : PeriodicPair J :=
  ⟨(s.fst + 1, periodicWord s.snd), s.fst.succ_pos,
    isPeriodicPt_shift_iff.2 (by simpa using periodic_periodicWord s.snd)⟩

private theorem bijective_wordPair : Bijective (wordPair (J := J)) := by
  refine ⟨fun ⟨n, w⟩ ⟨n', w'⟩ h ↦ ?_, fun ⟨⟨m, y⟩, hm, hy⟩ ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [wordPair, Prod.mk.injEq, add_left_inj] at h'
    obtain ⟨rfl, hw⟩ := h'
    refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
    simpa [periodicWord_val] using congrFun hw i
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hper : Periodic y (n + 1) := by simpa using isPeriodicPt_shift_iff.1 hy
    refine ⟨⟨n, fun i ↦ y i⟩, Subtype.ext (Prod.ext rfl (funext fun m ↦ ?_))⟩
    simp only [wordPair, periodicWord]
    exact hper.map_mod_nat m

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
private theorem single_wordPair (β : J → ℤ) (c : ℤ) {n : ℕ} (w : Fin (n + 1) → J) :
    (single (pairExponent A (wordPair ⟨n, w⟩))
        (algebraMap ℚ K ((pairSign β c (wordPair ⟨n, w⟩) : ℚ) / (wordPair ⟨n, w⟩).val.1)) :
      NovikovSeries K H N) =
      ((c : ℚ) / (n + 1 : ℕ)) • ∏ i, (single (A (w i)) (β (w i) : K) : NovikovSeries K H N) := by
  have hprod : ∏ i, (single (A (w i)) (β (w i) : K) : NovikovSeries K H N) =
      single (∑ i, A (w i)) (∏ i, (β (w i) : K)) := by
    simp only [← ofAddMonoidAlgebra_single, ← map_prod, AddMonoidAlgebra.prod_single]
  rw [hprod, smul_single]
  simp only [pairExponent, pairSign, wordPair, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ A (periodicWord w m)), ← Fin.prod_univ_eq_prod_range (fun m ↦ β (periodicWord w m)),
    periodicWord_val]
  congr 1
  rw [Algebra.smul_def, ← Int.cast_prod, ← map_intCast (algebraMap ℚ K),
    ← (algebraMap ℚ K).map_mul]
  congr 1
  push_cast
  ring

/-- A positive lower bound for the periods of the letters. -/
private theorem exists_pos_le_period [Finite J] (hA : ∀ j, 0 < N (A j)) :
    ∃ a > (0 : ℝ), ∀ j, a ≤ N (A j) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨1, one_pos, isEmptyElim⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j ↦ N (A j)
  exact ⟨N (A j₀), hA j₀, hj₀⟩

/-- A word of length `n + 1` has period at least `(n + 1) a` when every letter has period at least
`a`. -/
private theorem le_period_pairExponent {a : ℝ} (ha : ∀ j, a ≤ N (A j)) (q : PeriodicPair J) :
    q.val.1 * a ≤ N (pairExponent A q) := by
  rw [pairExponent, map_sum]
  simpa using card_nsmul_le_sum (range q.val.1) (fun m ↦ N (A (q.val.2 m))) a fun m _ ↦ ha _

/-- Only finitely many words have length below a given bound. -/
private theorem finite_setOf_fst_lt [Finite J] (M : ℕ) :
    {s : (n : ℕ) × (Fin (n + 1) → J) | s.fst < M}.Finite := by
  have := Fintype.ofFinite J
  exact ((range M).sigma fun _ ↦ univ).finite_toSet.subset fun s hs ↦ by simpa using hs

/-- Only finitely many periodic pairs have period below a given bound. -/
private theorem finite_setOf_pair_lt [Finite J] (M : ℕ) :
    {q : PeriodicPair J | q.val.1 < M}.Finite := by
  refine ((finite_setOf_fst_lt (J := J) M).image wordPair).subset fun q hq ↦ ?_
  obtain ⟨s, rfl⟩ := bijective_wordPair.2 q
  exact ⟨s, by simpa [wordPair] using (Nat.lt_succ_self s.fst).trans hq, rfl⟩

/-- The terms of the closed words, indexed by the words, are summable. -/
private theorem summable_single_wordPair [Finite J] (hA : ∀ j, 0 < N (A j)) (β : J → ℤ)
    (c : ℤ) :
    Summable fun s : (n : ℕ) × (Fin (n + 1) → J) ↦ (single (pairExponent A (wordPair s))
      (algebraMap ℚ K ((pairSign β c (wordPair s) : ℚ) / (wordPair s).val.1)) :
        NovikovSeries K H N) := by
  obtain ⟨a, ha, haA⟩ := exists_pos_le_period hA
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (hasBasis_nhds_zero.tendsto_right_iff.2 fun C _ ↦ eventually_cofinite.2 ?_)
  -- A term outside the period filtration at `C` comes from a word shorter than `C / a`.
  refine (finite_setOf_fst_lt ⌈C / a⌉₊).subset fun s hs ↦ ?_
  by_contra hlt
  refine hs (antitone_periodFiltration ?_ (single_mem_periodFiltration _ _))
  have hle : ((s.fst : ℝ) + 1) * a ≤ N (pairExponent A (wordPair s)) := by
    simpa [wordPair] using le_period_pairExponent haA (wordPair s)
  have hC : C / a ≤ s.fst := (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 hlt)
  rw [div_le_iff₀ ha] at hC
  nlinarith

/-- The series `-c log (1 - b)` of the powers `c bⁿ / n` of a series `b` of the positive ideal. -/
private theorem hasSum_div_smul_pow {b : NovikovSeries K H N} (hb : b ∈ nonnegSubring K N)
    (hbpos : (⟨b, hb⟩ : nonnegSubring K N) ∈ posIdeal K N) (c : ℤ) :
    HasSum (fun n : ℕ ↦ ((c : ℚ) / (n + 1 : ℕ)) • b ^ (n + 1))
      (-(c • NormedSpace.log (1 - b))) := by
  have h := ((isTopologicallyNilpotent_of_mem_posIdeal' hbpos).hasSum_log_one_sub.map
    (nonnegSubring K N).subtype continuous_subtypeVal).const_smul (-(c : ℚ))
  rw [Subring.coe_subtype] at h
  convert h using 1
  · funext n
    simp only [Function.comp_apply, NegMemClass.coe_neg, coe_smul_nonnegSubring,
      SubmonoidClass.coe_pow, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, div_eq_mul_inv]
  · simp only [coe_log_nonnegSubring, AddSubgroupClass.coe_sub, OneMemClass.coe_one, neg_smul,
      Int.cast_smul_eq_zsmul]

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

omit [Algebra ℚ K] in
/-- For a series `b` of the positive ideal, `(1 - b) - 1` is topologically nilpotent. -/
private theorem isTopologicallyNilpotent_one_sub_sub_one {b : NovikovSeries K H N}
    (hb : b ∈ nonnegSubring K N) (hbpos : (⟨b, hb⟩ : nonnegSubring K N) ∈ posIdeal K N) :
    IsTopologicallyNilpotent ((1 - ⟨b, hb⟩ : nonnegSubring K N) - 1) := by
  rw [sub_sub_cancel_left]
  exact (isTopologicallyNilpotent_of_mem_posIdeal' hbpos).neg

/-- `exp (c • log (1 - b)) = (1 - b) ^ c` for a series `b` of the positive ideal. -/
private theorem exp_nsmul_log_one_sub {b : NovikovSeries K H N} (hb : b ∈ nonnegSubring K N)
    (hbpos : (⟨b, hb⟩ : nonnegSubring K N) ∈ posIdeal K N) (c : ℕ) :
    NormedSpace.exp (c • NormedSpace.log (1 - b)) = (1 - b) ^ c := by
  have hu := isTopologicallyNilpotent_one_sub_sub_one K hb hbpos
  have hL : NormedSpace.log (1 - ⟨b, hb⟩ : nonnegSubring K N) ∈ posIdeal K N :=
    hu.log_mem (by rw [sub_sub_cancel_left]; exact neg_mem hbpos)
  have h : NormedSpace.exp (c • NormedSpace.log (1 - ⟨b, hb⟩ : nonnegSubring K N)) =
      (1 - ⟨b, hb⟩) ^ c := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [succ_nsmul, (isTopologicallyNilpotent_of_mem_posIdeal' (nsmul_mem hL c)).exp_add hu.log,
        ih, hu.exp_log, pow_succ]
  simpa using congrArg Subtype.val h

/-- `exp (-(c • log (1 - b))) * (1 - b) ^ c = 1` for a series `b` of the positive ideal. -/
private theorem exp_neg_nsmul_log_one_sub_mul {b : NovikovSeries K H N}
    (hb : b ∈ nonnegSubring K N) (hbpos : (⟨b, hb⟩ : nonnegSubring K N) ∈ posIdeal K N) (c : ℕ) :
    NormedSpace.exp (-(c • NormedSpace.log (1 - b))) * (1 - b) ^ c = 1 := by
  have hu := isTopologicallyNilpotent_one_sub_sub_one K hb hbpos
  have hn := isTopologicallyNilpotent_of_mem_posIdeal' (nsmul_mem (hu.log_mem (I := posIdeal K N)
    (by rw [sub_sub_cancel_left]; exact neg_mem hbpos)) c)
  have h := hn.neg.exp_add hn
  rw [neg_add_cancel, NormedSpace.exp_zero] at h
  rw [← exp_nsmul_log_one_sub K hb hbpos c]
  simpa using congrArg Subtype.val h.symm

variable [Fintype J]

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
  rw [← (Equiv.ofBijective _ bijective_wordPair).hasSum_iff]
  have hsum := summable_single_wordPair K hA β c
  -- The words of length `n + 1` contribute `c bⁿ⁺¹ / (n + 1)`.
  have hfib (n : ℕ) : HasSum (fun w : Fin (n + 1) → J ↦
      (single (pairExponent A (wordPair ⟨n, w⟩))
        (algebraMap ℚ K ((pairSign β c (wordPair ⟨n, w⟩) : ℚ) / (wordPair ⟨n, w⟩).val.1)) :
          NovikovSeries K H N))
      (((c : ℚ) / (n + 1 : ℕ)) •
        (∑ j, (single (A j) (β j : K) : NovikovSeries K H N)) ^ (n + 1)) := by
    have hval : ∑ w : Fin (n + 1) → J, (single (pairExponent A (wordPair ⟨n, w⟩))
        (algebraMap ℚ K ((pairSign β c (wordPair ⟨n, w⟩) : ℚ) / (wordPair ⟨n, w⟩).val.1)) :
          NovikovSeries K H N) =
        ((c : ℚ) / (n + 1 : ℕ)) •
          (∑ j, (single (A j) (β j : K) : NovikovSeries K H N)) ^ (n + 1) := by
      simp only [single_wordPair, ← smul_sum, Fintype.sum_pow]
    exact hval ▸ hasSum_fintype _
  have hlog := hasSum_div_smul_pow K (sum_single_mem_nonnegSubring K hA β)
    (sum_single_mem_posIdeal K hA β) c
  have h := hsum.hasSum
  rw [(h.sigma hfib).unique hlog] at h
  -- The family indexed by the words is the family of the periodic pairs composed with `wordPair`,
  -- by the definitions of `pairExponent` and `pairSign`.
  exact h

variable {ι : Type*} {x : ι → ℕ → J}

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
  have hper (i : ι) : Periodic (x i) (d i) := by
    simpa using isPeriodicPt_shift_iff.1 (isPeriodicPt_minimalPeriod (shift (1 : ℕ)) (x i))
  obtain ⟨a, ha, haA⟩ := exists_pos_le_period hA
  have hγ (i : ι) : d i * a ≤ N (∑ m ∈ range (d i), A (x i m)) := by
    rw [map_sum]
    simpa using card_nsmul_le_sum (range (d i)) (fun m ↦ N (A (x i m))) a fun m _ ↦ haA _
  have hpos (i : ι) : 0 < N (∑ m ∈ range (d i), A (x i m)) :=
    (mul_pos (by exact_mod_cast hd i) ha).trans_le (hγ i)
  -- Only finitely many orbits have period below a cutoff `C`: their primitive words are shorter
  -- than `C / a`, and distinct orbits have distinct representatives.
  have hfin : Tendsto (fun i ↦ N (∑ m ∈ range (d i), A (x i m))) cofinite atTop := by
    refine tendsto_atTop.2 fun C ↦ eventually_cofinite.2 ?_
    let e : ι → PeriodicPair J := fun i ↦ ⟨(d i, x i), hd i, isPeriodicPt_minimalPeriod _ _⟩
    have he : Injective e := fun i i' h ↦
      injective_of_existsUnique_iterate hx hrep (congrArg (fun q ↦ q.val.2) h)
    refine ((finite_setOf_pair_lt ⌈C / a⌉₊).preimage he.injOn).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hi
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, e]
    by_contra hge
    have hC : C / a ≤ d i := (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 hge)
    rw [div_le_iff₀ ha] at hC
    linarith [hγ i]
  refine (hasSum_single_div_orbitLog (f := shift (1 : ℕ)) (x := x) (d := d) K (fun i ↦ rfl) hd
    hrep hpos hfin (fun q ↦ ∑ m ∈ range q.val.1, A (q.val.2 m))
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
  rw [natCast_zsmul] at h
  rw [orbitZeta_def, h]
  exact exp_neg_nsmul_log_one_sub_mul K (sum_single_mem_nonnegSubring K hA β)
    (sum_single_mem_posIdeal K hA β) c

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
  simp only [neg_mul, neg_smul, neg_neg, natCast_zsmul] at h
  rw [orbitZeta_def, h]
  exact exp_nsmul_log_one_sub K (sum_single_mem_nonnegSubring K hA β)
    (sum_single_mem_posIdeal K hA β) c

end TauCeti.NovikovSeries
