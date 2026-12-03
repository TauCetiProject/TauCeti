/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.LinearAlgebra.LinearIndependent.FiniteSpan
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Mahler functions

Let `k` be a field, `K` a commutative `k`-algebra and `q` a positive integer. A formal power series
`f : K⟦X⟧` is *`q`-Mahler* over `k` if it satisfies a nonzero linear Mahler equation

  `p₀ f(X) + p₁ f(X ^ q) + p₂ f(X ^ (q ^ 2)) + ⋯ + pₙ f(X ^ (q ^ n)) = 0`

whose coefficients `pᵢ` are polynomials in `k[X]`, with `pₙ ≠ 0`. Here `f(X ^ q)` is Mathlib's
`PowerSeries.expand q`, so `f(X ^ (q ^ i))` is its `i`-th iterate, and `k[X]` acts on `K⟦X⟧`
through `PowerSeries.algebraPolynomial`. Mahler functions are the subject of Mahler's method in
transcendence theory, which studies their values at algebraic points. The definition is meant for
`q ≥ 2`; for `q = 1` the equation `f - f = 0` makes every series `1`-Mahler.

As for D-finite series, the closure properties rest on finite-rank characterizations, which are
the polynomial form of the statement that the series `f(X ^ (q ^ i))` span a finite-dimensional
space over `k(X)`:

* `f` is `q`-Mahler iff its iterated expansions are linearly dependent over `k[X]`
  (`PowerSeries.isMahler_iff_not_linearIndependent`);
* iff every iterated expansion of `f` has a nonzero `k[X]`-multiple in the `k[X]`-span of one
  finite set of series (`PowerSeries.isMahler_iff_exists_smul_iterate_mem_span`);
* iff `f` lies in the `k[X]`-span of a finite set `s` of series for which `r • y(X ^ q)` lies in
  that span for every `y ∈ s`, for one nonzero `r ∈ k[X]`
  (`PowerSeries.isMahler_iff_exists_mem_span_smul_expand_mem_span`). This is the
  denominator-free form of saying that `f` is a coordinate of a solution of a linear Mahler system
  `F(X ^ q) = B(X) F(X)` with `B` a matrix over `k(X)`.

The last criterion makes sums and products of `q`-Mahler series `q`-Mahler, and shows that a
series satisfying a first-order inhomogeneous equation `a f(X ^ q) = b f(X) + c` with `a ≠ 0` is
`q`-Mahler. The Fredholm series `∑ X ^ (q ^ j)`, which satisfies `f(X ^ q) = f(X) - X`, is the
classical example.

## Main definitions

* `PowerSeries.IsMahler k q f`: the series `f` satisfies a nonzero linear `q`-Mahler equation with
  coefficients in `k[X]`.

## Main results

* `PowerSeries.isMahler_iff_not_linearIndependent`,
  `PowerSeries.isMahler_iff_exists_smul_iterate_mem_span`,
  `PowerSeries.isMahler_iff_exists_mem_span_smul_expand_mem_span`: the finite-rank
  characterizations above.
* `PowerSeries.IsMahler.add`, `PowerSeries.IsMahler.mul`, `PowerSeries.IsMahler.neg`,
  `PowerSeries.IsMahler.sub`, `PowerSeries.IsMahler.smul`: closure under ring operations and
  multiplication by `k[X]`.
* `PowerSeries.IsMahler.expand`: if `f` is `q`-Mahler, so is `f(X ^ q)`.
* `PowerSeries.IsMahler.tower_top`: being `q`-Mahler over `k` implies being `q`-Mahler over every
  field between `k` and `K`.
* `PowerSeries.isMahler_of_smul_expand_eq`: solutions of first-order inhomogeneous Mahler
  equations are Mahler functions.
* `PowerSeries.isMahler_polynomial`, `PowerSeries.isMahler_algebraMap`: polynomials over `K` and
  over `k` are `q`-Mahler.
* `PowerSeries.isMahler_mk_indicator_range_pow`: the Fredholm series `∑ X ^ (q ^ j)` is
  `q`-Mahler.

## References

* B. Adamczewski and C. Faverjon, *Méthode de Mahler : relations linéaires, transcendance et
  applications aux nombres automatiques*, Proc. Lond. Math. Soc. **115** (2017), §1,
  equation (1.1).
* K. Nishioka, *Mahler Functions and Transcendence*, Lecture Notes in Mathematics **1631**,
  Springer, 1996, §1.1.
-/

public section

open Polynomial

namespace PowerSeries

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K] {q : ℕ} [NeZero q]

/-! ### The definition -/

variable (k q) in
/-- A power series `f : K⟦X⟧` is *`q`-Mahler* over the field `k` if it satisfies a linear Mahler
equation `∑ i ≤ n, pᵢ • f(X ^ (q ^ i)) = 0` with polynomial coefficients `pᵢ ∈ k[X]` and nonzero
leading coefficient `pₙ`. -/
def IsMahler (f : K⟦X⟧) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → k[X]), p (Fin.last n) ≠ 0 ∧
    ∑ i, p i • (expand q (NeZero.ne q))^[i] f = 0

/-- Unfolding `IsMahler`: a series is `q`-Mahler exactly when it satisfies a linear Mahler
equation with coefficients in `k[X]` and nonzero leading coefficient. -/
theorem isMahler_def {f : K⟦X⟧} :
    IsMahler k q f ↔ ∃ (n : ℕ) (p : Fin (n + 1) → k[X]), p (Fin.last n) ≠ 0 ∧
      ∑ i, p i • (expand q (NeZero.ne q))^[i] f = 0 :=
  Iff.rfl

/-- A power series is `q`-Mahler over `k` exactly when its iterated expansions `f(X ^ (q ^ i))`
are linearly dependent over `k[X]`. -/
theorem isMahler_iff_not_linearIndependent {f : K⟦X⟧} :
    IsMahler k q f ↔ ¬LinearIndependent k[X] (fun i : ℕ ↦ (expand q (NeZero.ne q))^[i] f) := by
  classical
  set v : ℕ → K⟦X⟧ := fun i ↦ (expand q (NeZero.ne q))^[i] f
  constructor
  · rintro ⟨n, p, hp, h⟩ hli
    exact hp ((Fintype.linearIndependent_iff.mp (hli.comp _ Fin.val_injective)) p h (Fin.last n))
  · intro hli
    obtain ⟨s, g, hg, i, his, hi⟩ := not_linearIndependent_iff.mp hli
    -- The largest index with a nonzero coefficient becomes the leading one.
    set t := s.filter (g · ≠ 0)
    have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨his, hi⟩⟩
    have hN := Finset.mem_filter.mp (t.max'_mem ht)
    have hts : ∑ j ∈ t, g j • v j = 0 := by
      rw [← hg]
      exact Finset.sum_filter_of_ne fun j _ hj h0 ↦ hj (by rw [h0, zero_smul])
    refine ⟨t.max' ht, fun j ↦ if (j : ℕ) ∈ s then g j else 0, by simpa [hN.1] using hN.2, ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j ∈ s then g j else 0) • v j), ← hts]
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (t.le_max' j hj))) fun j _ hj ↦ ?_).symm.trans ?_
    · by_cases hjs : j ∈ s
      · simp [hjs, (by simpa [t, hjs] using hj : g j = 0)]
      · simp [hjs]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).1]

/-! ### Finite rank of the module of expansions -/

/-- If `r • y(X ^ q)` lies in the span of `s` for every `y ∈ s`, then it does so for every `y` in
the span of `s`. -/
private theorem smul_expand_mem_span {s : Set K⟦X⟧} {r : k[X]}
    (hs : ∀ y ∈ s, r • expand q (NeZero.ne q) y ∈ Submodule.span k[X] s) {y : K⟦X⟧}
    (hy : y ∈ Submodule.span k[X] s) : r • expand q (NeZero.ne q) y ∈ Submodule.span k[X] s := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, smul_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [expand_polynomial_smul, smul_comm]
    exact Submodule.smul_mem _ _ hy

/-- If `f` lies in the span of `s` and `r • y(X ^ q)` lies in that span for every `y ∈ s`, then
every iterated expansion of `f` has a nonzero multiple in the span of `s`. -/
private theorem exists_smul_iterate_mem_span_of_smul_expand_mem_span {s : Set K⟦X⟧}
    {f : K⟦X⟧} (hf : f ∈ Submodule.span k[X] s) {r : k[X]} (hr : r ≠ 0)
    (hs : ∀ y ∈ s, r • expand q (NeZero.ne q) y ∈ Submodule.span k[X] s) (m : ℕ) :
    ∃ c : k[X], c ≠ 0 ∧ c • (expand q (NeZero.ne q))^[m] f ∈ Submodule.span k[X] s := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simpa using hf⟩
  | succ m ih =>
    obtain ⟨c, hc, hcm⟩ := ih
    refine ⟨r * Polynomial.expand k q c, mul_ne_zero hr
      ((Polynomial.expand_ne_zero (Nat.pos_of_ne_zero (NeZero.ne q))).mpr hc), ?_⟩
    have h := smul_expand_mem_span hs hcm
    rwa [expand_polynomial_smul, smul_smul, ← Function.iterate_succ_apply' (expand q _)] at h

/-- **Mahler systems.** A power series `f` is `q`-Mahler over `k` exactly when it lies in the
`k[X]`-span of a finite set `s` of series and, for one nonzero `r ∈ k[X]`, the multiple
`r • y(X ^ q)` of the expansion of every `y ∈ s` lies in that span. -/
theorem isMahler_iff_exists_mem_span_smul_expand_mem_span {f : K⟦X⟧} :
    IsMahler k q f ↔ ∃ s : Finset K⟦X⟧, f ∈ Submodule.span k[X] (s : Set K⟦X⟧) ∧
      ∃ r : k[X], r ≠ 0 ∧
        ∀ y ∈ s, r • expand q (NeZero.ne q) y ∈ Submodule.span k[X] (s : Set K⟦X⟧) := by
  classical
  constructor
  · rintro ⟨n, p, hp, h⟩
    set v : ℕ → K⟦X⟧ := fun i ↦ (expand q (NeZero.ne q))^[i] f
    set S := Submodule.span k[X] (((Finset.range (n + 1)).image v : Finset K⟦X⟧) : Set K⟦X⟧)
    have hmem : ∀ i ≤ n, v i ∈ S := fun i hi ↦ Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
    have hexp : ∀ i, expand q (NeZero.ne q) (v i) = v (i + 1) := fun i ↦
      (Function.iterate_succ_apply' _ _ _).symm
    refine ⟨(Finset.range (n + 1)).image v, hmem 0 (Nat.zero_le n),
      Polynomial.expand k q (p (Fin.last n)),
      (Polynomial.expand_ne_zero (Nat.pos_of_ne_zero (NeZero.ne q))).mpr hp, fun y hy ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    rw [hexp]
    obtain hi | rfl := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).lt_or_eq
    · exact S.smul_mem _ (hmem _ hi)
    · -- Expanding the Mahler equation expresses `v (i + 1)` through `v 1, …, v i`.
      have h' := congrArg (expand q (NeZero.ne q)) h
      rw [map_sum, map_zero, Fin.sum_univ_castSucc] at h'
      simp only [expand_polynomial_smul, ← Function.iterate_succ_apply' (expand q _),
        Fin.val_last, Fin.val_castSucc] at h'
      have key : Polynomial.expand k q (p (Fin.last i)) • v (i + 1) =
          -∑ j : Fin i, Polynomial.expand k q (p j.castSucc) • v (j + 1) :=
        eq_neg_of_add_eq_zero_right h'
      rw [key]
      exact S.neg_mem (S.sum_mem fun j _ ↦ S.smul_mem _ (hmem _ j.isLt))
  · rintro ⟨s, hf, r, hr, hs⟩
    exact isMahler_iff_not_linearIndependent.mpr
      (TauCeti.not_linearIndependent_of_forall_exists_smul_mem_span s
        (exists_smul_iterate_mem_span_of_smul_expand_mem_span hf hr hs))

/-- **Finite rank characterization.** A power series `f` is `q`-Mahler over `k` exactly when there
is a finite set `s` of series such that every iterated expansion `f(X ^ (q ^ m))` has a nonzero
`k[X]`-multiple in the `k[X]`-span of `s`. -/
theorem isMahler_iff_exists_smul_iterate_mem_span {f : K⟦X⟧} :
    IsMahler k q f ↔ ∃ s : Finset K⟦X⟧, ∀ m, ∃ r : k[X], r ≠ 0 ∧
      r • (expand q (NeZero.ne q))^[m] f ∈ Submodule.span k[X] (s : Set K⟦X⟧) := by
  refine ⟨fun hf ↦ ?_, fun ⟨s, hs⟩ ↦ isMahler_iff_not_linearIndependent.mpr
    (TauCeti.not_linearIndependent_of_forall_exists_smul_mem_span s hs)⟩
  obtain ⟨s, hfs, r, hr, hs⟩ := isMahler_iff_exists_mem_span_smul_expand_mem_span.mp hf
  exact ⟨s, exists_smul_iterate_mem_span_of_smul_expand_mem_span hfs hr hs⟩

/-! ### Closure properties -/

namespace IsMahler

variable {f g : K⟦X⟧}

/-- The sum of two `q`-Mahler series is `q`-Mahler. -/
protected theorem add (hf : IsMahler k q f) (hg : IsMahler k q g) : IsMahler k q (f + g) := by
  classical
  obtain ⟨s, hfs, r, hr, hs⟩ := isMahler_iff_exists_mem_span_smul_expand_mem_span.mp hf
  obtain ⟨t, hgt, r', hr', ht⟩ := isMahler_iff_exists_mem_span_smul_expand_mem_span.mp hg
  have hs' : Submodule.span k[X] (s : Set K⟦X⟧) ≤ Submodule.span k[X] ((s ∪ t : Finset K⟦X⟧) :
      Set K⟦X⟧) := Submodule.span_mono (by simp)
  have ht' : Submodule.span k[X] (t : Set K⟦X⟧) ≤ Submodule.span k[X] ((s ∪ t : Finset K⟦X⟧) :
      Set K⟦X⟧) := Submodule.span_mono (by simp)
  refine isMahler_iff_exists_mem_span_smul_expand_mem_span.mpr ⟨s ∪ t,
    Submodule.add_mem _ (hs' hfs) (ht' hgt), r * r', mul_ne_zero hr hr', fun y hy ↦ ?_⟩
  rcases Finset.mem_union.mp hy with hy | hy
  · rw [mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (hs' (hs y hy))
  · rw [mul_smul]
    exact Submodule.smul_mem _ _ (ht' (ht y hy))

/-- The product of two `q`-Mahler series is `q`-Mahler. -/
protected theorem mul (hf : IsMahler k q f) (hg : IsMahler k q g) : IsMahler k q (f * g) := by
  classical
  obtain ⟨s, hfs, r, hr, hs⟩ := isMahler_iff_exists_mem_span_smul_expand_mem_span.mp hf
  obtain ⟨t, hgt, r', hr', ht⟩ := isMahler_iff_exists_mem_span_smul_expand_mem_span.mp hg
  have hspan : Submodule.span k[X] (s : Set K⟦X⟧) * Submodule.span k[X] (t : Set K⟦X⟧) ≤
      Submodule.span k[X] (Finset.image₂ (· * ·) s t : Set K⟦X⟧) := by
    rw [Submodule.span_mul_span, Finset.coe_image₂]
    rfl
  refine isMahler_iff_exists_mem_span_smul_expand_mem_span.mpr ⟨Finset.image₂ (· * ·) s t,
    hspan (Submodule.mul_mem_mul hfs hgt), r * r', mul_ne_zero hr hr', fun y hy ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hy
  rw [map_mul, ← smul_mul_smul_comm]
  exact hspan (Submodule.mul_mem_mul (hs a ha) (ht b hb))

/-- The negation of a `q`-Mahler series is `q`-Mahler. -/
protected theorem neg (hf : IsMahler k q f) : IsMahler k q (-f) := by
  obtain ⟨n, p, hp, h⟩ := hf
  exact ⟨n, p, hp, by simp [iterate_map_neg, h]⟩

/-- The difference of two `q`-Mahler series is `q`-Mahler. -/
protected theorem sub (hf : IsMahler k q f) (hg : IsMahler k q g) : IsMahler k q (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A `k[X]`-multiple of a `q`-Mahler series is `q`-Mahler. -/
protected theorem smul (hf : IsMahler k q f) (c : k[X]) : IsMahler k q (c • f) := by
  obtain ⟨s, hfs, r, hr, hs⟩ := isMahler_iff_exists_mem_span_smul_expand_mem_span.mp hf
  exact isMahler_iff_exists_mem_span_smul_expand_mem_span.mpr
    ⟨s, Submodule.smul_mem _ c hfs, r, hr, hs⟩

/-- If `f` is `q`-Mahler, so is `f(X ^ q)`: expanding the Mahler equation of `f` gives one for
`f(X ^ q)`. -/
protected theorem expand (hf : IsMahler k q f) : IsMahler k q (expand q (NeZero.ne q) f) := by
  obtain ⟨n, p, hp, h⟩ := hf
  refine ⟨n, fun i ↦ Polynomial.expand k q (p i),
    (Polynomial.expand_ne_zero (Nat.pos_of_ne_zero (NeZero.ne q))).mpr hp, ?_⟩
  have h' := congrArg (expand q (NeZero.ne q)) h
  rw [map_sum, map_zero] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expand_polynomial_smul, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

/-- Being `q`-Mahler over `k` implies being `q`-Mahler over any field `k'` between `k` and `K`,
that is, with compatible algebra maps `k → k' → K`. -/
theorem tower_top {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' K]
    [IsScalarTower k k' K] (hf : IsMahler k q f) : IsMahler k' q f := by
  obtain ⟨n, p, hp, h⟩ := hf
  refine ⟨n, fun i ↦ (p i).map (algebraMap k k'), ?_, by
    simpa only [polynomial_map_algebraMap_smul (S := k')] using h⟩
  exact (Polynomial.map_ne_zero_iff (algebraMap k k').injective).mpr hp

end IsMahler

/-! ### Examples -/

/-- A series satisfying a first-order inhomogeneous Mahler equation `a f(X ^ q) = b f(X) + c`
with `a, b, c ∈ k[X]` and `a ≠ 0` is `q`-Mahler: `f` and `1` span a Mahler system. -/
theorem isMahler_of_smul_expand_eq {f : K⟦X⟧} {a b c : k[X]} (ha : a ≠ 0)
    (h : a • expand q (NeZero.ne q) f = b • f + algebraMap k[X] K⟦X⟧ c) : IsMahler k q f := by
  classical
  have hf : f ∈ Submodule.span k[X] (({f, 1} : Finset K⟦X⟧) : Set K⟦X⟧) :=
    Submodule.subset_span (by simp)
  have h1 : (1 : K⟦X⟧) ∈ Submodule.span k[X] (({f, 1} : Finset K⟦X⟧) : Set K⟦X⟧) :=
    Submodule.subset_span (by simp)
  refine isMahler_iff_exists_mem_span_smul_expand_mem_span.mpr ⟨{f, 1}, hf, a, ha, fun y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hy
  · rw [h, Algebra.algebraMap_eq_smul_one]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ h1)
  · rw [Finset.mem_singleton.mp hy, map_one]
    exact Submodule.smul_mem _ _ h1

variable (k q) in
/-- A constant series is `q`-Mahler: it satisfies `C a (X ^ q) = C a`. -/
@[simp]
theorem isMahler_C (a : K) : IsMahler k q (C a) :=
  isMahler_of_smul_expand_eq (a := 1) (b := 1) (c := 0) one_ne_zero (by simp [expand_C])

variable (k q) in
/-- The series `X` is `q`-Mahler: it satisfies `X (X ^ q) = X ^ (q - 1) • X`. -/
@[simp]
theorem isMahler_X : IsMahler k q (X : K⟦X⟧) := by
  refine isMahler_of_smul_expand_eq (a := 1) (b := Polynomial.X ^ (q - 1)) (c := 0) one_ne_zero ?_
  rw [one_smul, expand_X, polynomial_X_pow_smul, map_zero, add_zero, ← pow_succ,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne q))]

variable (k q) in
/-- Every polynomial over `K` is `q`-Mahler over `k`. -/
@[simp]
theorem isMahler_polynomial (p : K[X]) : IsMahler k q (p : K⟦X⟧) := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simpa using hp.add hp'
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, Polynomial.coe_X]
    exact h.mul (isMahler_X k q)

/-- The image of a polynomial over `k` is `q`-Mahler over `k`. -/
@[simp]
theorem isMahler_algebraMap (p : k[X]) : IsMahler k q (algebraMap k[X] K⟦X⟧ p) := by
  rw [algebraMap_apply', ← Polynomial.polynomial_map_coe]
  exact isMahler_polynomial k q _

/-- The zero series is `q`-Mahler. -/
@[simp]
theorem isMahler_zero : IsMahler k q (0 : K⟦X⟧) := by
  simpa using isMahler_algebraMap (k := k) (K := K) (q := q) 0

/-- The constant series `1` is `q`-Mahler. -/
@[simp]
theorem isMahler_one : IsMahler k q (1 : K⟦X⟧) := by
  simpa using isMahler_algebraMap (k := k) (K := K) (q := q) 1

/-- For `q ≥ 2`, a natural number is a power of `q` exactly when it is `1` or a multiple of `q`
whose quotient by `q` is a power of `q`. -/
private theorem mem_range_pow_iff {q : ℕ} (hq : 2 ≤ q) {n : ℕ} :
    n ∈ Set.range (q ^ ·) ↔ n = 1 ∨ q ∣ n ∧ n / q ∈ Set.range (q ^ ·) := by
  constructor
  · rintro ⟨j, rfl⟩
    rcases j with _ | j
    · exact Or.inl (pow_zero q)
    · refine Or.inr ⟨dvd_pow_self q j.succ_ne_zero, j, ?_⟩
      dsimp only
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
  · rintro (rfl | ⟨⟨m, rfl⟩, j, hj⟩)
    · exact ⟨0, pow_zero q⟩
    · refine ⟨j + 1, ?_⟩
      rw [Nat.mul_div_cancel_left _ (by omega)] at hj
      dsimp only at hj ⊢
      rw [pow_succ', hj]

variable (k q) in
/-- The **Fredholm series** `∑ X ^ (q ^ j)`, whose coefficients are the indicator function of the
powers of `q`, is `q`-Mahler: for `q ≥ 2` it satisfies `f(X ^ q) = f(X) - X`, and for `q = 1` it
is `X`. -/
theorem isMahler_mk_indicator_range_pow :
    IsMahler k q (mk (Set.indicator (Set.range (q ^ ·)) 1) : K⟦X⟧) := by
  obtain rfl | hq := eq_or_ne q 1
  · convert isMahler_X k 1 (K := K) using 1
    ext n
    by_cases hn : n = 1 <;> simp [coeff_X, hn]
  have hq : 2 ≤ q := by have := NeZero.ne q; omega
  refine isMahler_of_smul_expand_eq (a := 1) (b := 1) (c := -Polynomial.X) one_ne_zero ?_
  rw [one_smul, one_smul, map_neg, algebraMap_apply', Polynomial.coe_X, map_X, ← sub_eq_add_neg]
  ext n
  rw [coeff_expand, map_sub, coeff_mk, coeff_X]
  by_cases hn : n = 1
  · subst hn
    have h1 : ¬q ∣ 1 := by rw [Nat.dvd_one]; omega
    simp [h1]
  · have key : n ∈ Set.range (q ^ ·) ↔ q ∣ n ∧ n / q ∈ Set.range (q ^ ·) := by
      rw [mem_range_pow_iff hq, or_iff_right hn]
    by_cases hqn : q ∣ n
    · classical
      simp only [hn, hqn, ite_true, ite_false, sub_zero, coeff_mk]
      rw [Set.indicator_apply, Set.indicator_apply]
      simp only [key, hqn, true_and, Pi.one_apply]
    · simp [hn, hqn, Set.indicator_of_notMem (mt (fun h ↦ (key.mp h).1) hqn)]

end PowerSeries
