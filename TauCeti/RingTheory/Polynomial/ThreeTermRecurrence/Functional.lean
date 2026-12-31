/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Algebra.Polynomial.Sequence
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.Div
import TauCeti.LinearAlgebra.Lagrange

/-!
# The functional of a three-term recurrence

Let `p_n = monicThreeTerm α β n` be the monic polynomials of the three-term recurrence
`p₀ = 1`, `p₁ = X - α₀`, `p_{n+2} = (X - α_{n+1}) p_{n+1} - β_{n+1} p_n` over a commutative ring.
They are monic of degree `n`, so they form a basis of `R[X]`
(`Polynomial.monicThreeTermBasis`). The *functional of the recurrence*
`L = Polynomial.recurrenceFunctional α β` sends a polynomial to its coordinate on `p₀` in this
basis; it is the unique linear functional with `L 1 = 1` and `L p_n = 0` for `n ≥ 1`.

The recurrence polynomials are orthogonal for `L`, with `L(p_m p_n) = δ_{mn} β₁ ⋯ β_n`, and in a
linearly ordered ring `L(q²) > 0` for every nonzero `q` when the `β_k` are positive. This is the
algebraic half of Favard's theorem: the polynomials of a recurrence with positive `β_k` are the
orthogonal polynomials of a positive-definite moment functional. Its analytic half represents `L`
as integration against a measure, obtained as a limit of the Gauss rules of `L`. If
`p_n = ∏ (X - x_i)` with distinct `x_i` (over `ℝ` with positive `β_k`, see
`Polynomial.exists_strictMono_monicThreeTerm_eq_prod`), the rule with the nodes `x_i` and the
weights `L ℓ_i`, `ℓ_i` the Lagrange basis polynomials of the nodes, computes `L q` exactly for
`deg q < 2n`. When the `β_k` are positive, the zeros of a split `p_n` are automatically distinct
and the weights are positive.

## Main definitions

* `Polynomial.monicThreeTermBasis α β`: the basis `(p_n)` of `R[X]`.
* `Polynomial.recurrenceFunctional α β`: the coordinate on `p₀`, the functional of the recurrence.

## Main results

* `Polynomial.recurrenceFunctional_monicThreeTerm`, `Polynomial.eq_recurrenceFunctional_iff`:
  `L p_n = δ_{n0}`, and this characterizes `L`.
* `Polynomial.recurrenceFunctional_X`: the first moment `L X = α₀`.
* `Polynomial.recurrenceFunctional_mul_monicThreeTerm_eq_zero`: `L(q p_n) = 0` for `deg q < n`.
* `Polynomial.recurrenceFunctional_monicThreeTerm_mul_monicThreeTerm`:
  `L(p_m p_n) = δ_{mn} β₁ ⋯ β_n`.
* `Polynomial.apply_monicThreeTerm_divByMonic_X_sub_C`: any linear functional `Λ` with `Λ(p_j) = 0`
  for `0 < j < n`, applied in the variable `x` to the divided difference
  `(p_n(x) - p_n(z)) / (x - z)`, gives `Λ(1) p_n^{(0)}(z)`, with `p_n^{(0)}` the corecursive
  polynomial.
* `Polynomial.recurrenceFunctional_monicThreeTerm_divByMonic_X_sub_C`: for the functional `L` of
  the recurrence, the value is `p_n^{(0)}(z)`.
* `Polynomial.recurrenceFunctional_mul_self_pos`: `L(q²) > 0` for `q ≠ 0` when `β_k > 0` for
  `1 ≤ k ≤ deg q`.
* `Polynomial.recurrenceFunctional_eq_sum_mul_eval`: if `p_n = ∏ (X - x_i)` with distinct `x_i`,
  the Gauss rule `Σ_i L(ℓ_i) q(x_i)` computes `L q` for `deg q < 2n`.
* `Polynomial.injective_of_monicThreeTerm_eq_prod`: in a linearly ordered ring, if `β_k > 0` for
  `1 ≤ k < n` and `p_n = ∏ (X - x_i)`, the `x_i` are distinct.
* `Polynomial.recurrenceFunctional_lagrangeBasis_pos`: in a linearly ordered field, under the same
  hypotheses, the weights `L(ℓ_i)` of the Gauss rule are positive.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 4.4, pp. 21–22, and Theorem 6.1, p. 32.
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 5.10, p. 100.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorems 1.45–1.46, pp. 21–23.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 2.3.2, p. 27.
-/

public section

open Finset Module

namespace Polynomial

variable {R : Type*} [CommRing R]

section Basis

variable [Nontrivial R] (α β : ℕ → R)

/-- The recurrence polynomials `p_n = monicThreeTerm α β n` as a basis of `R[X]`: they are monic
of degree `n`. -/
noncomputable def monicThreeTermBasis : Basis ℕ R R[X] :=
  Sequence.basisOfIsUnitLeadingCoeff ⟨monicThreeTerm α β, degree_monicThreeTerm α β⟩
    fun n ↦ by simp [leadingCoeff_monicThreeTerm]

@[simp]
theorem monicThreeTermBasis_apply (n : ℕ) : monicThreeTermBasis α β n = monicThreeTerm α β n :=
  Sequence.basisOfIsUnitLeadingCoeff_apply _ _ n

/-- The *functional of the recurrence* (Chihara, Ch. I, Theorem 4.4): the linear functional on
`R[X]` sending a polynomial to its coordinate on `p₀ = 1` in the basis of the recurrence
polynomials `p_n = monicThreeTerm α β n`. It is characterized by `L 1 = 1` and `L p_n = 0` for
`n ≥ 1` (`Polynomial.eq_recurrenceFunctional_iff`). -/
noncomputable def recurrenceFunctional : R[X] →ₗ[R] R :=
  (monicThreeTermBasis α β).coord 0

theorem recurrenceFunctional_def :
    recurrenceFunctional α β = (monicThreeTermBasis α β).coord 0 :=
  (rfl)

/-- The functional of the recurrence takes the value `1` on `p₀` and `0` on every `p_n`,
`n ≥ 1`. -/
theorem recurrenceFunctional_monicThreeTerm (n : ℕ) :
    recurrenceFunctional α β (monicThreeTerm α β n) = if n = 0 then 1 else 0 := by
  rw [recurrenceFunctional_def, Basis.coord_apply, ← monicThreeTermBasis_apply, Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[simp↓]
theorem recurrenceFunctional_monicThreeTerm_succ (n : ℕ) :
    recurrenceFunctional α β (monicThreeTerm α β (n + 1)) = 0 := by
  simp [recurrenceFunctional_monicThreeTerm]

@[simp]
theorem recurrenceFunctional_one : recurrenceFunctional α β 1 = 1 := by
  simpa using recurrenceFunctional_monicThreeTerm α β 0

@[simp]
theorem recurrenceFunctional_C (a : R) : recurrenceFunctional α β (C a) = a := by
  rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, recurrenceFunctional_one, smul_eq_mul, mul_one]

/-- The first moment of the functional of the recurrence: `L X = α₀`. -/
@[simp]
theorem recurrenceFunctional_X : recurrenceFunctional α β X = α 0 := by
  have h := recurrenceFunctional_monicThreeTerm_succ α β 0
  rwa [zero_add, monicThreeTerm_one, map_sub, recurrenceFunctional_C, sub_eq_zero] at h

/-- **The functional of the recurrence is unique**: a linear functional on `R[X]` is
`recurrenceFunctional α β` exactly when it takes the value `1` on `1` and `0` on every
recurrence polynomial `p_n`, `n ≥ 1`. -/
theorem eq_recurrenceFunctional_iff (f : R[X] →ₗ[R] R) :
    f = recurrenceFunctional α β ↔ f 1 = 1 ∧ ∀ n, f (monicThreeTerm α β (n + 1)) = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨recurrenceFunctional_one α β,
    recurrenceFunctional_monicThreeTerm_succ α β⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  refine (monicThreeTermBasis α β).ext fun n ↦ ?_
  cases n with
  | zero => simp [h₀]
  | succ n => simp [h₁]

end Basis

section Orthogonality

variable [Nontrivial R] (α β : ℕ → R)

/-- `L(Xᵏ p_n) = 0` for `k < n`. -/
private theorem recurrenceFunctional_X_pow_mul_monicThreeTerm {k n : ℕ} (h : k < n) :
    recurrenceFunctional α β (X ^ k * monicThreeTerm α β n) = 0 := by
  induction k generalizing n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, mul_assoc, X_mul_monicThreeTerm_succ]
    simp only [mul_add, ← smul_eq_C_mul, mul_smul_comm, map_add, map_smul,
      ih (by omega : k < n + 2), ih (by omega : k < n + 1), ih (by omega : k < n), smul_zero,
      add_zero]

/-- **The recurrence polynomials are orthogonal for the functional of the recurrence**: `p_n` is
orthogonal to every polynomial of degree less than `n`. -/
theorem recurrenceFunctional_mul_monicThreeTerm_eq_zero {q : R[X]} {n : ℕ}
    (hq : q.natDegree < n) : recurrenceFunctional α β (q * monicThreeTerm α β n) = 0 := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
  rw [sum_mul, map_sum]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [mul_assoc, ← smul_eq_C_mul, map_smul,
    recurrenceFunctional_X_pow_mul_monicThreeTerm α β (by grind), smul_zero]

/-- `L(p_m p_n) = 0` for `m < n`. -/
private theorem recurrenceFunctional_monicThreeTerm_mul_monicThreeTerm_of_lt {m n : ℕ}
    (h : m < n) : recurrenceFunctional α β (monicThreeTerm α β m * monicThreeTerm α β n) = 0 :=
  recurrenceFunctional_mul_monicThreeTerm_eq_zero α β ((natDegree_monicThreeTerm α β m).trans_lt h)

/-- `L(p_n · X p_{n+1}) = β_{n+1} L(p_n²)`, from the recurrence `X p_{n+1} = p_{n+2} +
α_{n+1} p_{n+1} + β_{n+1} p_n` and the orthogonality of `p_n` to `p_{n+1}` and `p_{n+2}`. -/
private theorem recurrenceFunctional_monicThreeTerm_mul_X_mul_succ (n : ℕ) :
    recurrenceFunctional α β (monicThreeTerm α β n * (X * monicThreeTerm α β (n + 1))) =
      β (n + 1) * recurrenceFunctional α β (monicThreeTerm α β n * monicThreeTerm α β n) := by
  rw [X_mul_monicThreeTerm_succ]
  simp only [mul_add, ← smul_eq_C_mul, mul_smul_comm, map_add, map_smul, smul_eq_mul,
    recurrenceFunctional_monicThreeTerm_mul_monicThreeTerm_of_lt α β (by omega : n < n + 2),
    recurrenceFunctional_monicThreeTerm_mul_monicThreeTerm_of_lt α β (by omega : n < n + 1),
    mul_zero, zero_add]

/-- `L(X p_n · p_{n+1}) = L(p_{n+1}²)`: `X p_n - p_{n+1}` has degree at most `n`. -/
private theorem recurrenceFunctional_X_mul_mul_monicThreeTerm_succ (n : ℕ) :
    recurrenceFunctional α β (X * monicThreeTerm α β n * monicThreeTerm α β (n + 1)) =
      recurrenceFunctional α β (monicThreeTerm α β (n + 1) * monicThreeTerm α β (n + 1)) := by
  have hlt {m : ℕ} (hm : m < n + 1) :=
    recurrenceFunctional_monicThreeTerm_mul_monicThreeTerm_of_lt α β hm
  rcases n with _ | n
  · rw [X_mul_monicThreeTerm_zero, add_mul, map_add, mul_assoc, ← smul_eq_C_mul, map_smul,
      hlt (by omega : 0 < 0 + 1), smul_zero, add_zero]
  · rw [X_mul_monicThreeTerm_succ]
    simp only [add_mul, ← smul_eq_C_mul, smul_mul_assoc, map_add, map_smul,
      hlt (by omega : n + 1 < n + 1 + 1), hlt (by omega : n < n + 1 + 1), smul_zero, add_zero]

/-- The squared norms of the recurrence polynomials for the functional of the recurrence:
`L(p_n²) = β₁ ⋯ β_n` (Chihara, Ch. I, Theorem 4.4). -/
theorem recurrenceFunctional_monicThreeTerm_mul_self (n : ℕ) :
    recurrenceFunctional α β (monicThreeTerm α β n * monicThreeTerm α β n) =
      ∏ k ∈ range n, β (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← recurrenceFunctional_X_mul_mul_monicThreeTerm_succ, mul_comm X, mul_assoc,
      recurrenceFunctional_monicThreeTerm_mul_X_mul_succ, ih, prod_range_succ, mul_comm]

/-- **Orthogonality for the functional of the recurrence** (Chihara, Ch. I, Theorem 4.4;
Schmüdgen, Theorem 5.10): `L(p_m p_n) = δ_{mn} β₁ ⋯ β_n`. -/
theorem recurrenceFunctional_monicThreeTerm_mul_monicThreeTerm (m n : ℕ) :
    recurrenceFunctional α β (monicThreeTerm α β m * monicThreeTerm α β n) =
      if m = n then ∏ k ∈ range n, β (k + 1) else 0 := by
  split_ifs with h
  · rw [h, recurrenceFunctional_monicThreeTerm_mul_self]
  rcases lt_or_gt_of_ne h with h | h
  · exact recurrenceFunctional_monicThreeTerm_mul_monicThreeTerm_of_lt α β h
  · rw [mul_comm]
    exact recurrenceFunctional_monicThreeTerm_mul_monicThreeTerm_of_lt α β h

end Orthogonality

section Corecursive

variable {α β : ℕ → R}

/-- **The corecursive polynomials as divided differences.** If a linear functional `L` vanishes on
the recurrence polynomials `p₁, …, p_{n-1}`, then applying it to the quotient of `p_n` by `X - z`,
the polynomial `x ↦ (p_n(x) - p_n(z)) / (x - z)`, gives `L 1` times the value at `z` of the
corecursive polynomial `p_n^{(0)}` (Ismail, Theorem 2.3.2, for the functional of a measure). -/
theorem apply_monicThreeTerm_divByMonic_X_sub_C (L : R[X] →ₗ[R] R) {n : ℕ}
    (hL : ∀ j, 0 < j → j < n → L (monicThreeTerm α β j) = 0) (z : R) :
    L (monicThreeTerm α β n /ₘ (X - C z)) = L 1 * (corecursive α β n).eval z := by
  have h1 : (1 : R[X]) /ₘ (X - C z) = 0 := by rw [← C_1, C_divByMonic_X_sub_C]
  induction n using Nat.twoStepInduction with
  | zero => simp [h1]
  | one =>
    have h := X_sub_C_mul_divByMonic_X_sub_C 1 (α 0) z
    rw [mul_one, h1, mul_zero, add_zero] at h
    simp [h]
  | more n ih₀ ih₁ =>
    rw [monicThreeTerm_add_two, sub_divByMonic, X_sub_C_mul_divByMonic_X_sub_C, ← smul_eq_C_mul,
      ← smul_eq_C_mul, smul_divByMonic, map_sub, map_add, map_smul, map_smul,
      hL (n + 1) n.succ_pos (by omega), ih₀ fun j hj hjn ↦ hL j hj (by omega),
      ih₁ fun j hj hjn ↦ hL j hj (by omega), corecursive_add_two]
    simp only [smul_eq_mul, eval_sub, eval_mul, eval_X, eval_C]
    ring

/-- **The corecursive polynomials from the functional of the recurrence**: applying
`L = recurrenceFunctional α β` to the polynomial `x ↦ (p_n(x) - p_n(z)) / (x - z)` gives
`p_n^{(0)}(z)`. -/
@[simp]
theorem recurrenceFunctional_monicThreeTerm_divByMonic_X_sub_C [Nontrivial R] (α β : ℕ → R)
    (n : ℕ) (z : R) :
    recurrenceFunctional α β (monicThreeTerm α β n /ₘ (X - C z)) =
      (corecursive α β n).eval z := by
  have hL (j : ℕ) (hj : 0 < j) (_ : j < n) :
      recurrenceFunctional α β (monicThreeTerm α β j) = 0 := by
    rw [recurrenceFunctional_monicThreeTerm, ite_eq_right hj.ne']
  rw [apply_monicThreeTerm_divByMonic_X_sub_C _ hL, recurrenceFunctional_one, one_mul]

end Corecursive

section Positivity

variable [LinearOrder R] [IsStrictOrderedRing R] (α β : ℕ → R)

/-- **The functional of a recurrence with positive `β_k` is positive definite** (Chihara, Ch. I,
Theorem 4.4): `L(q²) > 0` for every nonzero polynomial `q`, provided `β_k > 0` for
`1 ≤ k ≤ deg q`. -/
theorem recurrenceFunctional_mul_self_pos {q : R[X]} (hq : q ≠ 0)
    (hβ : ∀ k, 0 < k → k ≤ q.natDegree → 0 < β k) :
    0 < recurrenceFunctional α β (q * q) := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
  -- split off the leading term: `q = c p_d + r` with `deg r < d`
  set c := q.leadingCoeff
  set r := q - C c * monicThreeTerm α β d
  have hc : c ≠ 0 := leadingCoeff_ne_zero.2 hq
  have hqr : q = C c * monicThreeTerm α β d + r := by rw [add_sub_cancel]
  have hr : r = 0 ∨ r.natDegree < d := by
    refine or_iff_not_imp_left.2 fun hr0 ↦
      hd ▸ natDegree_lt_natDegree hr0 (degree_sub_lt_left ?_ hq ?_)
    · rw [degree_C_mul hc, degree_monicThreeTerm, degree_eq_natDegree hq, hd]
    · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_monicThreeTerm, mul_one]
  have hrd : recurrenceFunctional α β (r * monicThreeTerm α β d) = 0 := by
    rcases hr with hr | hr
    · rw [hr, zero_mul, map_zero]
    · exact recurrenceFunctional_mul_monicThreeTerm_eq_zero α β hr
  have hrr : 0 ≤ recurrenceFunctional α β (r * r) := by
    by_cases hr0 : r = 0
    · rw [hr0, mul_zero, map_zero]
    have hr := hr.resolve_left hr0
    exact (ih _ hr hr0 (fun k hk hkr ↦ hβ k hk (by omega)) rfl).le
  have hprod : 0 < ∏ k ∈ range d, β (k + 1) :=
    prod_pos fun k hk ↦ hβ (k + 1) k.succ_pos (by rw [mem_range] at hk; omega)
  have hL : recurrenceFunctional α β (q * q) =
      c * c * ∏ k ∈ range d, β (k + 1) +
        2 * c * recurrenceFunctional α β (r * monicThreeTerm α β d) +
        recurrenceFunctional α β (r * r) := by
    rw [hqr, ← recurrenceFunctional_monicThreeTerm_mul_self α β]
    simp only [add_mul, mul_add, ← smul_eq_C_mul, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      smul_eq_mul, mul_comm (monicThreeTerm α β d) r]
    ring
  rw [hL, hrd, mul_zero, add_zero]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_self_pos.2 hc) hprod) hrr

/-- **The zeros of a recurrence polynomial with positive `β_k` are simple** (compare Chihara,
Ch. I, §5). In a linearly ordered commutative ring, if `β_k > 0` for `1 ≤ k < n` and
`p_n = ∏ (X - x_i)`, then the `x_i` are distinct. -/
theorem injective_of_monicThreeTerm_eq_prod {n : ℕ} {x : Fin n → R}
    (hβ : ∀ k, 0 < k → k < n → 0 < β k)
    (hp : monicThreeTerm α β n = ∏ i, (X - C (x i))) : Function.Injective x := by
  -- if `x_i = x_j = a` for `i ≠ j`, then `p_n = (X - a)² s` with `deg s = n - 2`, and
  -- `0 = L(s p_n) = L(((X - a) s)²) > 0`
  intro i j hij
  by_contra hne
  set s := ∏ k ∈ (univ.erase i).erase j, (X - C (x k))
  have hs : s.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _
  have hps : monicThreeTerm α β n = (X - C (x i)) * ((X - C (x i)) * s) := by
    rw [hp, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩), hij]
  have hdeg := congrArg natDegree hps
  rw [natDegree_monicThreeTerm, (monic_X_sub_C _).natDegree_mul ((monic_X_sub_C _).mul hs),
    (monic_X_sub_C _).natDegree_mul hs, natDegree_X_sub_C] at hdeg
  have h0 : recurrenceFunctional α β (s * monicThreeTerm α β n) = 0 :=
    recurrenceFunctional_mul_monicThreeTerm_eq_zero α β (by omega)
  rw [hps, show s * ((X - C (x i)) * ((X - C (x i)) * s)) =
    ((X - C (x i)) * s) * ((X - C (x i)) * s) by ring] at h0
  refine (recurrenceFunctional_mul_self_pos α β ((monic_X_sub_C _).mul hs).ne_zero
    fun k hk hkr ↦ hβ k hk ?_).ne' h0
  rw [(monic_X_sub_C _).natDegree_mul hs, natDegree_X_sub_C] at hkr
  omega

end Positivity

section Gauss

variable {K : Type*} [Field K] (α β : ℕ → K) {n : ℕ} {x : Fin n → K}

/-- If `p_n = ∏ (X - x_i)`, the node polynomial of the `x_i` is orthogonal for `L` to every
polynomial of degree less than `n`. -/
private theorem recurrenceFunctional_nodal_mul (hp : monicThreeTerm α β n = ∏ i, (X - C (x i)))
    {r : K[X]} (hr : r.natDegree < n) :
    recurrenceFunctional α β (Lagrange.nodal univ x * r) = 0 := by
  rw [Lagrange.nodal, ← hp, mul_comm]
  exact recurrenceFunctional_mul_monicThreeTerm_eq_zero α β hr

/-- **Exactness of the Gauss rule of the functional of a recurrence** (Chihara, Ch. I,
Theorem 6.1; Gautschi, Theorem 1.45). If `p_n = ∏ (X - x_i)` with distinct `x_i`, then
`L q = Σ_i L(ℓ_i) q(x_i)` for every polynomial `q` of degree less than `2n`, where `ℓ_i` is the
Lagrange basis polynomial of the node `x_i`. -/
theorem recurrenceFunctional_eq_sum_mul_eval (hx : Function.Injective x)
    (hp : monicThreeTerm α β n = ∏ i, (X - C (x i))) {q : K[X]} (hq : q.natDegree < 2 * n) :
    recurrenceFunctional α β q =
      ∑ i, recurrenceFunctional α β (Lagrange.basis univ x i) * q.eval (x i) := by
  refine Lagrange.apply_eq_sum_apply_basis_mul_eval _ hx.injOn
    (fun r hr ↦ recurrenceFunctional_nodal_mul α β hp hr)
    (by rwa [card_univ, Fintype.card_fin, ← two_mul])

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The weights of the Gauss rule of the functional of a recurrence are positive**
(Chihara, Ch. I, Theorem 6.1; Gautschi, Theorem 1.46). In a linearly ordered field, if
`β_k > 0` for `1 ≤ k < n` and `p_n = ∏ (X - x_i)`, then `L(ℓ_i) > 0` for the Lagrange basis
polynomial `ℓ_i` of every node `x_i`; the nodes are distinct by
`Polynomial.injective_of_monicThreeTerm_eq_prod`. -/
theorem recurrenceFunctional_lagrangeBasis_pos (hβ : ∀ k, 0 < k → k < n → 0 < β k)
    (hp : monicThreeTerm α β n = ∏ i, (X - C (x i))) (i : Fin n) :
    0 < recurrenceFunctional α β (Lagrange.basis univ x i) := by
  refine Lagrange.apply_basis_pos _ (injective_of_monicThreeTerm_eq_prod α β hβ hp).injOn
    (fun r hr ↦ recurrenceFunctional_nodal_mul α β hp hr) (by simp)
    (fun r hr hrn ↦ recurrenceFunctional_mul_self_pos α β hr fun k hk hkr ↦ hβ k hk ?_)
    (mem_univ i)
  rw [card_univ, Fintype.card_fin] at hrn
  omega

end Gauss

end Polynomial
