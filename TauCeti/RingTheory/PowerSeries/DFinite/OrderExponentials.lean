/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.PowerSeries.DFinite.Order
import TauCeti.RingTheory.PowerSeries.DFinite.Subalgebra
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Transcendental

/-!
# The D-finite order of an exponential polynomial

Let `k` be a field, `K` a nontrivial commutative `ℚ`-algebra over `k`, `a₁, …, aₙ ∈ k` pairwise
distinct and `q₁, …, qₙ ∈ k[X]` nonzero. Then the least order of a linear differential equation with
coefficients in `k[X]` for `∑ qᵢ(X) exp (aᵢ X)` is `n`. In particular the bound `r + s` of
`PowerSeries.exists_equation_add_le` for the order of a sum is attained for all `r` and `s`.

## Main results

* `PowerSeries.dfiniteOrder_sum_polynomial_smul_rescale_exp`: the order of `∑ qᵢ(X) exp (aᵢ X)`.
* `PowerSeries.dfiniteOrder_sum_rescale_exp`, `PowerSeries.dfiniteOrder_polynomial_smul_exp`,
  `PowerSeries.dfiniteOrder_exp`: the cases `qᵢ = 1` and `n = 1`, `a₁ = 1`.
* `PowerSeries.exists_dfiniteOrder_add_eq`: series of orders `r` and `s` whose sum
  has order `r + s`.

## Proof

The derivatives of the sum lie in the span of the `n` exponentials, so the order is at most `n`.
Conversely an equation `∑ⱼ pⱼ y⁽ʲ⁾ = 0` gives `∑ⱼ pⱼ (D + aᵢ)ʲ qᵢ = 0` for every `i`, since the
exponentials are linearly independent over the polynomials. With `d` the largest degree of the `pⱼ`,
the terms of highest degree show that the nonzero polynomial `∑ⱼ [X^d] pⱼ Tʲ` vanishes at the `n`
points `aᵢ`.

## References

* S. Melczer, *An Invitation to Analytic Combinatorics*, Springer, 2021, Proposition 2.15, p. 61,
  for the bound `r + s`.
-/

public section

open Polynomial

namespace PowerSeries

variable {k K ι : Type*} [Field k] [CommRing K] [Algebra ℚ K] [Algebra k K]

private theorem iterate_derivative_sum_polynomial_smul_rescale_exp (s : Finset ι) (a : ι → k)
    (q : ι → k[X]) (m : ℕ) :
    (d⁄dX)^[m] (∑ i ∈ s, q i • rescale (algebraMap k K (a i)) (exp K)) =
      ∑ i ∈ s, expDerivFactor (a i) m (q i) • rescale (algebraMap k K (a i)) (exp K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterate_map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, iterate_map_add, ih,
      iterate_derivative_polynomial_smul_rescale_exp]

/-- If `∑ⱼ pⱼ (D + aᵢ)ʲ qᵢ = 0` for the `i ∈ s`, where the `aᵢ` are pairwise distinct, the `qᵢ` are
nonzero and `j` runs over `0, …, r`, with `p_r ≠ 0`, then `s` has at most `r` elements. -/
private theorem card_le_of_sum_mul_expDerivFactor_eq_zero {s : Finset ι} {a : ι → k}
    (ha : Set.InjOn a s) {q : ι → k[X]} (hq : ∀ i ∈ s, q i ≠ 0) {r : ℕ} {p : Fin (r + 1) → k[X]}
    (hp : p (Fin.last r) ≠ 0)
    (h : ∀ i ∈ s, ∑ j, p j * expDerivFactor (a i) j (q i) = 0) : s.card ≤ r := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ (p j).degree)
    ⟨Fin.last r, Finset.mem_univ _⟩
  have hpj₀ : p j₀ ≠ 0 := fun h0 ↦ hp <| degree_eq_bot.mp <| le_bot_iff.mp <| by
    simpa [h0] using hj₀ (Fin.last r) (Finset.mem_univ _)
  let T : k[X] := ∑ j : Fin (r + 1),
    Polynomial.C ((p j).coeff (p j₀).natDegree) * Polynomial.X ^ (j : ℕ)
  have hT : T ≠ 0 := fun h0 ↦ leadingCoeff_ne_zero.mpr hpj₀ <| by
    simpa [T, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using
      congrArg (fun P : k[X] ↦ P.coeff j₀) h0
  have hdeg : T.natDegree ≤ r := natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.is_lt)
  have hroot (i : ι) (hi : i ∈ s) : T.eval (a i) = 0 := by
    have hc := congrArg (fun P : k[X] ↦ P.coeff ((p j₀).natDegree + (q i).natDegree)) (h i hi)
    simp only [finsetSum_coeff, coeff_zero] at hc
    rw [Finset.sum_congr rfl fun j _ ↦ coeff_mul_add_eq_of_natDegree_le
      (natDegree_le_natDegree (hj₀ j (Finset.mem_univ _)))
        (natDegree_expDerivFactor_le _ _ _)] at hc
    simp only [coeff_natDegree_expDerivFactor, ← mul_assoc, ← Finset.sum_mul] at hc
    simpa [T, eval_finsetSum] using
      (mul_eq_zero.mp hc).resolve_right (leadingCoeff_ne_zero.mpr (hq i hi))
  rw [← Finset.card_image_of_injOn ha]
  exact (card_le_degree_of_subset_roots fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (mem_roots hT).mpr (hroot i hi)).trans hdeg

/-- An exponential polynomial `∑ qᵢ(X) exp (aᵢ X)` with `qᵢ ∈ k[X]` and `aᵢ ∈ k` is D-finite. -/
theorem isDFinite_sum_polynomial_smul_rescale_exp (s : Finset ι) (a : ι → k) (q : ι → k[X]) :
    IsDFinite k (∑ i ∈ s, q i • rescale (algebraMap k K (a i)) (exp K)) := by
  refine mem_dfiniteSubalgebra.mp (Subalgebra.sum_mem _ fun i _ ↦ mem_dfiniteSubalgebra.mpr ?_)
  rcases eq_or_ne (q i) 0 with h | h
  · simp [h]
  · exact (isDFinite_polynomial_smul_iff h).mpr (isDFinite_exp.rescale (a i))

/-- **The order of an exponential polynomial.** For pairwise distinct frequencies `aᵢ ∈ k` and
nonzero polynomials `qᵢ ∈ k[X]`, `i ∈ s`, the least order of a linear differential equation with
coefficients in `k[X]` for `∑ i ∈ s, qᵢ(X) exp (aᵢ X)` is the number of elements of `s`. -/
theorem dfiniteOrder_sum_polynomial_smul_rescale_exp [Nontrivial K] {s : Finset ι} {a : ι → k}
    (ha : Set.InjOn a s) {q : ι → k[X]} (hq : ∀ i ∈ s, q i ≠ 0) :
    dfiniteOrder k (∑ i ∈ s, q i • rescale (algebraMap k K (a i)) (exp K)) = s.card := by
  classical
  refine le_antisymm ?_ ?_
  · refine dfiniteOrder_le_of_forall_mem_span (Finset.card_image_le
      (s := s) (f := fun i ↦ rescale (algebraMap k K (a i)) (exp K))) fun m _ ↦ ?_
    rw [iterate_derivative_sum_polynomial_smul_rescale_exp]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <| Submodule.subset_span <|
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)
  obtain ⟨p, hp, h⟩ :=
    (isDFinite_sum_polynomial_smul_rescale_exp (K := K) s a q).exists_minimal_equation
  refine card_le_of_sum_mul_expDerivFactor_eq_zero ha hq hp ?_
  simp only [iterate_derivative_sum_polynomial_smul_rescale_exp, Finset.smul_sum, smul_smul] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul] at h
  -- The exponentials are linearly independent over `K[X]`, and `k[X] → K[X]` is injective.
  have hli := linearIndependent_iff'.mp
    (linearIndependent_rescale_exp (R := K) (Set.injOn_iff_injective.mp ha)) s.attach
    fun i ↦ (∑ j, p j * expDerivFactor (a i) j (q i)).map (algebraMap k K)
  intro i hi
  refine (Polynomial.map_eq_zero_iff (algebraMap k K).injective).mp (hli ?_ ⟨i, hi⟩ (by simp))
  simp only [polynomial_map_algebraMap_smul, Set.domRestrict_apply]
  exact (Finset.sum_attach s _).trans h

/-- A sum of `n` exponentials `exp (aᵢ X)` with pairwise distinct `aᵢ ∈ k` has minimal differential
order `n`. -/
theorem dfiniteOrder_sum_rescale_exp [Nontrivial K] {s : Finset ι} {a : ι → k}
    (ha : Set.InjOn a s) :
    dfiniteOrder k (∑ i ∈ s, rescale (algebraMap k K (a i)) (exp K)) = s.card := by
  simpa using dfiniteOrder_sum_polynomial_smul_rescale_exp (K := K) ha (q := 1)
    fun _ _ ↦ one_ne_zero

/-- In characteristic zero, the product of a nonzero polynomial `q ∈ k[X]` and the formal
exponential has differential order one. -/
@[simp]
theorem dfiniteOrder_polynomial_smul_exp [Nontrivial K] {q : k[X]} (hq : q ≠ 0) :
    dfiniteOrder k (q • exp K) = 1 := by
  simpa using dfiniteOrder_sum_polynomial_smul_rescale_exp (K := K) (s := {()}) (a := 1)
    (q := fun _ ↦ q) (Set.injOn_of_injective (Function.injective_of_subsingleton _)) fun _ _ ↦ hq

/-- In characteristic zero the formal exponential has differential order one. -/
@[simp]
theorem dfiniteOrder_exp [Nontrivial K] : dfiniteOrder k (exp K) = 1 := by
  simpa using dfiniteOrder_polynomial_smul_exp (k := k) (K := K) one_ne_zero

/-- The bound of `PowerSeries.exists_equation_add_le` is attained: over a field `k` of
characteristic zero there are, for all `r` and `s`, D-finite series of orders `r` and `s` whose sum
has order `r + s`. -/
theorem exists_dfiniteOrder_add_eq (k : Type*) [Field k] [CharZero k] (r s : ℕ) :
    ∃ f g : k⟦X⟧, IsDFinite k f ∧ IsDFinite k g ∧ dfiniteOrder k f = r ∧ dfiniteOrder k g = s ∧
      dfiniteOrder k (f + g) = r + s := by
  let S (t : Finset ℕ) : k⟦X⟧ := ∑ i ∈ t, rescale (algebraMap k k (i : k)) (exp k)
  have hS (t : Finset ℕ) : dfiniteOrder k (S t) = t.card :=
    dfiniteOrder_sum_rescale_exp Nat.cast_injective.injOn
  have hD (t : Finset ℕ) : IsDFinite k (S t) := by
    simpa [S] using isDFinite_sum_polynomial_smul_rescale_exp (K := k) t (fun i : ℕ ↦ (i : k)) 1
  refine ⟨S (Finset.range r), S (Finset.Ico r (r + s)), hD _, hD _, by simp [hS], by simp [hS], ?_⟩
  have hadd : S (Finset.range r) + S (Finset.Ico r (r + s)) = S (Finset.range (r + s)) :=
    Finset.sum_range_add_sum_Ico _ (Nat.le_add_right r s)
  rw [hadd, hS, Finset.card_range]

end PowerSeries
