/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.PowerSeries.DFinite.Order.Basic
import TauCeti.RingTheory.PowerSeries.DFinite.Subalgebra
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Transcendental

/-!
# The D-finite order of an exponential polynomial

Let `k` be a field, `K` a nontrivial commutative `ℚ`-algebra over `k`, `a₁, …, aₙ ∈ k` pairwise
distinct and `q₁, …, qₙ ∈ k[X]` nonzero. Then the least order of a homogeneous linear differential
equation with coefficients in `k[X]` for `∑ qᵢ(X) exp (aᵢ X)` is `n`.
In particular the bound `r + s` of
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

/-- An exponential polynomial `∑ qᵢ(X) exp (aᵢ X)` with `qᵢ ∈ k[X]` and `aᵢ ∈ k` is D-finite. -/
theorem _root_.Finset.isDFinite_sum_polynomial_smul_rescale_exp
    (s : Finset ι) (a : ι → k) (q : ι → k[X]) :
    IsDFinite k (∑ i ∈ s, q i • rescale (algebraMap k K (a i)) (exp K)) := by
  refine mem_dfiniteSubalgebra.mp (Subalgebra.sum_mem _ fun i _ ↦ mem_dfiniteSubalgebra.mpr ?_)
  rcases eq_or_ne (q i) 0 with h | h
  · simp [h]
  · exact (isDFinite_polynomial_smul_iff h).mpr (isDFinite_exp.rescale (a i))

/-- **The order of an exponential polynomial.** For pairwise distinct frequencies `aᵢ ∈ k` and
nonzero polynomials `qᵢ ∈ k[X]`, `i ∈ s`, the least order of a homogeneous linear differential
equation with coefficients in `k[X]` for `∑ i ∈ s, qᵢ(X) exp (aᵢ X)` is the cardinality of `s`. -/
theorem dfiniteOrder_sum_polynomial_smul_rescale_exp [Nontrivial K] {s : Finset ι} {a : ι → k}
    (ha : Set.InjOn a s) {q : ι → k[X]} (hq : ∀ i ∈ s, q i ≠ 0) :
    dfiniteOrder k (∑ i ∈ s, q i • rescale (algebraMap k K (a i)) (exp K)) = s.card := by
  classical
  refine le_antisymm ?_ ?_
  · refine dfiniteOrder_le_of_forall_smul_mem_span (Finset.card_image_le
      (s := s) (f := fun i ↦ rescale (algebraMap k K (a i)) (exp K))) one_ne_zero fun m _ ↦ ?_
    simp only [one_smul, iterate_derivative_sum, iterate_derivative_polynomial_smul_rescale_exp]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <| Submodule.subset_span <|
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)
  obtain ⟨p, hp, h⟩ :=
    (s.isDFinite_sum_polynomial_smul_rescale_exp (K := K) a q).exists_minimal_equation
  refine card_le_of_sum_mul_expDerivFactor_eq_zero ha hq hp ?_
  simp only [iterate_derivative_sum, iterate_derivative_polynomial_smul_rescale_exp,
    Finset.smul_sum, smul_smul] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul] at h
  -- The exponentials are linearly independent over `K[X]`, and `k[X] → K[X]` is injective.
  have hli : LinearIndepOn K[X] (fun i ↦ rescale (algebraMap k K (a i)) (exp K)) s :=
    linearIndependent_rescale_exp (R := K) (Set.injOn_iff_injective.mp ha)
  intro i hi
  refine (Polynomial.map_eq_zero_iff (algebraMap k K).injective).mp <|
    linearIndepOn_finset_iff.mp hli
      (fun i ↦ (∑ j, p j * expDerivFactor (a i) j (q i)).map (algebraMap k K)) ?_ i hi
  simpa only [polynomial_map_algebraMap_smul] using h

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
characteristic zero and any nontrivial coefficient algebra `K`, there are D-finite series of
orders `r` and `s` whose sum has order `r + s`. -/
theorem exists_dfiniteOrder_add_eq (k K : Type*) [Field k] [CharZero k] [CommRing K]
    [Nontrivial K] [Algebra k K] (r s : ℕ) :
    ∃ f g : K⟦X⟧, IsDFinite k f ∧ IsDFinite k g ∧ dfiniteOrder k f = r ∧ dfiniteOrder k g = s ∧
      dfiniteOrder k (f + g) = r + s := by
  let : Algebra ℚ K := ((algebraMap k K).comp (algebraMap ℚ k)).toAlgebra
  let S (t : Finset ℕ) : K⟦X⟧ := ∑ i ∈ t, rescale (algebraMap k K (i : k)) (exp K)
  have hS (t : Finset ℕ) : dfiniteOrder k (S t) = t.card :=
    dfiniteOrder_sum_rescale_exp Nat.cast_injective.injOn
  have hD (t : Finset ℕ) : IsDFinite k (S t) := by
    simpa [S] using t.isDFinite_sum_polynomial_smul_rescale_exp (K := K) (fun i : ℕ ↦ (i : k)) 1
  refine ⟨S (Finset.range r), S (Finset.Ico r (r + s)), hD _, hD _, by simp [hS], by simp [hS], ?_⟩
  have hadd : S (Finset.range r) + S (Finset.Ico r (r + s)) = S (Finset.range (r + s)) :=
    Finset.sum_range_add_sum_Ico _ (Nat.le_add_right r s)
  rw [hadd, hS, Finset.card_range]

end PowerSeries
