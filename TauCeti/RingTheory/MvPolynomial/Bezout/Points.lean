/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import TauCeti.Algebra.MvPolynomial.SignSets
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.BigOperators.Associated
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Evaluation.Span
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The Bézout bound for points of the plane

Two polynomials `P, Q ∈ K[x₁, x₂]` over a field `K` without a common factor of positive degree have
at most `deg P · deg Q` common zeros in `K²`
(`MvPolynomial.encard_zeroSet_inter_zeroSet_le`). So a plane curve `Z(P)` with `P` irreducible and
infinitely many points determines `P`: a polynomial `f` vanishes on the curve exactly when `P`
divides `f` (`Irreducible.dvd_iff_zeroSet_subset`). Counting degrees, the irreducible curves with
infinitely many points that lie in the zero set of a nonzero polynomial `f` have total degree at
most `deg f` (`MvPolynomial.sum_totalDegree_le_of_zeroSet_subset`). These statements bound the
number of lines, circles and other curves that the zero set of a polynomial contains.

## Implementation notes

The bound counts dimensions, as in the Bézout bound for lines
`MvPolynomial.card_lines_subset_inter_le`. Evaluation at `N` common zeros maps the space of
polynomials of degree at most `m` onto `K ^ N` for large `m`, and it kills the multiples of `P` and
of `Q`, whose span has codimension at most `deg P · deg Q`
(`MvPolynomial.finrank_map_restrictTotalDegree_add_le`).

Bézout's theorem for `n` equations in `n` unknowns bounds the number of common zeros as well
(`TauCeti.MvPolynomial.finite_zeroLocus_and_ncard_le_prod_totalDegree`), but it assumes that the
system has no solutions at infinity. Two relatively prime polynomials may have some, for instance
the equations of two circles over `ℂ`.

## References

* L. Guth, *The polynomial method*, lecture notes for MIT 18.S997 (Fall 2012), lecture
  *Bezout theorem*, for the proof by counting dimensions.
-/

public section

open Module Set
open scoped Finset

namespace MvPolynomial

variable {K : Type*} [Field K]

/-- **The Bézout bound for points of the plane.** Two polynomials in two variables over a field
without a common factor of positive degree have at most `deg P · deg Q` common zeros. -/
theorem encard_zeroSet_inter_zeroSet_le {P Q : MvPolynomial (Fin 2) K} (hPQ : IsRelPrime P Q) :
    (zeroSet P ∩ zeroSet Q).encard ≤ (P.totalDegree * Q.totalDegree : ℕ) := by
  by_contra! hlt
  obtain ⟨T, hT, hTcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hfin : T.Finite := finite_of_encard_eq_coe (k := P.totalDegree * Q.totalDegree + 1)
    (by exact_mod_cast hTcard)
  obtain ⟨S, rfl⟩ := hfin.exists_finset_coe
  have hS : #S = P.totalDegree * Q.totalDegree + 1 := by
    rw [encard_coe_eq_coe_finsetCard] at hTcard
    exact_mod_cast hTcard
  have hzero (x : S) : eval (x : Fin 2 → K) P = 0 ∧ eval (x : Fin 2 → K) Q = 0 := by
    simpa using hT x.property
  -- Evaluation at `S` kills the multiples of `P` and `Q`, and has rank `#S` in large degree.
  have key := finrank_map_restrictTotalDegree_add_le hPQ
    (LinearMap.pi fun x : S => (aeval (x : Fin 2 → K)).toLinearMap)
    (fun A => _root_.funext fun x => by simp [(hzero x).1])
    (fun B => _root_.funext fun x => by simp [(hzero x).2]) #S
  rw [finrank_map_pi_aeval_eq_card fun x _ => ?_] at key
  · simp only [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin] at key
    -- The alternating sum of the four binomial coefficients is `deg P · deg Q`.
    have h2 := Nat.mul_le_mul_left 2 key
    have hchoose (m : ℕ) : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      simp [Nat.two_mul_choose_two]
    simp only [mul_add, hchoose] at h2
    nlinarith
  · obtain ⟨F, hF, hFx⟩ :=
      exists_totalDegree_le_card_eval_ne_zero_and_forall_eval_eq_zero S (x : Fin 2 → K)
    exact ⟨F, (mem_restrictTotalDegree _ _ _).2 (hF.trans (by omega)), hFx⟩

/-- An irreducible polynomial in two variables divides every polynomial that vanishes at infinitely
many of its zeros. -/
theorem _root_.Irreducible.dvd_of_infinite_zeroSet_inter {P f : MvPolynomial (Fin 2) K}
    (hP : Irreducible P) (h : (zeroSet P ∩ zeroSet f).Infinite) : P ∣ f := by
  by_contra hdvd
  exact h (finite_of_encard_le_coe
    (encard_zeroSet_inter_zeroSet_le (hP.isRelPrime_iff_not_dvd.2 hdvd)))

/-- An irreducible polynomial in two variables with infinitely many zeros divides exactly the
polynomials that vanish at all of its zeros. -/
theorem _root_.Irreducible.dvd_iff_zeroSet_subset {P f : MvPolynomial (Fin 2) K}
    (hP : Irreducible P) (hinf : (zeroSet P).Infinite) : P ∣ f ↔ zeroSet P ⊆ zeroSet f :=
  ⟨zeroSet_subset_of_dvd, fun h =>
    hP.dvd_of_infinite_zeroSet_inter (by rwa [inter_eq_left.2 h])⟩

/-- The irreducible plane curves with infinitely many points that lie in the zero set of a nonzero
polynomial `f` have total degree at most `deg f`: if the polynomials `P i` in two variables are
irreducible, with infinite and pairwise distinct zero sets that lie in the zero set of `f`, then
their degrees sum to at most the degree of `f`. -/
theorem sum_totalDegree_le_of_zeroSet_subset {ι : Type*} {s : Finset ι}
    {P : ι → MvPolynomial (Fin 2) K} {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0)
    (hP : ∀ i ∈ s, Irreducible (P i)) (hinf : ∀ i ∈ s, (zeroSet (P i)).Infinite)
    (hinj : (s : Set ι).InjOn fun i => zeroSet (P i))
    (hsub : ∀ i ∈ s, zeroSet (P i) ⊆ zeroSet f) :
    ∑ i ∈ s, (P i).totalDegree ≤ f.totalDegree := by
  have hdvd : ∏ i ∈ s, P i ∣ f :=
    Finset.prod_primes_dvd_of_pairwise_not_dvd (fun i hi => (hP i hi).prime)
      (fun i hi j hj hij h => hij (hinj hi hj ((zeroSet_subset_of_dvd h).antisymm
        (zeroSet_subset_of_dvd ((hP i hi).dvd_symm (hP j hj) h)))))
      fun i hi => ((hP i hi).dvd_iff_zeroSet_subset (hinf i hi)).2 (hsub i hi)
  have hprod : (∏ i ∈ s, P i).totalDegree = ∑ i ∈ s, (P i).totalDegree := by
    rw [Finset.prod_eq_multiset_prod, Finset.sum_eq_multiset_sum,
      totalDegree_multiset_prod_of_ne_zero fun h0 => ?_, Multiset.map_map, Function.comp_def]
    obtain ⟨i, hi, hi0⟩ := Multiset.mem_map.1 h0
    exact (hP i hi).ne_zero hi0
  exact hprod ▸ totalDegree_le_of_dvd_of_isDomain hdvd hf

end MvPolynomial
