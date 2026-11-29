/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Product coefficients near the leading degree

For coefficientwise bounded series, an approximation by a single monomial through its degree
propagates to a product through the sum of the monomial degrees, with the same error bound.
This applies when reducing bounded series modulo a small element: the first nonzero homogeneous
pieces can be multiplied without controlling the higher-degree terms of the reductions.
-/

public section

open Finsupp

namespace MvPowerSeries

/-- If two series with coefficients of norm at most one agree with monomials up to error `ε`
through the respective monomial degrees, their product agrees with the product monomial through
its degree, up to the same error. -/
theorem norm_coeff_mul_sub_monomial_le {K σ : Type*} [SeminormedCommRing K] [IsUltrametricDist K]
    {f g : MvPowerSeries σ K} {a b d : σ →₀ ℕ} {u v : K} {ε : ℝ}
    (hf : ∀ t, ‖coeff t f‖ ≤ 1) (hg : ∀ t, ‖coeff t g‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hfa : ∀ t, t.degree ≤ a.degree → ‖coeff t f - coeff t (monomial a u)‖ ≤ ε)
    (hgb : ∀ t, t.degree ≤ b.degree → ‖coeff t g - coeff t (monomial b v)‖ ≤ ε)
    (hd : d.degree ≤ (a + b).degree) :
    ‖coeff d (f * g) - coeff d (monomial (a + b) (u * v))‖ ≤ ε := by
  classical
  rw [← monomial_mul_monomial, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  have hε := (norm_nonneg _).trans (hfa 0 (by simp))
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun (x, y) hxy ↦ ?_
  have hdeg := congrArg (fun t : σ →₀ ℕ ↦ t.degree) (Finset.mem_antidiagonal.mp hxy)
  simp only [map_add] at hdeg hd
  by_cases hx : x.degree ≤ a.degree
  · by_cases hy : y.degree ≤ b.degree
    · have hu' : ‖coeff x (monomial a u)‖ ≤ 1 := by
        rw [coeff_monomial]
        split_ifs <;> simp_all
      rw [show coeff x f * coeff y g - coeff x (monomial a u) * coeff y (monomial b v) =
          (coeff x f - coeff x (monomial a u)) * coeff y g +
            coeff x (monomial a u) * (coeff y g - coeff y (monomial b v)) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (hg _)) |>.trans
          (hfa _ hx)
      · exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hu') |>.trans
          (hgb _ hy)
    · have hx' : x.degree < a.degree := by omega
      have hxa : x ≠ a := fun h ↦ hx'.ne (congrArg Finsupp.degree h)
      simpa [coeff_monomial, hxa, Ne.symm hxa] using
        (norm_mul_le (coeff x f) (coeff y g)).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (by
            simpa [coeff_monomial, hxa, Ne.symm hxa] using hfa x hx))
  · have hy' : y.degree < b.degree := by omega
    have hyb : y ≠ b := fun h ↦ hy'.ne (congrArg Finsupp.degree h)
    simpa [coeff_monomial, hyb, Ne.symm hyb] using
      (norm_mul_le (coeff x f) (coeff y g)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (by
          simpa [coeff_monomial, hyb, Ne.symm hyb] using hgb y hy'.le))

/-- Approximate a product by the product of monomials when each factor is approximated through
its own monomial's degree. The conclusion includes the entire homogeneous piece at the sum of
the degrees, as well as all lower degrees. -/
theorem norm_coeff_prod_sub_monomial_le {K σ ι : Type*}
    [SeminormedCommRing K] [IsUltrametricDist K]
    (s : Finset ι) {f : ι → MvPowerSeries σ K} {a : ι → σ →₀ ℕ} {c : ι → K} {ε : ℝ}
    (hf : ∀ i ∈ s, ∀ t, ‖coeff t (f i)‖ ≤ 1) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) (hε : 0 ≤ ε)
    (h : ∀ i ∈ s, ∀ t, t.degree ≤ (a i).degree →
      ‖coeff t (f i) - coeff t (monomial (a i) (c i))‖ ≤ ε)
    {d : σ →₀ ℕ} (hd : d.degree ≤ (∑ i ∈ s, a i).degree) :
    ‖coeff d (∏ i ∈ s, f i) - coeff d (monomial (∑ i ∈ s, a i) (∏ i ∈ s, c i))‖ ≤ ε := by
  classical
  have bounded (S : Finset ι) (hS : S.Nonempty) (hS' : ∀ i ∈ S, ∀ t, ‖coeff t (f i)‖ ≤ 1)
      (t : σ →₀ ℕ) : ‖coeff t (∏ i ∈ S, f i)‖ ≤ 1 := by
    induction hS using Finset.Nonempty.cons_induction generalizing t with
    | singleton i => simpa using hS' i (Finset.mem_singleton_self i) t
    | cons i S hi _ ih =>
      rw [Finset.prod_cons]
      simpa only [one_mul] using norm_coeff_mul_le_mul (hS' i (Finset.mem_cons_self ..))
        (fun u ↦ ih (fun j hj ↦ hS' j (Finset.mem_cons_of_mem hj)) u) t
  induction s using Finset.induction_on generalizing d with
  | empty => simpa using hε
  | @insert i s hi ih =>
    obtain rfl | hne := s.eq_empty_or_nonempty
    · simpa using h i (Finset.mem_singleton_self i) d (by simpa using hd)
    rw [Finset.sum_insert hi] at hd
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact norm_coeff_mul_sub_monomial_le (hf i (Finset.mem_insert_self ..))
      (bounded s hne (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
      (hc i (Finset.mem_insert_self ..)) (h i (Finset.mem_insert_self ..))
      (fun t ht ↦ ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) ht) hd

end MvPowerSeries
