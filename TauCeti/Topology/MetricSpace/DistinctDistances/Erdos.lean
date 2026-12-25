/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.DistinctDistances
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős's elementary distinct distances bound in the plane

This file proves Erdős's 1946 lower bound on the number of distinct distances determined by a
finite point set in the Euclidean plane (`EuclideanSpace ℝ (Fin 2)` and `ℂ`):

* `EuclideanSpace.card_inter_sphere_le_two`: two circles in `EuclideanSpace ℝ (Fin 2)` with
  distinct centers `p ≠ q` contain at most two points of any finite set `S`.
* `Finset.card_sub_two_le_two_mul_sq_card_distinctDistances`: for every finite set
  `P : Finset (EuclideanSpace ℝ (Fin 2))`, `P.card - 2 ≤ 2 * P.distinctDistances.card ^ 2`.
* `Finset.card_sub_two_le_two_mul_sq_card_distinctDistances_complex`: the same bound for every
  finite set `P : Finset ℂ`.

## References

* P. Erdős, *On sets of distances of n points*, Amer. Math. Monthly 53 (1946), 248–250.
-/

public section

open Finset

namespace EuclideanSpace

private theorem dist_sq_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private theorem two_mul_dot_eq {p q x : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (h1 : dist x p = r₁) (h2 : dist x q = r₂) :
    2 * ((q 0 - p 0) * (x 0 - p 0) + (q 1 - p 1) * (x 1 - p 1)) =
      (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + r₁ ^ 2 - r₂ ^ 2 := by
  have h1sq : (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_fin_two, h1]
  have h2sq : (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_fin_two, h2]
  linarith

private theorem sq_cross_eq {p q x y : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hx1 : dist x p = r₁) (hx2 : dist x q = r₂) (hy1 : dist y p = r₁) (hy2 : dist y q = r₂) :
    (-(q 1 - p 1) * (x 0 - p 0) + (q 0 - p 0) * (x 1 - p 1)) ^ 2 =
      (-(q 1 - p 1) * (y 0 - p 0) + (q 0 - p 0) * (y 1 - p 1)) ^ 2 := by
  have hdotx := two_mul_dot_eq hx1 hx2
  have hdoty := two_mul_dot_eq hy1 hy2
  have hdot : (q 0 - p 0) * (x 0 - p 0) + (q 1 - p 1) * (x 1 - p 1) =
      (q 0 - p 0) * (y 0 - p 0) + (q 1 - p 1) * (y 1 - p 1) := by linarith
  have hxsq : (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_fin_two, hx1]
  have hysq : (y 0 - p 0) ^ 2 + (y 1 - p 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_fin_two, hy1]
  have hbrah_x :
      ((q 0 - p 0) * (x 0 - p 0) + (q 1 - p 1) * (x 1 - p 1)) ^ 2 +
        (-(q 1 - p 1) * (x 0 - p 0) + (q 0 - p 0) * (x 1 - p 1)) ^ 2 =
      ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) := by ring
  have hbrah_y :
      ((q 0 - p 0) * (y 0 - p 0) + (q 1 - p 1) * (y 1 - p 1)) ^ 2 +
        (-(q 1 - p 1) * (y 0 - p 0) + (q 0 - p 0) * (y 1 - p 1)) ^ 2 =
      ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * ((y 0 - p 0) ^ 2 + (y 1 - p 1) ^ 2) := by ring
  rw [hxsq] at hbrah_x
  rw [hysq, ← hdot] at hbrah_y
  linarith

private theorem eq_of_dist_eq_of_cross_eq {p q x y : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hpq : p ≠ q) (hx1 : dist x p = r₁) (hx2 : dist x q = r₂)
    (hy1 : dist y p = r₁) (hy2 : dist y q = r₂)
    (hcross : -(q 1 - p 1) * (x 0 - p 0) + (q 0 - p 0) * (x 1 - p 1) =
      -(q 1 - p 1) * (y 0 - p 0) + (q 0 - p 0) * (y 1 - p 1)) : x = y := by
  have hdotx := two_mul_dot_eq hx1 hx2
  have hdoty := two_mul_dot_eq hy1 hy2
  have hdot : (q 0 - p 0) * (x 0 - y 0) + (q 1 - p 1) * (x 1 - y 1) = 0 := by linarith
  have hcr : -(q 1 - p 1) * (x 0 - y 0) + (q 0 - p 0) * (x 1 - y 1) = 0 := by linarith
  have hnorm : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := by
    rw [← dist_sq_fin_two]
    exact pow_ne_zero 2 (dist_ne_zero.mpr hpq.symm)
  have h0 : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (x 0 - y 0) = 0 := by
    calc ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (x 0 - y 0)
        = (q 0 - p 0) * ((q 0 - p 0) * (x 0 - y 0) + (q 1 - p 1) * (x 1 - y 1)) -
            (q 1 - p 1) * (-(q 1 - p 1) * (x 0 - y 0) + (q 0 - p 0) * (x 1 - y 1)) := by ring
      _ = 0 := by rw [hdot, hcr]; ring
  have h1 : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (x 1 - y 1) = 0 := by
    calc ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (x 1 - y 1)
        = (q 1 - p 1) * ((q 0 - p 0) * (x 0 - y 0) + (q 1 - p 1) * (x 1 - y 1)) +
            (q 0 - p 0) * (-(q 1 - p 1) * (x 0 - y 0) + (q 0 - p 0) * (x 1 - y 1)) := by ring
      _ = 0 := by rw [hdot, hcr]; ring
  have hx0 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hnorm)
  have hx1' : x 1 = y 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hnorm)
  ext i
  fin_cases i
  · exact hx0
  · exact hx1'

/-- Two circles in the Euclidean plane with distinct centers contain at most two points of any
finite set. -/
theorem card_inter_sphere_le_two {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (r₁ r₂ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (S.filter fun x ↦ dist x p = r₁ ∧ dist x q = r₂).card ≤ 2 := by
  classical
  set T := S.filter fun x ↦ dist x p = r₁ ∧ dist x q = r₂
  rcases T.eq_empty_or_nonempty with hT | ⟨x₀, hx₀⟩
  · simp [hT]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ -(q 1 - p 1) * (x 0 - p 0) + (q 0 - p 0) * (x 1 - p 1)
  have hx₀' := (mem_filter.mp hx₀).2
  have hcard : T.card ≤ ({f x₀, -f x₀} : Finset ℝ).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro x hx
      have hx' := (mem_filter.mp hx).2
      have hsq : f x ^ 2 = f x₀ ^ 2 := sq_cross_eq hx'.1 hx'.2 hx₀'.1 hx₀'.2
      simpa [mem_insert, mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      exact eq_of_dist_eq_of_cross_eq hpq hx'.1 hx'.2 hy'.1 hy'.2 hxy
  exact hcard.trans card_le_two

end EuclideanSpace

namespace Finset

/-- **Erdős's distinct distances bound** in the Euclidean plane: every finite set `P` of points in
`EuclideanSpace ℝ (Fin 2)` satisfies `P.card - 2 ≤ 2 * P.distinctDistances.card ^ 2`. -/
theorem card_sub_two_le_two_mul_sq_card_distinctDistances
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    P.card - 2 ≤ 2 * P.distinctDistances.card ^ 2 := by
  classical
  rcases le_or_gt P.card 1 with hle | hlt
  · omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hlt
  set Q := (P.erase p).erase q
  have hQcard : Q.card = P.card - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq⟩), card_erase_of_mem hp]
    omega
  rw [← hQcard]
  have hmaps : ∀ x ∈ Q, (dist x p, dist x q) ∈ P.distinctDistances ×ˢ P.distinctDistances := by
    intro x hx
    have hxq : x ≠ q := (mem_erase.mp hx).1
    have hxp : x ≠ p := (mem_erase.mp (mem_erase.mp hx).2).1
    have hxP : x ∈ P := mem_of_mem_erase (mem_erase.mp hx).2
    exact mem_product.mpr ⟨dist_mem_distinctDistances hxP hp hxp,
      dist_mem_distinctDistances hxP hq hxq⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  calc
    ∑ d ∈ P.distinctDistances ×ˢ P.distinctDistances,
        (Q.filter fun x ↦ (dist x p, dist x q) = d).card
      ≤ ∑ _d ∈ P.distinctDistances ×ˢ P.distinctDistances, 2 := by
        refine sum_le_sum fun d _ ↦ ?_
        have hfilt : (Q.filter fun x ↦ (dist x p, dist x q) = d) =
            (Q.filter fun x ↦ dist x p = d.fst ∧ dist x q = d.snd) := by
          ext x
          simp [Prod.ext_iff]
        rw [hfilt]
        exact EuclideanSpace.card_inter_sphere_le_two hpq d.fst d.snd Q
    _ = 2 * P.distinctDistances.card ^ 2 := by
        rw [sum_const, card_product, smul_eq_mul, sq]
        ring

private theorem isometry_complexToPlane :
    Isometry (fun z : ℂ ↦ (!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2))) := by
  rw [isometry_iff_dist_eq]
  intro z w
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [Real.dist_eq, sq]

/-- **Erdős's distinct distances bound** in `ℂ`: every finite set `P : Finset ℂ` satisfies
`P.card - 2 ≤ 2 * P.distinctDistances.card ^ 2`. -/
theorem card_sub_two_le_two_mul_sq_card_distinctDistances_complex (P : Finset ℂ) :
    P.card - 2 ≤ 2 * P.distinctDistances.card ^ 2 := by
  classical
  let e : ℂ → EuclideanSpace ℝ (Fin 2) := fun z ↦ !₂[z.re, z.im]
  have he : Isometry e := isometry_complexToPlane
  have hcard : (P.image e).card = P.card := card_image_of_injective P he.injective
  have hdist : (P.image e).distinctDistances = P.distinctDistances := he.distinctDistances_image P
  simpa only [hcard, hdist] using card_sub_two_le_two_mul_sq_card_distinctDistances (P.image e)

/-! ### Sharpness check -/

-- Distinctness `p ≠ q` is necessary in `card_inter_sphere_le_two`: when `p = q = 0` and
-- `r₁ = r₂ = 1`, three distinct points on the unit circle satisfy both distance conditions.
example :
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
    let c : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
    (({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))).filter
      fun x ↦ dist x p = 1 ∧ dist x p = 1).card = 3 := by
  classical
  intro p a b c
  have hab : a ≠ b := by
    intro h
    have : a 0 = b 0 := congrArg (fun v ↦ v 0) h
    norm_num [a, b] at this
  have hac : a ≠ c := by
    intro h
    have : a 0 = c 0 := congrArg (fun v ↦ v 0) h
    norm_num [a, c] at this
  have hbc : b ≠ c := by
    intro h
    have : b 0 = c 0 := congrArg (fun v ↦ v 0) h
    norm_num [b, c] at this
  have hda : dist a p = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    norm_num [a, p]
  have hdb : dist b p = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    norm_num [b, p]
  have hdc : dist c p = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    norm_num [c, p]
  have hfilt : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))).filter
      (fun x ↦ dist x p = 1 ∧ dist x p = 1) = {a, b, c} := by
    rw [filter_eq_self]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  rw [hfilt, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [hbc]
  · simp [hab, hac]

end Finset
