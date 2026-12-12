/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.CasimirBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.Int.Units

/-!
# Compact Casimir growth under a noncompact root shift

The full-Casimir inequality forces the root to point in the increasing direction.
The large gap between opposite signs then gives the compact eigenvalue increment.
-/

public section

namespace TauCeti

open Matrix Finset Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H}

private theorem on_root_shift_sum (a b : n) (hne : a ≠ b) (u : n → ℤ) :
    ∑ i : n, ((Pi.single a 1 - Pi.single b 1 : n → ℤ) i) *
        (((Pi.single a 1 - Pi.single b 1 : n → ℤ) i) + u i) =
      2 + u a - u b := by
  classical
  calc
    _ = ∑ i : n, ((if i = a then 1 + u a else 0) + (if i = b then 1 - u b else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hia : i = a
      · subst i
        simp [hne]
      by_cases hib : i = b
      · subst i
        simp [hia]
        ring
      simp [hia, hib]
    _ = _ := by rw [sum_add_distrib]; simp; ring

private theorem nonneg_root_shift_of_gap {N d : ℤ}
    (hN : 1 ≤ N) (hgap : 1000 * N ^ 3 ≤ |d|) (hquad : 0 ≤ N ^ 3 + (2 + d)) :
    0 ≤ d := by
  have hcub : N ≤ N ^ 3 := le_self_pow₀ hN (by decide)
  by_contra! hneg
  rw [abs_of_neg hneg] at hgap
  linarith only [hquad, hgap, hcub, hN]

private theorem glBlockCasimirEigenvalue_root_sub (l : n → ℤ) (e : n → Bool)
    (Λ : n → ℤ) (a b : n) (hne : a ≠ b) :
    let μ : n → ℤ := Pi.single a 1 - Pi.single b 1
    let r := twoRhoOn l (fun i j ↦ e i = e j)
    glBlockCasimirEigenvalue l e (Λ + μ) - glBlockCasimirEigenvalue l e Λ =
      2 + (2 * Λ a + r a) - (2 * Λ b + r b) := by
  intro μ r
  simp only [glBlockCasimirEigenvalue_def, Pi.add_apply, ← sum_sub_distrib]
  convert on_root_shift_sum a b hne (fun i ↦ 2 * Λ i + r i) using 1
  refine sum_congr rfl fun i _ ↦ ?_
  -- The local names μ and r denote the root coordinate and signed root count.
  change (Λ i + μ i) * (Λ i + μ i + r i) - Λ i * (Λ i + r i) =
    μ i * (μ i + (2 * Λ i + r i))
  ring

/-- The compact Casimir grows by at least `4 * card n + 2` at a nonzero highest vector
whose weight is the lowest type shifted by one noncompact matrix-unit root. -/
theorem DiscreteSeries.HasGap.le_glBlockCasimirEigenvalue_add_root
    {σ : n → ℤˣ} {l : n → ℤ} {gap : ℕ} (hg : DiscreteSeries.HasGap gap σ l)
    (hgap : 500 * Fintype.card n ^ 3 ≤ gap)
    {a b : n} (hab : σ a ≠ σ b) {z : H}
    (hbound : IsSignatureAdjointWithCasimirLowerBoundAt ρ
      (fun i ↦ decide (σ i = 1)) l z)
    (hz : IsKHighest ρ (fun i ↦ decide (σ i = 1)) l
      (fun i ↦ ((lowestKType σ l i + (Pi.single a 1 - Pi.single b 1 : n → ℤ) i : ℤ) : ℂ)) z)
    (hne : z ≠ 0) :
    glBlockCasimirEigenvalue l (fun i ↦ decide (σ i = 1)) (lowestKType σ l) +
        (4 * Fintype.card n + 2 : ℤ) ≤
      glBlockCasimirEigenvalue l (fun i ↦ decide (σ i = 1))
        (lowestKType σ l + (Pi.single a 1 - Pi.single b 1 : n → ℤ)) := by
  let e : n → Bool := fun i ↦ decide (σ i = 1)
  let Λ := lowestKType σ l
  let μ : n → ℤ := Pi.single a 1 - Pi.single b 1
  let r : n → ℤ := twoRhoOn l (fun i j ↦ e i = e j)
  let R : n → ℤ := twoRhoOn l (fun _ _ ↦ True)
  let N : ℤ := Fintype.card n
  have hab' : a ≠ b := ne_of_apply_ne σ hab
  have hΛ (i : n) : 2 * Λ i = l i + R i - 2 * r i := by
    rw [show r = _ from twoRhoOn_congr l (fun i j ↦ Int.decide_units_eq_one_eq_iff (σ i) (σ j))]
    exact hg.two_mul_lowestKType i
  -- The full-Casimir inequality and the absolute gap fix the direction of the root.
  have hq : 0 ≤ ∑ i : n, (N ^ 2 + μ i * (μ i + l i)) :=
    hg.sum_card_sq_add_mul_nonneg hbound hz hne
  rw [sum_add_distrib, on_root_shift_sum a b hab' l, sum_const, card_univ, nsmul_eq_mul] at hq
  have hquad : 0 ≤ N ^ 3 + (2 + (l a - l b)) := by
    dsimp only [N]
    convert hq using 1
    ring
  have hn : 1 ≤ N := by
    have hcard := Fintype.card_pos_iff.mpr (show Nonempty n from ⟨a⟩)
    dsimp only [N]
    exact_mod_cast Nat.succ_le_of_lt hcard
  have hcub : N ≤ N ^ 3 := le_self_pow₀ hn (by decide)
  have hlarge : 1000 * N ^ 3 ≤ |l a - l b| := by
    have hgap' : 500 * (Fintype.card n : ℤ) ^ 3 ≤ (gap : ℤ) := by exact_mod_cast hgap
    linarith only [hg.gap_le a b hab, hgap']
  rw [abs_of_nonneg (nonneg_root_shift_of_gap hn hlarge hquad)] at hlarge
  -- Expand the compact eigenvalue difference. The two rho sums cost at most four times the size.
  have hdiff : glBlockCasimirEigenvalue l e (Λ + μ) - glBlockCasimirEigenvalue l e Λ =
      2 + (2 * Λ a + r a) - (2 * Λ b + r b) :=
    glBlockCasimirEigenvalue_root_sub l e Λ a b hab'
  have hRa : -N ≤ R a := (abs_le.mp (abs_twoRhoOn_le l (fun _ _ ↦ True) a)).1
  have hRb : R b ≤ N := (abs_le.mp (abs_twoRhoOn_le l (fun _ _ ↦ True) b)).2
  have hra : r a ≤ N := (abs_le.mp (abs_twoRhoOn_le l (fun i j ↦ e i = e j) a)).2
  have hrb : -N ≤ r b := (abs_le.mp (abs_twoRhoOn_le l (fun i j ↦ e i = e j) b)).1
  -- Introduce the local names for the signature, weights and matrix cardinality.
  change glBlockCasimirEigenvalue l e Λ + (4 * N + 2) ≤ glBlockCasimirEigenvalue l e (Λ + μ)
  linarith only [hdiff, hΛ a, hΛ b, hRa, hRb, hra, hrb, hlarge, hcub, hn]

end TauCeti
