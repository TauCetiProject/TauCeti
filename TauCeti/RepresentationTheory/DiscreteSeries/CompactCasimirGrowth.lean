/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration
public import TauCeti.RepresentationTheory.DiscreteSeries.CasimirBound
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact Casimir bounds for a block filtration

The first-layer weight estimate uses the full-Casimir inequality at a shifted highest vector.
The orthogonality result uses compact adjointness to project an ambient eigenvector to a layer,
where a bound on eigenvalues suffices. These statements isolate the estimate on each successive
orthogonal layer from the passage back to the ambient representation.
-/

public section

namespace TauCeti

open Matrix Finset Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool}

private theorem compact_casimir_inner_eq
    (h : IsSignatureAdjointOn ρ ε (fun i j ↦ ε i = ε j)) (u v : H) :
    ⟪glBlockCasimir ρ ε u, v⟫_ℂ = ⟪u, glBlockCasimir ρ ε v⟫_ℂ := by
  simp only [glBlockCasimir_def, glRelationCasimir_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : ε i = ε j := (Finset.mem_filter.mp hj).2
  rw [h.inner_eq hij, h.inner_eq hij.symm, ite_eq_left hij, ite_eq_left hij.symm, one_mul, one_mul]

private theorem block_casimir_mem_step {x b : H} {s : ℕ}
    (hb : b ∈ glBlockFiltration ρ ε x s) :
    glBlockCasimir ρ ε b ∈ glBlockFiltration ρ ε x s := by
  rw [glBlockCasimir_def, glRelationCasimir_apply]
  refine sum_mem fun i _ ↦ sum_mem fun j hj ↦ ?_
  have hij : ε i = ε j := (Finset.mem_filter.mp hj).2
  exact map_single_mem_glBlockFiltration hij (map_single_mem_glBlockFiltration hij.symm hb)

private theorem eigenvector_in_layer {x a : H} {s : ℕ} {θ : ℝ}
    (h : IsSignatureAdjointOn ρ ε (fun i j ↦ ε i = ε j))
    (hcomplete : (glBlockFiltration ρ ε x (s + 1)).HasOrthogonalProjection)
    (ha : glBlockCasimir ρ ε a = (θ : ℂ) • a)
    (hperp : a ∈ (glBlockFiltration ρ ε x s)ᗮ)
    (hhit : a ∉ (glBlockFiltration ρ ε x (s + 1))ᗮ) :
    ∃ b ∈ glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ,
      b ≠ 0 ∧ glBlockCasimir ρ ε b = (θ : ℂ) • b := by
  let M := glBlockFiltration ρ ε x (s + 1)
  let : M.HasOrthogonalProjection := hcomplete
  obtain ⟨b, hb, c, hc, hab⟩ := M.exists_add_mem_mem_orthogonal a
  have hcperp : c ∈ (glBlockFiltration ρ ε x s)ᗮ :=
    orthogonal_le (glBlockFiltration_mono ρ ε x (Nat.le_succ s)) hc
  have hbperp : b ∈ (glBlockFiltration ρ ε x s)ᗮ := by
    rw [hab, add_mem_cancel_right hcperp] at hperp
    exact hperp
  have hbne : b ≠ 0 := by
    intro hzero
    apply hhit
    simpa only [hab, hzero, zero_add] using hc
  have hcA : glBlockCasimir ρ ε c ∈ Mᗮ := by
    intro y hy
    rw [← compact_casimir_inner_eq h]
    exact hc _ (block_casimir_mem_step hy)
  have hmem : glBlockCasimir ρ ε b - (θ : ℂ) • b ∈ M :=
    sub_mem (block_casimir_mem_step hb) (smul_mem M _ hb)
  have hsub : glBlockCasimir ρ ε b - (θ : ℂ) • b =
      (θ : ℂ) • c - glBlockCasimir ρ ε c := by
    rw [hab, map_add, smul_add] at ha
    calc
      _ = (glBlockCasimir ρ ε b + glBlockCasimir ρ ε c) -
          (θ : ℂ) • b - glBlockCasimir ρ ε c := by abel
      _ = _ := by rw [ha]; abel
  have hsubperp : glBlockCasimir ρ ε b - (θ : ℂ) • b ∈ Mᗮ := by
    rw [hsub]
    exact sub_mem (smul_mem _ _ hc) hcA
  exact ⟨b, ⟨hb, hbperp⟩, hbne, sub_eq_zero.mp
    (inner_self_eq_zero.mp (hsubperp _ hmem))⟩

/-- A compact Casimir spectral bound on each successive orthogonal layer propagates
orthogonality of ambient eigenvectors below the next threshold. -/
theorem mem_orthogonal_glBlockFiltration_of_layer_bound {x a : H} {C θ : ℝ} {s : ℕ}
    (h : IsSignatureAdjointOn ρ ε (fun i j ↦ ε i = ε j))
    (hcomplete : ∀ j, (glBlockFiltration ρ ε x j).HasOrthogonalProjection)
    (hlayer : ∀ (j : ℕ) (b : H),
      b ∈ glBlockFiltration ρ ε x (j + 1) ⊓ (glBlockFiltration ρ ε x j)ᗮ →
      b ≠ 0 → glBlockCasimir ρ ε b = (θ : ℂ) • b → C + 2 * ((j : ℝ) + 1) ≤ θ)
    (ha : glBlockCasimir ρ ε a = (θ : ℂ) • a) (hθ : θ < C + 2 * ((s : ℝ) + 1))
    (hperp : a ∈ (glBlockFiltration ρ ε x s)ᗮ) (t : ℕ) :
    a ∈ (glBlockFiltration ρ ε x t)ᗮ := by
  induction t with
  | zero => exact orthogonal_le (glBlockFiltration_mono ρ ε x (Nat.zero_le s)) hperp
  | succ j ih =>
    by_cases hj : j + 1 ≤ s
    · exact orthogonal_le (glBlockFiltration_mono ρ ε x hj) hperp
    by_contra hhit
    obtain ⟨b, hb, hne, heig⟩ := eigenvector_in_layer h (hcomplete (j + 1)) ha ih hhit
    have hsj : s ≤ j := by omega
    have hsj' : (s : ℝ) ≤ j := by exact_mod_cast hsj
    linarith only [hlayer j b hb hne heig, hθ, hsj']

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

/-- The compact Casimir grows by at least `4 * card n + 2` at a nonzero highest vector
whose weight is the lowest type shifted by one noncompact matrix-unit root. -/
theorem DiscreteSeries.HasGap.le_compactCasimir_root_shift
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
  have Hσ : ∀ i j, e i = e j ↔ σ i = σ j := fun i j ↦ by
    rcases Int.units_eq_one_or (σ i) with hi | hi <;>
      rcases Int.units_eq_one_or (σ j) with hj | hj <;> simp [e, hi, hj]
  have hr (i : n) : r i = twoRhoOn l (fun i j ↦ σ i = σ j) i := by
    simp only [r, twoRhoOn_def, Hσ]
  have hΛ (i : n) : 2 * Λ i = l i + R i - 2 * r i := by
    rw [hr i]
    exact hg.two_mul_lowestKType i
  have hq : 0 ≤ ∑ i : n, (N ^ 2 + μ i * (μ i + l i)) :=
    hg.sum_card_sq_add_mul_nonneg hbound hz hne
  rw [sum_add_distrib, on_root_shift_sum a b hab' l, sum_const, card_univ, nsmul_eq_mul] at hq
  change 0 ≤ N * N ^ 2 + (2 + l a - l b) at hq
  have hn : 1 ≤ N := by
    have hcard := Fintype.card_pos_iff.mpr (show Nonempty n from ⟨a⟩)
    change 1 ≤ (Fintype.card n : ℤ)
    exact_mod_cast Nat.succ_le_of_lt hcard
  have hcub : N ≤ N ^ 3 := le_self_pow₀ hn (by decide)
  have hlarge : 1000 * N ^ 3 ≤ |l a - l b| := by
    have hgap' : 500 * N ^ 3 ≤ (gap : ℤ) := by
      change (500 : ℤ) * (Fintype.card n : ℤ) ^ 3 ≤ (gap : ℤ)
      exact_mod_cast hgap
    linarith only [hg.gap_le a b hab, hgap']
  have hq' : 0 ≤ N ^ 3 + (2 + l a - l b) := by
    convert hq using 1
    ring
  have horient : 0 ≤ l a - l b := by
    by_contra! hneg
    rw [abs_of_neg hneg] at hlarge
    linarith only [hq', hlarge, hcub, hn]
  rw [abs_of_nonneg horient] at hlarge
  have hdiff : glBlockCasimirEigenvalue l e (Λ + μ) - glBlockCasimirEigenvalue l e Λ =
      2 + (2 * Λ a + r a) - (2 * Λ b + r b) := by
    simp only [glBlockCasimirEigenvalue_def, Pi.add_apply, ← sum_sub_distrib]
    convert on_root_shift_sum a b hab' (fun i ↦ 2 * Λ i + r i) using 1
    refine sum_congr rfl fun i _ ↦ ?_
    change (Λ i + μ i) * (Λ i + μ i + r i) - Λ i * (Λ i + r i) =
      μ i * (μ i + (2 * Λ i + r i))
    ring
  have hRa := (abs_le.mp (abs_twoRhoOn_le l (fun _ _ ↦ True) a)).1
  have hRb := (abs_le.mp (abs_twoRhoOn_le l (fun _ _ ↦ True) b)).2
  have hra := (abs_le.mp (abs_twoRhoOn_le l (fun i j ↦ e i = e j) a)).2
  have hrb := (abs_le.mp (abs_twoRhoOn_le l (fun i j ↦ e i = e j) b)).1
  change -N ≤ R a at hRa
  change R b ≤ N at hRb
  change r a ≤ N at hra
  change -N ≤ r b at hrb
  change glBlockCasimirEigenvalue l e Λ + (4 * N + 2) ≤ glBlockCasimirEigenvalue l e (Λ + μ)
  linarith only [hdiff, hΛ a, hΛ b, hRa, hRb, hra, hrb, hlarge, hcub, hn]

end TauCeti
