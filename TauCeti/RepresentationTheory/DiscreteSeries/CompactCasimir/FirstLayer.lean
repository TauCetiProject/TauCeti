/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Highest
public import TauCeti.RepresentationTheory.DiscreteSeries.CompactCasimir.Growth

/-!
# The first orthogonal layer has a compact Casimir gap

A highest vector at the same eigenvalue as a first-layer eigenvector has a noncompact root
shift of the initial weight. The lowest-type root-shift bound then controls that eigenvalue.
-/

public section

namespace TauCeti

open Matrix Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H}
  {σ : n → ℤˣ} {l : n → ℤ} {gap : ℕ} {x y : H} {θ : ℝ}

private abbrev signature (σ : n → ℤˣ) : n → Bool := fun i ↦ decide (σ i = 1)

/-- Every compact Casimir eigenvalue in the first orthogonal layer of a large-gap lowest
type is at least the lowest-type eigenvalue plus `4 * card n + 2`. The full-Casimir lower bound
is required only at the nonzero highest vectors of the first orthogonal layer. -/
theorem DiscreteSeries.HasGap.le_glBlockCasimir_eigenvalue_of_mem_first_orthogonal_layer
    (hg : DiscreteSeries.HasGap gap σ l) (hgap : 500 * Fintype.card n ^ 3 ≤ gap)
    (hx : IsKHighest ρ (fun i ↦ decide (σ i = 1)) l (fun i ↦ (lowestKType σ l i : ℂ)) x)
    (hρ : IsSignatureAdjointOn ρ (fun i ↦ decide (σ i = 1))
      (fun a b ↦ decide (σ a = 1) = decide (σ b = 1)))
    (hat : ∀ (μ : n → ℂ) (z : H), z ∈ glBlockFiltration ρ (fun i ↦ decide (σ i = 1)) x 1 ⊓
        (glBlockSpan ρ (fun i ↦ decide (σ i = 1)) x)ᗮ → z ≠ 0 →
      IsKHighest ρ (fun i ↦ decide (σ i = 1)) l μ z →
        IsSignatureAdjointWithCasimirLowerBoundAt ρ (fun i ↦ decide (σ i = 1)) l z)
    (hy : y ∈ glBlockFiltration ρ (fun i ↦ decide (σ i = 1)) x 1 ⊓
      (glBlockSpan ρ (fun i ↦ decide (σ i = 1)) x)ᗮ)
    (hy0 : y ≠ 0) (hyc : glBlockCasimir ρ (fun i ↦ decide (σ i = 1)) y = (θ : ℂ) • y) :
    (glBlockCasimirEigenvalue (R := ℤ) l (fun i ↦ decide (σ i = 1)) (lowestKType σ l) : ℝ) +
      (4 * Fintype.card n + 2 : ℤ) ≤ θ := by
  let ε := signature σ
  have hl (a b : n) (_ : ε a = ε b) (h : l a = l b) : a = b := hg.injective h
  have hym : y ∈ glBlockFiltration ρ ε x (0 + 1) ⊓ (glBlockFiltration ρ ε x 0)ᗮ := by
    simpa only [glBlockFiltration_zero] using hy
  obtain ⟨μ, z, hz, hz0, hzh, hzc⟩ :=
    hx.exists_isKHighest_mem_orthogonal_layer_of_glBlockCasimir_eq_smul hl hρ hym hy0 hyc
  have hzm : z ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ := by
    simpa only [glBlockFiltration_zero] using hz
  obtain ⟨a, b, hab, rfl⟩ :=
    hx.exists_noncompact_root_shift_of_mem_glBlockFiltration_one hl hρ hzh hz0 hzm
  let w : n → ℤ := lowestKType σ l + (Pi.single a 1 - Pi.single b 1)
  have hw : IsKHighest ρ ε l (fun i ↦ (w i : ℂ)) z := by
    convert hzh using 1
    ext i
    simp [w, Pi.single_apply]
  have hs : σ a ≠ σ b := fun h ↦ hab ((decide_intUnit_eq_one_eq_iff _ _).mpr h)
  have hbound := hg.le_glBlockCasimirEigenvalue_add_root hgap hs (hat _ z hzm hz0 hw) hw hz0
  have hcast : glBlockCasimirEigenvalue l ε (fun i ↦ (w i : ℂ)) =
      (glBlockCasimirEigenvalue (R := ℤ) l ε w : ℂ) := by
    simp only [glBlockCasimirEigenvalue_def, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_id]
  have heq := hw.glBlockCasimir_apply hl
  rw [hcast, hzc] at heq
  have htheta : θ = (glBlockCasimirEigenvalue (R := ℤ) l ε w : ℝ) := by
    have hc : (θ : ℂ) = (glBlockCasimirEigenvalue (R := ℤ) l ε w : ℂ) :=
      smul_left_injective ℂ hz0 heq
    simpa using congrArg Complex.re hc
  rw [htheta]
  exact_mod_cast hbound

end TauCeti
