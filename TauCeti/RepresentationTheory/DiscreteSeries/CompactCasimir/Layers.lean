/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Detection.Spectrum
public import TauCeti.RepresentationTheory.DiscreteSeries.CompactCasimir.FirstLayer

/-!
# Successive-layer compact Casimir bounds for a large-gap lowest type

The first-layer root-shift estimate supplies the input to the tensor
transfer theorem in every positive degree of the block filtration.
-/

public section

namespace TauCeti

open Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H}
  {σ : n → ℤˣ} {l : n → ℤ} {gap s : ℕ} {x y : H} {θ : ℝ}

/-- In the positive-degree orthogonal layer of a large-gap lowest type, a compact Casimir
eigenvalue is at least the lowest-type scalar plus twice the degree. The full-Casimir
lower bound only needs to hold at nonzero highest vectors of the first orthogonal layer. -/
theorem DiscreteSeries.HasGap.le_glBlockCasimir_eigenvalue_of_mem_orthogonal_layer
    (hg : DiscreteSeries.HasGap gap σ l) (hgap : 500 * Fintype.card n ^ 3 ≤ gap)
    (hx : IsKHighest ρ (fun i ↦ decide (σ i = 1)) l (fun i ↦ (lowestKType σ l i : ℂ)) x)
    (hρ : IsSignatureAdjointOn ρ (fun i ↦ decide (σ i = 1)) (fun _ _ ↦ True))
    (hat : ∀ (μ : n → ℂ) (z : H), z ∈ glBlockFiltration ρ (fun i ↦ decide (σ i = 1)) x 1 ⊓
        (glBlockSpan ρ (fun i ↦ decide (σ i = 1)) x)ᗮ → z ≠ 0 →
      IsKHighest ρ (fun i ↦ decide (σ i = 1)) l μ z →
        IsSignatureAdjointWithCasimirLowerBoundAt ρ (fun i ↦ decide (σ i = 1)) l z)
    (hy : y ∈ glBlockFiltration ρ (fun i ↦ decide (σ i = 1)) x (s + 1) ⊓
      (glBlockFiltration ρ (fun i ↦ decide (σ i = 1)) x s)ᗮ)
    (hy0 : y ≠ 0) (hyc : glBlockCasimir ρ (fun i ↦ decide (σ i = 1)) y = (θ : ℂ) • y) :
    (glBlockCasimirEigenvalue (R := ℤ) l (fun i ↦ decide (σ i = 1)) (lowestKType σ l) : ℝ) +
      2 * ((s : ℝ) + 1) ≤ θ := by
  let ε : n → Bool := fun i ↦ decide (σ i = 1)
  let C : ℝ := (glBlockCasimirEigenvalue (R := ℤ) l ε (lowestKType σ l) : ℝ)
  have hl (a b : n) (_ : ε a = ε b) (h : l a = l b) : a = b := hg.injective h
  have hρK := hρ.mono (r' := fun a b ↦ ε a = ε b) (fun _ _ _ ↦ trivial)
  let _ := hx.finite_glBlockSpan hl hρK
  have hCcast : glBlockCasimirEigenvalue l ε (fun i ↦ (lowestKType σ l i : ℂ)) = (C : ℂ) := by
    dsimp only [C]
    rw [Complex.ofReal_intCast]
    simp only [glBlockCasimirEigenvalue_def, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_id]
  have hC : glBlockCasimir ρ ε x = (C : ℂ) • x := by
    rw [hx.glBlockCasimir_apply hl, hCcast]
  refine le_glBlockCasimir_eigenvalue_of_mem_orthogonal_layer_of_first hρ hC ?_ hy hy0 hyc
  intro u c hu hu0 huc
  have h := hg.le_glBlockCasimir_eigenvalue_of_mem_first_orthogonal_layer hgap hx hρK hat hu hu0 huc
  push_cast at h
  change C + (4 * (Fintype.card n : ℝ) + 2) ≤ c at h
  linarith only [h]

end TauCeti
