/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic

/-!
# Wedge powers on standard pairs followed by further vectors

Let `ω` be a real two-form and let `(q₀, p₀, …, q_{m-1}, p_{m-1})` be followed by `2 n` further
vectors `(w₀, …, w_{2n-1})`. If `ω(qᵢ, qⱼ) = 0`, `ω(qᵢ, pⱼ) = δᵢⱼ` and `ω(qᵢ, wₖ) = 0`, then the
standard pairs split off the `(n + m)`-th power of `ω`:

`ω ^ (n + m) (q₀, p₀, …, q_{m-1}, p_{m-1}, w) = ((n + m)! / n!) ω ^ n (w)`

(`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv`). This is the case
`ω(qᵢ, pⱼ) = cᵢ δᵢⱼ` with all `cᵢ = 1` of
`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv_eq_mul_prod`. Dividing by
`(n + m)!`, the symplectic volume form `ω ^ (n + m) / (n + m)!` takes the value `ω ^ n (w) / n!`
on standard pairs (`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv`).
The cases `n = 0` are `ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod` and
`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv`.

This is the pointwise volume computation for coordinates in which a two-form is
`∑ᵢ dqᵢ ∧ dpᵢ + β` with `β` involving no `dqᵢ`, such as the angle, action and slice coordinates of
a free Hamiltonian torus action: there the volume form is the product of the volume of the angle
and action coordinates with the volume of the restriction of `β` to the slice.

## Main results

* `ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv`: the value of `ω ^ (n + m)` on
  `m` standard pairs followed by `n` further pairs of vectors.
* `ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv`: the same for the
  normalized powers `ω ^ k / k!`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Chapter 3 (the volume form `ωⁿ / n!`).
-/

public section

noncomputable section

open TauCeti

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- **Splitting standard pairs off a wedge power.** Let `b` be a family of `n + m` pairs of vectors
`qᵢ = b (i, 0)`, `pᵢ = b (i, 1)` whose first `m` pairs are standard against all pairs:
`ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = δᵢⱼ` for `i < m`. Then the `(n + m)`-th power of `ω` takes on
`(q₀, p₀, q₁, p₁, …)` the value `(n + m)! / n!` times the value of `ω ^ n` on the last `n` pairs. -/
theorem wedgePow_add_apply_finProdFinEquiv (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {n m : ℕ}
    (b : Fin (n + m) × Fin 2 → E)
    (h₀₀ : ∀ i j : Fin (n + m), (i : ℕ) < m → ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j : Fin (n + m), (i : ℕ) < m →
      ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) :
    wedgePow ω (n + m) (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r))) =
      (n + m).descFactorial m * wedgePow ω n (fun r ↦ b (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) := by
  simpa using wedgePow_add_apply_finProdFinEquiv_eq_mul_prod ω b 1 h₀₀ (by simpa using h₀₁)

/-- **The normalized power on standard pairs followed by further pairs.** Under the hypotheses of
`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv`, the volume form
`ω ^ (n + m) / (n + m)!` takes on all the pairs the value of `ω ^ n / n!` on the last `n` pairs. -/
theorem inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {n m : ℕ}
    (b : Fin (n + m) × Fin 2 → E)
    (h₀₀ : ∀ i j : Fin (n + m), (i : ℕ) < m → ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j : Fin (n + m), (i : ℕ) < m →
      ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) :
    ((n + m).factorial : ℝ)⁻¹ * wedgePow ω (n + m)
        (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r))) =
      (n.factorial : ℝ)⁻¹ * wedgePow ω n (fun r ↦ b (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) := by
  rw [wedgePow_add_apply_finProdFinEquiv ω b h₀₀ h₀₁, ← mul_assoc]
  congr 1
  -- `(n + m)! = (n + m)! / n! * n!`, read as `descFactorial`.
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left m n)
  rw [Nat.add_sub_cancel] at h
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [← h]
  push_cast
  field_simp

end ContinuousAlternatingMap
