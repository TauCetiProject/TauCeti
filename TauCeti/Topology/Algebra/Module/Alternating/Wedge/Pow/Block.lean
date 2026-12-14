/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic

/-!
# Wedge powers of a two-form on standard pairs followed by a block

Let `ω` be a real two-form on a real vector space, let `qᵢ = b (i, 0)` and `pᵢ = b (i, 1)`, for
`i < m`, be standard pairs, `ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = δᵢⱼ`, and let `k₁, …, k_{2r}` be
vectors with `ω(qᵢ, kₗ) = 0`. Then the `(r + m)`-th wedge power of `ω` on the family
`(q₀, p₀, …, q_{m-1}, p_{m-1}, k₁, …, k_{2r})` is

`ω ^ (r + m) (q₀, p₀, …, k₁, …, k_{2r}) = ((r + m)! / r!) ω ^ r (k₁, …, k_{2r})`

(`ContinuousAlternatingMap.wedgePow_add_apply_append`), and for the normalized powers
`ω ^ (r + m) / (r + m)!` and `ω ^ r / r!` the factor is one
(`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_append`). Both are the case
`cᵢ = 1` of the value on diagonal pairs with `ω(qᵢ, pⱼ) = cᵢ δᵢⱼ`
(`ContinuousAlternatingMap.wedgePow_add_apply_append_eq_mul_prod`).

Nothing is assumed about the pairings `ω(pᵢ, pⱼ)` and `ω(pᵢ, kₗ)`. This is the pointwise content of
the symplectic volume in coordinates adapted to a Hamiltonian torus action: the orbit directions
`qᵢ` are isotropic, pair with the directions `pᵢ` of a section of the moment map by `δᵢⱼ`, and
vanish against the directions `kₗ` along a level, so the symplectic volume factors as the volume
of the angle–action pairs times the reduced volume of the `kₗ`.

## Main results

* `ContinuousAlternatingMap.wedgePow_add_apply_append`: the value of `ω ^ (r + m)` on `m`
  standard pairs followed by `2r` vectors on which the `qᵢ` vanish.
* `ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_append`: the same for the
  normalized powers.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (the symplectic volume near a regular level of a torus moment map).
-/

public section

noncomputable section

open TauCeti

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- **The power of a two-form on standard pairs followed by a block.** If vectors
`qᵢ = b (i, 0)` and `pᵢ = b (i, 1)` satisfy `ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = δᵢⱼ`, and
`ω(qᵢ, kₗ) = 0` for vectors `k₁, …, k_{2r}`, then the `(r + m)`-th wedge power of `ω` takes the
value `((r + m)! / r!) ω ^ r (k)` on `(q₀, p₀, …, q_{m-1}, p_{m-1}, k₁, …, k_{2r})`. -/
theorem wedgePow_add_apply_append (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m r : ℕ}
    (b : Fin m × Fin 2 → E) (k : Fin (2 * r) → E) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0)
    (hk : ∀ i l, ω ![b (i, 0), k l] = 0) :
    wedgePow ω (r + m) (fun t ↦ Fin.append
      (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) t'))) k
      (Fin.cast (by omega) t)) = (r + m).descFactorial m * wedgePow ω r k := by
  simpa using wedgePow_add_apply_append_eq_mul_prod ω b 1 k h₀₀ (by simpa using h₀₁) hk

/-- **The normalized power of a two-form on standard pairs followed by a block.** Under the
hypotheses of `ContinuousAlternatingMap.wedgePow_add_apply_append`, the normalized power
`ω ^ (r + m) / (r + m)!` takes the value `ω ^ r (k) / r!` on
`(q₀, p₀, …, q_{m-1}, p_{m-1}, k₁, …, k_{2r})`. -/
theorem inv_factorial_mul_wedgePow_add_apply_append (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m r : ℕ}
    (b : Fin m × Fin 2 → E) (k : Fin (2 * r) → E) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0)
    (hk : ∀ i l, ω ![b (i, 0), k l] = 0) :
    ((r + m).factorial : ℝ)⁻¹ * wedgePow ω (r + m) (fun t ↦ Fin.append
      (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) t'))) k
      (Fin.cast (by omega) t)) = (r.factorial : ℝ)⁻¹ * wedgePow ω r k := by
  rw [wedgePow_add_apply_append ω b k h₀₀ h₀₁ hk, ← mul_assoc]
  congr 1
  -- `(r + m)! = r! · (r + m)! / r!`, the descending factorial of `r + m` with `m` factors.
  have hfac : ((r + m).factorial : ℝ) = r.factorial * (r + m).descFactorial m := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left m r)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h.symm
  have hD : ((r + m).descFactorial m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ by simp [Nat.descFactorial_eq_zero_iff_lt] at h
  rw [hfac, mul_inv, mul_assoc, inv_mul_cancel₀ hD, mul_one]

end ContinuousAlternatingMap
