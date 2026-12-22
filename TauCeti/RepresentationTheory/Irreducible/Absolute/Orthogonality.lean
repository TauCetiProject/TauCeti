/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.Algebra.Central.Matrix

/-!
# Averaging over an absolutely irreducible representation

For an absolutely irreducible representation `ρ` of a finite group `G`, of dimension `n`, over a
field `k`, the operators `ρ g` span `End_k(V)`, so an average `∑ g, ρ(g) T ρ(g)⁻¹` commutes with
all of `End_k(V)` and is a scalar. Comparing traces, `n ∑ g, ρ(g) T ρ(g)⁻¹ = |G| tr(T)`; for `T`
an elementary matrix these are the orthogonality relations
`n ∑ g, ρ(g⁻¹)ᵢⱼ ρ(g)ₗₘ = |G| δᵢₘ δⱼₗ` of the matrix coefficients. Neither statement divides by
`|G|` or by `n`, so both hold in every characteristic. The argument is the classical one for complex
representations (Serre, §2.2), with irreducibility replaced by absolute irreducibility and the
divisions cleared.

## Main results

* `Representation.IsAbsolutelyIrreducible.finrank_smul_sum_conj`: the average of an endomorphism.
* `Representation.IsAbsolutelyIrreducible.finrank_mul_sum_toMatrix_mul`: the orthogonality
  relations.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.2.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **Schur's lemma for averages.** For an absolutely irreducible representation `ρ` of a finite
group, of dimension `n`, and a linear endomorphism `T`, the sum `∑ g, ρ(g) T ρ(g)⁻¹` is the scalar
`|G| tr(T) / n`, stated without division. -/
theorem IsAbsolutelyIrreducible.finrank_smul_sum_conj (hρ : ρ.IsAbsolutelyIrreducible)
    (T : End k V) :
    (finrank k V : k) • ∑ g, ρ g * T * ρ g⁻¹ = (Nat.card G * LinearMap.trace k V T) • 1 := by
  have := hρ.finiteDimensional
  set S := ∑ g, ρ g * T * ρ g⁻¹ with hS
  have hcomm (h : G) : ρ h * S = S * ρ h := by
    rw [hS, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, mul_assoc]
    rw [← map_mul ρ h⁻¹ h, inv_mul_cancel, map_one, mul_one]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_commute_of_span_range_eq_top hρ.span_range_eq_top
    fun g ↦ (hcomm g).symm
  have htr : LinearMap.trace k V S = Nat.card G * LinearMap.trace k V T := by
    rw [hS, map_sum, Finset.sum_congr rfl fun g _ ↦ (by
      rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] :
        LinearMap.trace k V (ρ g * T * ρ g⁻¹) = LinearMap.trace k V T)]
    simp
  rw [← hc, map_smul, LinearMap.trace_one, smul_eq_mul] at htr
  rw [← hc, smul_smul, ← htr, mul_comm]

open LinearMap (toMatrix) in
/-- **Orthogonality of matrix coefficients** for an absolutely irreducible representation of
dimension `n` with matrices `M g`, over any field:
`n ∑ g, M(g⁻¹) i j · M(g) l m` is `|G|` if `i = m` and `j = l`, and `0` otherwise. -/
theorem IsAbsolutelyIrreducible.finrank_mul_sum_toMatrix_mul (hρ : ρ.IsAbsolutelyIrreducible)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Basis ι k V) (i j l m : ι) :
    (finrank k V : k) * ∑ g, toMatrix β β (ρ g⁻¹) i j * toMatrix β β (ρ g) l m =
      if i = m ∧ j = l then (Nat.card G : k) else 0 := by
  have h := congrArg (fun X ↦ toMatrix β β X l j)
    (hρ.finrank_smul_sum_conj (Matrix.toLin β β (Matrix.single m i 1)))
  simp only [map_smul, map_sum, LinearMap.toMatrix_mul, LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_one, Matrix.trace_toLin_eq, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul] at h
  have hg (g : G) :
      (toMatrix β β (ρ g) * Matrix.single m i 1 * toMatrix β β (ρ g⁻¹) : Matrix ι ι k) l j =
      toMatrix β β (ρ g⁻¹) i j * toMatrix β β (ρ g) l m := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun x _ hx ↦ by
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]) (by simp)]
    simp [mul_comm]
  simp only [hg] at h
  rw [h]
  by_cases hi : i = m <;> by_cases hj : j = l <;>
    simp [hi, hj, Matrix.one_apply, eq_comm]

end Representation
