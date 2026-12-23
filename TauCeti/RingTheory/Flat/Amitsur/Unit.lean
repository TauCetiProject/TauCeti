/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Unit cocycles of a faithfully flat algebra

Let `S` be a faithfully flat `R`-algebra. A unit `u` of `S ⊗[R] S` is a *cocycle* if
`u₁₂ u₂₃ = u₁₃` in `S ⊗[R] (S ⊗[R] S)`. Such a `u` is the gluing datum of an invertible `R`-module,
namely `M = {m ∈ S | u (1 ⊗ m) = m ⊗ 1}`, so it is a coboundary Zariski-locally on `R`. This file
proves the local triviality directly, without localizing `S`: for every proper ideal of `R`, for
instance a prime, there are `f` outside the ideal and `m ∈ M` with `m` dividing `f` in `S`
(`TauCeti.Amitsur.exists_notMem_and_mul_eq_algebraMap`). Over `R[1/f]` the element `m` becomes a
unit whose coboundary is `u`.

The proof is flat descent for `M`. By the cocycle condition, `u⁻¹` lies in the kernel of the base
change to `S` of the map `m ↦ u (1 ⊗ m) - m ⊗ 1`, that is, in the image of `S ⊗ M`. Multiplying
the two factors of `u⁻¹` gives `1`, so `M` generates the unit ideal of `S`. The same holds for the
module `M'` of `u⁻¹`, and products of elements of `M` and `M'` lie in `R` by faithfully flat
descent. Hence these products generate the unit ideal of `R`.

## References

* [The Stacks Project, Theorem 59.24.1, Tag 03P8](https://stacks.math.columbia.edu/tag/03P8),
  Hilbert 90 for the multiplicative group in the flat topology.
-/

public section

open TensorProduct Algebra.TensorProduct

namespace TauCeti.Amitsur

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

-- The multiplication map evaluates a unit cocycle to `1`.
private theorem lmul'_eq_one_of_cocycle {u : S ⊗[R] S} (hu : IsUnit u)
    (h : Algebra.TensorProduct.map (.id R S) includeLeft u * includeRight u =
      Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S) u) :
    lmul' R (S := S) u = 1 := by
  -- multiply the three factors of the cocycle condition
  let μ : S ⊗[R] (S ⊗[R] S) →ₐ[R] S := lift (.id R S) (lmul' R) fun _ _ ↦ .all _ _
  have h₁ : μ.comp (Algebra.TensorProduct.map (.id R S) includeLeft) = lmul' R := by
    ext <;> simp [μ]
  have h₂ : μ.comp includeRight = lmul' R := lift_comp_includeRight' _ _ _
  have h₃ : μ.comp (Algebra.TensorProduct.map (.id R S) includeRight) = lmul' R := by
    ext <;> simp [μ]
  have h' := congrArg μ h
  rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply, h₁, h₂, h₃] at h'
  exact (hu.map (lmul' R)).mul_eq_left.mp h'

-- If `v = u⁻¹` and `u` is a cocycle, the elements `m` with `u (1 ⊗ m) = m ⊗ 1` generate the unit
-- ideal of `S`.
private theorem span_eq_top_of_cocycle [Module.Flat R S] {u v : S ⊗[R] S} (huv : u * v = 1)
    (h : Algebra.TensorProduct.map (.id R S) includeLeft u * includeRight u =
      Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S) u) :
    Ideal.span {m : S | u * (1 ⊗ₜ m) = m ⊗ₜ 1} = ⊤ := by
  let φ : S →ₗ[R] S ⊗[R] S := LinearMap.mulLeft R u ∘ₗ (includeRight : S →ₐ[R] _).toLinearMap -
    (includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap
  have hφ (m : S) : φ m = u * (1 ⊗ₜ m) - m ⊗ₜ 1 := by simp [φ]
  -- `(id ⊗ φ) x = u₂₃ x₁₃ - x₁₂`
  have hS (x : S ⊗[R] S) : φ.lTensor S x = includeRight u *
      Algebra.TensorProduct.map (.id R S) includeRight x -
        Algebra.TensorProduct.map (.id R S) includeLeft x := by
    induction x using TensorProduct.inductionOn with
    | tmul s t => simp [hφ, tmul_sub]
    | add x y hx hy => simp only [map_add, hx, hy]; ring
  have hv : φ.lTensor S v = 0 := by
    have h₁₂ := congrArg (Algebra.TensorProduct.map (.id R S) (includeLeft : S →ₐ[R] S ⊗[R] S)) huv
    have h₁₃ := congrArg (Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S)) huv
    rw [map_mul, map_one] at h₁₂ h₁₃
    rw [hS]
    linear_combination (Algebra.TensorProduct.map (.id R S) includeLeft v) * h₁₃ -
      (includeRight u * Algebra.TensorProduct.map (.id R S) includeRight v) * h₁₂ +
      (Algebra.TensorProduct.map (.id R S) includeLeft v *
        Algebra.TensorProduct.map (.id R S) includeRight v) * h
  obtain ⟨x, hx⟩ := (Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map φ) v).mp hv
  have hmul (y : S ⊗[R] LinearMap.ker φ) :
      lmul' R (S := S) ((LinearMap.ker φ).subtype.lTensor S y) ∈
        Ideal.span {m : S | u * (1 ⊗ₜ m) = m ⊗ₜ 1} := by
    induction y using TensorProduct.inductionOn with
    | tmul s m =>
      have hm : u * (1 ⊗ₜ (m : S)) = (m : S) ⊗ₜ 1 :=
        sub_eq_zero.mp ((hφ m).symm.trans (LinearMap.mem_ker.mp m.property))
      simpa using Ideal.mul_mem_left _ s (Ideal.subset_span hm)
    | add y z hy hz => simpa only [map_add] using add_mem hy hz
  have h1 := congrArg (lmul' R (S := S)) huv
  rw [map_mul, lmul'_eq_one_of_cocycle (.of_mul_eq_one _ huv) h, one_mul, map_one] at h1
  have h2 := hmul x
  rw [hx, h1] at h2
  exact (Ideal.eq_top_iff_one _).mpr h2

/-- **Unit cocycles are Zariski-locally coboundaries.** Let `S` be a faithfully flat `R`-algebra
and `u` a unit of `S ⊗[R] S` with `u₁₂ u₂₃ = u₁₃`. For every proper ideal `I` of `R`, for
instance a prime, there are `f ∉ I` and `m`, `n` in `S` with `m n = f` and `u (1 ⊗ m) = m ⊗ 1`.
Over `R[1/f]`, the element `m` is a unit and `u` is its coboundary. -/
theorem exists_notMem_and_mul_eq_algebraMap [Module.FaithfullyFlat R S] {u : S ⊗[R] S}
    (hu : IsUnit u)
    (h : Algebra.TensorProduct.map (.id R S) includeLeft u * includeRight u =
      Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S) u)
    {I : Ideal R} (hI : I ≠ ⊤) :
    ∃ f ∉ I, ∃ m n : S, m * n = algebraMap R S f ∧ u * (1 ⊗ₜ m) = m ⊗ₜ 1 := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  have h' : Algebra.TensorProduct.map (.id R S) includeLeft v * includeRight v =
      Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S) v := by
    have h₁₂ := congrArg (Algebra.TensorProduct.map (.id R S) (includeLeft : S →ₐ[R] S ⊗[R] S)) huv
    have h₁₃ := congrArg (Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S)) huv
    have h₂₃ := congrArg (includeRight : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S)) huv
    rw [map_mul, map_one] at h₁₂ h₁₃ h₂₃
    refine left_inv_eq_right_inv ?_ h₁₃
    rw [← h]
    linear_combination (includeRight u * includeRight v : S ⊗[R] (S ⊗[R] S)) * h₁₂ + h₂₃
  have hM := span_eq_top_of_cocycle huv h
  have hM' := span_eq_top_of_cocycle (mul_comm u v ▸ huv) h'
  by_contra! H
  -- products of elements of the two modules lie in `R`, hence in `I`
  have hle : Ideal.span {m : S | u * (1 ⊗ₜ m) = m ⊗ₜ 1} *
      Ideal.span {n : S | v * (1 ⊗ₜ n) = n ⊗ₜ 1} ≤ I.map (algebraMap R S) := by
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨m, hm, n, hn, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f, algebraMap R S f = m * n := by
      have hmn : (m * n) ⊗ₜ[R] (1 : S) = 1 ⊗ₜ (m * n) := by
        have e₁ : (m * n) ⊗ₜ[R] (1 : S) = (m ⊗ₜ 1) * (n ⊗ₜ 1) := by simp
        have e₂ : (1 : S) ⊗ₜ[R] (m * n) = (1 ⊗ₜ m) * (1 ⊗ₜ n) := by simp
        rw [e₁, e₂, ← hm, ← hn]
        linear_combination ((1 : S) ⊗ₜ[R] m) * (1 ⊗ₜ n) * huv
      exact (Algebra.IsEffective.of_faithfullyFlat R S _).mp (by
        rw [includeLeftSubRight_apply, hmn, sub_self])
    refine (congrArg (· ∈ I.map (algebraMap R S)) hf).mp (Ideal.mem_map_of_mem _ ?_)
    by_contra hfI
    exact H f hfI m n hf.symm hm
  rw [hM, hM', Ideal.top_mul, top_le_iff] at hle
  have := Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) I
  rw [hle, Ideal.comap_top] at this
  exact hI this.symm

end TauCeti.Amitsur
