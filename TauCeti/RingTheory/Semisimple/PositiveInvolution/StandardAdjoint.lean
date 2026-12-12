/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Algebra.Quaternion.Basic
public import TauCeti.Algebra.Star.Rosati

/-!
# Positive Hermitian involutions on matrix algebras are standard

Let `D` be a real algebra with involution carrying a cyclic real functional `τ`,
`τ (a * b) = τ (b * a)`, with `τ (a * star a) > 0` for every nonzero `a`: for instance `ℝ` or `ℂ`
with the real part, or the Hamilton quaternions `ℍ[ℝ]` with the real part. Then `τ ∘ trace` is a
cyclic positive functional on the matrix algebra `Matrix n n D` with its conjugate transpose, and a
matrix `g` is Rosati-positive for it exactly when `g` is Hermitian and `τ (vᴴ g v) > 0` for every
nonzero column `v` (`Matrix.isRosatiPositive_iff`).

On a matrix algebra over `ℝ`, `ℂ` or `ℍ[ℝ]`, a positive involution is the adjoint
`y ↦ G⁻¹ * yᴴ * G` for the Hermitian form `(v, w) ↦ vᴴ G w` with a positive definite Gram matrix
`G`. Writing `g = G⁻¹`, again positive definite, this adjoint is `y ↦ g * yᴴ * g⁻¹`; the results
below take `g`, so a caller holding the Gram matrix `G` passes `g = G⁻¹`. Conjugating by the
positive square root of `g` turns this involution into the conjugate transpose. So an algebra
isomorphism `e` from a real algebra with involution onto `Matrix n n D` that carries the involution
to such an adjoint becomes, after an inner automorphism, an isomorphism of algebras with
involution onto `Matrix n n D` with its conjugate transpose
(`AlgEquiv.exists_starAlgEquiv_of_isHermitian`). The special cases are stated for positive definite
matrices over `ℝ` and `ℂ` (`AlgEquiv.exists_starAlgEquiv_of_posDef`) and for quaternionic matrices
(`AlgEquiv.exists_starAlgEquiv_quaternion`). This is the normalization step in the
classification of positive involutions on finite-dimensional real semisimple algebras, applied
to each simple factor.

## Main results

* `Matrix.map_trace_mul_comm`: a cyclic additive functional on `D` makes `trace (A * B)` and
  `trace (B * A)` have the same value.
* `Matrix.isRosatiPositive_iff`: Rosati-positivity for `τ ∘ trace` is positive definiteness of
  the Hermitian form `v ↦ τ (vᴴ g v)`.
* `AlgEquiv.exists_starAlgEquiv_of_isHermitian`: an algebra isomorphism onto `Matrix n n D` carrying
  the involution to `y ↦ g * yᴴ * g⁻¹` for a positive definite Hermitian `g` (the adjoint for the
  Gram matrix `g⁻¹`) is conjugate to an isomorphism of algebras with involution.

## References

* J. Voight, *Quaternion Algebras*, GTM 288, Springer (2021), §8.4.
* D. Mumford, *Abelian Varieties*, §21, for the classification of positive involutions.
-/

public section

open scoped ComplexOrder Matrix Quaternion

namespace Matrix

variable {m n D : Type*} [Fintype m] [Fintype n]

/-- A cyclic additive functional on the entries makes `trace (A * B)` and `trace (B * A)` have the
same value, also when the entries do not commute. -/
theorem map_trace_mul_comm [NonUnitalNonAssocSemiring D] {S F : Type*} [AddCommMonoid S]
    [FunLike F D S] [AddMonoidHomClass F D S] (τ : F) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (A : Matrix m n D) (B : Matrix n m D) : τ (trace (A * B)) = τ (trace (B * A)) := by
  simp only [trace, diag, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  simp only [hτ]

/-- An additive functional `τ` on `D` with `τ (a * star a) > 0` for every nonzero `a` is positive
on `trace (x * xᴴ)` for every nonzero matrix `x`. -/
theorem map_trace_mul_conjTranspose_self_pos [NonUnitalNonAssocSemiring D] [Star D]
    {S F : Type*} [AddCommMonoid S] [PartialOrder S] [IsOrderedCancelAddMonoid S]
    [FunLike F D S] [AddMonoidHomClass F D S] (τ : F)
    (hτ : ∀ a : D, a ≠ 0 → 0 < τ (a * star a)) {x : Matrix m n D} (hx : x ≠ 0) :
    0 < τ (trace (x * xᴴ)) := by
  have hnonneg (a : D) : 0 ≤ τ (a * star a) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (hτ a ha).le
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra! h
    exact hx (ext h)
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, map_sum]
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ hnonneg _)
      ⟨j, Finset.mem_univ _, hτ _ hij⟩⟩

variable [NonUnitalNonAssocSemiring D] [StarAddMonoid D] [Module ℝ D]

/-- The value of `τ ∘ trace` at `g * x * xᴴ` is the sum over the columns `v` of `x` of the
Hermitian form `τ (vᴴ g v)`. -/
private theorem map_trace_mul_mul_conjTranspose (τ : D →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : D, τ (a * b) = τ (b * a)) (g x : Matrix n n D) :
    τ (trace (g * x * xᴴ)) = ∑ j, τ (star (fun i ↦ x i j) ⬝ᵥ (g *ᵥ fun i ↦ x i j)) := by
  rw [map_trace_mul_comm τ hcyc, ← map_sum]
  simp [trace, Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum]

/-- **Rosati-positive matrices.** For a cyclic real functional `τ` on `D`, a matrix `g` is
Rosati-positive for `τ ∘ trace` exactly when it is Hermitian and the Hermitian form
`v ↦ τ (vᴴ g v)` is positive definite. -/
theorem isRosatiPositive_iff (τ : D →ₗ[ℝ] ℝ) (hcyc : ∀ a b : D, τ (a * b) = τ (b * a))
    (g : Matrix n n D) :
    TauCeti.IsRosatiPositive (τ ∘ₗ traceLinearMap n ℝ D) g ↔
      g.IsHermitian ∧ ∀ v : n → D, v ≠ 0 → 0 < τ (star v ⬝ᵥ (g *ᵥ v)) := by
  classical
  have key (x : Matrix n n D) : (τ ∘ₗ traceLinearMap n ℝ D) (g * x * star x) =
      ∑ j, τ (star (fun i ↦ x i j) ⬝ᵥ (g *ᵥ fun i ↦ x i j)) := by
    rw [LinearMap.comp_apply, traceLinearMap_apply, star_eq_conjTranspose,
      map_trace_mul_mul_conjTranspose τ hcyc]
  refine ⟨fun h ↦ ⟨h.isSelfAdjoint.isHermitian, fun v hv ↦ ?_⟩,
    fun ⟨hg, h⟩ ↦ ⟨hg.isSelfAdjoint, fun x hx ↦ ?_⟩⟩
  · -- Test on the matrix whose column `j₀` is `v` and whose other columns vanish.
    obtain ⟨j₀, -⟩ := Function.ne_iff.mp hv
    have hx : (of fun i j ↦ if j = j₀ then v i else 0 : Matrix n n D) ≠ 0 := fun h0 ↦
      hv (funext fun i ↦ by simpa using congrFun₂ h0 i j₀)
    refine ((h.pos _ hx).trans_eq (key _)).trans_eq
      ((Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (by simp)).trans ?_)
    · simp [hj, ← Pi.zero_def]
    · simp
  · obtain ⟨j, hj⟩ : ∃ j, (fun i ↦ x i j) ≠ 0 := by
      by_contra! h
      exact hx (ext fun i j ↦ congrFun (h j) i)
    rw [key]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j, Finset.mem_univ _, h _ hj⟩
    rcases eq_or_ne (fun i ↦ x i j) 0 with h0 | h0
    · simp [h0]
    · exact (h _ h0).le

end Matrix

namespace AlgEquiv

variable {E n D : Type*} [Semiring E] [Algebra ℝ E] [Star E] [Fintype n] [DecidableEq n]

/-- **Standard form of a positive Hermitian involution.** Let `D` be a finite-dimensional real
algebra with involution and a cyclic real functional `τ` with `τ (a * star a) > 0` for every
nonzero `a`.
If `e : E ≃ₐ[ℝ] Matrix n n D` carries the involution of `E` to `y ↦ g * yᴴ * g⁻¹` for a Hermitian
unit `g` with `τ (vᴴ g v) > 0` for every nonzero `v`, then conjugating `e` by a Hermitian square
root `u` of `g` gives an isomorphism of algebras with involution onto `Matrix n n D` with its
conjugate transpose. -/
theorem exists_starAlgEquiv_of_isHermitian [Ring D] [StarRing D] [Algebra ℝ D] [StarModule ℝ D]
    [Module.Finite ℝ D] (τ : D →ₗ[ℝ] ℝ) (hcyc : ∀ a b : D, τ (a * b) = τ (b * a))
    (hτ : ∀ a : D, a ≠ 0 → 0 < τ (a * star a)) (e : E ≃ₐ[ℝ] Matrix n n D)
    {g : (Matrix n n D)ˣ} (hg : (g : Matrix n n D).IsHermitian)
    (hgpos : ∀ v : n → D, v ≠ 0 → 0 < τ (star v ⬝ᵥ ((g : Matrix n n D) *ᵥ v)))
    (he : ∀ x, e (star x) = (g : Matrix n n D) * (e x)ᴴ * (↑g⁻¹ : Matrix n n D)) :
    ∃ (f : E ≃⋆ₐ[ℝ] Matrix n n D) (u : (Matrix n n D)ˣ),
      (u : Matrix n n D).IsHermitian ∧
      (∀ v : n → D, v ≠ 0 → 0 < τ (star v ⬝ᵥ ((u : Matrix n n D) *ᵥ v))) ∧
      (u : Matrix n n D) * u = g ∧ ∀ x, f x = (↑u⁻¹ : Matrix n n D) * e x * u := by
  have hiff := Matrix.isRosatiPositive_iff (n := n) τ hcyc
  obtain ⟨f, u, hu, huu, hf⟩ := ((hiff _).mpr ⟨hg, hgpos⟩).exists_starAlgEquiv
    (fun x y : Matrix n n D ↦ Matrix.map_trace_mul_comm τ hcyc x y)
    (fun (x : Matrix n n D) hx ↦ by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.map_trace_mul_conjTranspose_self_pos τ hτ hx)
    (.of_finite ℝ _) e (by simpa [Matrix.star_eq_conjTranspose] using he)
  exact ⟨f, u, ((hiff _).mp hu).1, ((hiff _).mp hu).2, huu, hf⟩

/-- **Standard form over `ℝ` and `ℂ`.** If `e : E ≃ₐ[ℝ] Matrix n n 𝕜` carries the involution of
`E` to `y ↦ g * yᴴ * g⁻¹` for a positive definite matrix `g`, then conjugating `e` by the positive
definite square root `u` of `g` gives an isomorphism of algebras with involution onto
`Matrix n n 𝕜` with its conjugate transpose. -/
theorem exists_starAlgEquiv_of_posDef {𝕜 : Type*} [RCLike 𝕜] (e : E ≃ₐ[ℝ] Matrix n n 𝕜)
    {g : Matrix n n 𝕜} (hg : g.PosDef) (he : ∀ x, e (star x) = g * (e x)ᴴ * g⁻¹) :
    ∃ (f : E ≃⋆ₐ[ℝ] Matrix n n 𝕜) (u : Matrix n n 𝕜),
      u.PosDef ∧ u * u = g ∧ ∀ x, f x = u⁻¹ * e x * u := by
  have hre {a : Matrix n n 𝕜} (ha : a.IsHermitian) (v : n → 𝕜) :
      RCLike.im (star v ⬝ᵥ (a *ᵥ v)) = 0 :=
    RCLike.conj_eq_iff_im.mp (ha.star_dotProduct_mulVec_comm v v)
  obtain ⟨f, u, hu, hupos, huu, hf⟩ := exists_starAlgEquiv_of_isHermitian RCLike.reLm
    (fun a b ↦ by rw [mul_comm])
    (fun a ha ↦ by simpa [RCLike.mul_conj] using pow_pos (norm_pos_iff.mpr ha) 2)
    e (g := hg.isUnit.unit) hg.isHermitian
    (fun v hv ↦ by simpa using (RCLike.pos_iff.mp (hg.dotProduct_mulVec_pos hv)).1)
    (by simpa [Matrix.coe_units_inv] using he)
  refine ⟨f, u, .of_dotProduct_mulVec_pos hu fun v hv ↦ RCLike.pos_iff.mpr ⟨?_, hre hu v⟩,
    huu, by simpa [Matrix.coe_units_inv] using hf⟩
  simpa using hupos v hv

/-- **Standard form over the quaternions.** If `e : E ≃ₐ[ℝ] Matrix n n ℍ[ℝ]` carries the
involution of `E` to `y ↦ g * yᴴ * g⁻¹` for a Hermitian unit `g` whose Hermitian form has positive
real part `(vᴴ g v).re > 0` at every nonzero `v`, then conjugating `e` by a Hermitian square root
`u` of `g` with the same positivity gives an isomorphism of algebras with involution onto
`Matrix n n ℍ[ℝ]` with its conjugate transpose. -/
theorem exists_starAlgEquiv_quaternion (e : E ≃ₐ[ℝ] Matrix n n ℍ[ℝ])
    {g : (Matrix n n ℍ[ℝ])ˣ} (hg : (g : Matrix n n ℍ[ℝ]).IsHermitian)
    (hgpos : ∀ v : n → ℍ[ℝ], v ≠ 0 → 0 < (star v ⬝ᵥ ((g : Matrix n n ℍ[ℝ]) *ᵥ v)).re)
    (he : ∀ x, e (star x) = (g : Matrix n n ℍ[ℝ]) * (e x)ᴴ * (↑g⁻¹ : Matrix n n ℍ[ℝ])) :
    ∃ (f : E ≃⋆ₐ[ℝ] Matrix n n ℍ[ℝ]) (u : (Matrix n n ℍ[ℝ])ˣ),
      (u : Matrix n n ℍ[ℝ]).IsHermitian ∧
      (∀ v : n → ℍ[ℝ], v ≠ 0 → 0 < (star v ⬝ᵥ ((u : Matrix n n ℍ[ℝ]) *ᵥ v)).re) ∧
      (u : Matrix n n ℍ[ℝ]) * u = g ∧ ∀ x, f x = (↑u⁻¹ : Matrix n n ℍ[ℝ]) * e x * u :=
  exists_starAlgEquiv_of_isHermitian (QuaternionAlgebra.reₗ _ _ _)
    (fun a b ↦ by simp only [QuaternionAlgebra.reₗ_apply, Quaternion.re_mul]; ring)
    (fun a ha ↦ by
      have : 0 < Quaternion.normSq a :=
        Quaternion.normSq_nonneg.lt_of_ne' (Quaternion.normSq_ne_zero.mpr ha)
      simpa [Quaternion.self_mul_star] using this)
    e hg hgpos he

end AlgEquiv
