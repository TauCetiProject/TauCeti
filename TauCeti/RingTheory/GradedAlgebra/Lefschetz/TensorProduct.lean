/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Lefschetz.TruncatedBivariate
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.Algebra.Module.GradedModule.Finite.Rank
import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basis
import TauCeti.RingTheory.GradedAlgebra.Lefschetz.Decomposition
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Hard Lefschetz and Hodge–Riemann relations for tensor products

Let `R₁` and `R₂` be algebras over a field `K`, graded by `ℕ` with finite-dimensional pieces
vanishing above the top degrees `r₁` and `r₂`, with degree functionals `deg₁` and `deg₂` and
degree-one classes `ℓ₁` and `ℓ₂`. Grade `R₁ ⊗[K] R₂` by total degree and give it the degree
functional `deg₁ ⊗ deg₂` and the degree-one class `ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂`, with top degree `r₁ + r₂`.
We prove that in characteristic zero, if `ℓ₁` and `ℓ₂` satisfy hard Lefschetz, then so does
`ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂`, and that over a linearly ordered field, if `ℓ₁` and `ℓ₂` satisfy hard
Lefschetz and the Hodge–Riemann relations, then `ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂` satisfies the Hodge–Riemann
relations. This is Proposition 7.7 of Adiprasito–Huh–Katz.

## Main definitions

* `TauCeti.Lefschetz.tensorClass`: the degree-one class `ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂` of the tensor
  product, graded by total degree.

## Main results

* `TauCeti.Lefschetz.powMul_bijective_tensorProduct`: hard Lefschetz for `ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂`.
* `TauCeti.Lefschetz.posDef_restrict_primitive_tensorProduct`: the Hodge–Riemann relations for
  `ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂`.

## Implementation notes

Choose bases of the primitive subspaces of `R₁` and `R₂`. For primitive basis vectors `u` of
degree `p₁` and `v` of degree `p₂`, the block map `x ^ i * y ^ j ↦ ℓ₁ ^ i * u ⊗ ℓ₂ ^ j * v` from
the truncated bivariate algebra `T = K[x, y] / (x ^ (r₁ - 2 * p₁ + 1), y ^ (r₂ - 2 * p₂ + 1))`
intertwines `x + y` with `ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂`, up to a shift of degree `p₁ + p₂`. By the Lefschetz
decomposition of the two factors, the images of the blocks span every piece of the tensor
product, so hard Lefschetz for `T` (`TauCeti.TruncatedBivariate.powMul_bijective`) gives
surjectivity of the Lefschetz map. Hard Lefschetz for the factors makes the dimensions of their
pieces symmetric about the middle, so the pieces of complementary degrees of the tensor product
have the same dimension and the Lefschetz map is bijective.

For the Hodge–Riemann relations, choose the bases orthogonal for the signed forms. The degree
pairing is then block diagonal, and on the block of `(u, v)` it is the degree pairing of `T`
scaled by `(-1) ^ (p₁ + p₂)` times the positive values of the signed forms at `u` and `v`.
Poincaré duality for `T` makes the sum of the blocks direct in each degree, so the components of
a primitive vector are primitive, and the Hodge–Riemann relations for `T`
(`TauCeti.TruncatedBivariate.posDef_restrict_primitive`) give positivity of the signed form on the
primitive subspace.

## References

* K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), 381–452, Proposition 7.7 and Lemma 7.8.
-/

public noncomputable section

open MvPolynomial Module Function TensorProduct TauCeti.TruncatedBivariate

namespace TauCeti.Lefschetz

section TensorClass

variable {K R₁ R₂ : Type*} [CommRing K] [CommRing R₁] [CommRing R₂] [Algebra K R₁]
  [Algebra K R₂] (G₁ : InternalGrading K R₁ ℕ) (G₂ : InternalGrading K R₂ ℕ)
  [SetLike.GradedOne G₁.piece] [SetLike.GradedOne G₂.piece]

/-- The degree-one class `ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂` of the tensor product of two graded algebras, graded
by total degree. -/
def tensorClass (ℓ₁ : G₁.piece 1) (ℓ₂ : G₂.piece 1) : (G₁.tensorProduct G₂).piece 1 :=
  ⟨(ℓ₁ : R₁) ⊗ₜ 1 + 1 ⊗ₜ (ℓ₂ : R₂), add_mem
    (by simpa using G₁.tmul_mem_tensorProduct G₂ ℓ₁.property (SetLike.one_mem_graded G₂.piece))
    (by simpa using G₁.tmul_mem_tensorProduct G₂ (SetLike.one_mem_graded G₁.piece) ℓ₂.property)⟩

@[simp] theorem coe_tensorClass (ℓ₁ : G₁.piece 1) (ℓ₂ : G₂.piece 1) :
    (tensorClass G₁ G₂ ℓ₁ ℓ₂ : R₁ ⊗[K] R₂) = (ℓ₁ : R₁) ⊗ₜ 1 + 1 ⊗ₜ (ℓ₂ : R₂) := (rfl)

end TensorClass

section Factor

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] {A : ℕ → Submodule K R}
  {ℓ : A 1} {deg : R →ₗ[K] K} {r : ℕ} [SetLike.GradedMul A] {ι : ℕ → Type*}
  {v : ∀ i, ι i → primitive ℓ r i}

/-- For a family `v` of primitive vectors that is orthogonal for the signed forms, the degree of
`ℓ ^ n * v x * v y` in the top degree `r` vanishes for `x ≠ y`. -/
private theorem deg_pow_mul_mul_eq_zero
    (hv : ∀ i, 2 * i ≤ r → Pairwise fun j j' ↦ form ℓ deg r i (v i j) (v i j') = 0)
    {x y : Σ i, ι i} (hxy : x ≠ y) (hx : 2 * x.1 ≤ r) (hy : 2 * y.1 ≤ r) {n : ℕ}
    (hn : n + x.1 + y.1 = r) :
    deg ((ℓ : R) ^ n * (((v x.1 x.2 : A x.1) : R) * ((v y.1 y.2 : A y.1) : R))) = 0 := by
  have := deg_powMul_mul_powMul_eq_zero ℓ deg hv hxy hx hy (Nat.le_add_left x.1 n) le_rfl hn
  simpa [mul_assoc] using this

end Factor

section Block

variable {K R₁ R₂ : Type*} [CommRing K] [CommRing R₁] [CommRing R₂] [Algebra K R₁]
  [Algebra K R₂] {G₁ : InternalGrading K R₁ ℕ} {G₂ : InternalGrading K R₂ ℕ}
  {ℓ₁ : G₁.piece 1} {ℓ₂ : G₂.piece 1} {r₁ r₂ : ℕ} {ι₁ ι₂ : ℕ → Type*}
  (v₁ : ∀ i, ι₁ i → primitive ℓ₁ r₁ i) (v₂ : ∀ i, ι₂ i → primitive ℓ₂ r₂ i)

/-- The block of a pair `k` of primitive vectors `v₁ k.1` and `v₂ k.2`, of degrees `p₁` and
`p₂`: the map `K[x, y] / (x ^ (r₁ - 2 * p₁ + 1), y ^ (r₂ - 2 * p₂ + 1)) → R₁ ⊗ R₂` sending
`x ^ i * y ^ j` to `ℓ₁ ^ i * v₁ k.1 ⊗ ℓ₂ ^ j * v₂ k.2`. -/
private def blockMap (k : (Σ i, ι₁ i) × (Σ i, ι₂ i)) :
    TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1) →ₗ[K] R₁ ⊗[K] R₂ :=
  evalMul K _ _ ((ℓ₁ : R₁) ⊗ₜ 1) (1 ⊗ₜ (ℓ₂ : R₂))
    (((v₁ k.1.1 k.1.2 : G₁.piece k.1.1) : R₁) ⊗ₜ ((v₂ k.2.1 k.2.2 : G₂.piece k.2.1) : R₂))
    (by rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mem_primitive_iff.mp (v₁ k.1.1 k.1.2).property, zero_tmul])
    (by rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mem_primitive_iff.mp (v₂ k.2.1 k.2.2).property, tmul_zero])

private theorem blockMap_x_pow_mul_y_pow (k : (Σ i, ι₁ i) × (Σ i, ι₂ i)) (i j : ℕ) :
    blockMap v₁ v₂ k (x ^ i * y ^ j) =
      ((ℓ₁ : R₁) ^ i * ((v₁ k.1.1 k.1.2 : G₁.piece k.1.1) : R₁)) ⊗ₜ
        ((ℓ₂ : R₂) ^ j * ((v₂ k.2.1 k.2.2 : G₂.piece k.2.1) : R₂)) := by
  rw [blockMap, evalMul_x_pow_mul_y_pow]
  simp [Algebra.TensorProduct.tmul_pow]

private theorem blockMap_add_pow_mul [SetLike.GradedOne G₁.piece] [SetLike.GradedOne G₂.piece]
    (k : (Σ i, ι₁ i) × (Σ i, ι₂ i)) (n : ℕ)
    (t : TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)) :
    blockMap v₁ v₂ k ((x + y) ^ n * t) =
      (tensorClass G₁ G₂ ℓ₁ ℓ₂ : R₁ ⊗[K] R₂) ^ n * blockMap v₁ v₂ k t := by
  rw [blockMap, evalMul_add_pow_mul, coe_tensorClass]

private theorem blockMap_mem [SetLike.GradedMonoid G₁.piece] [SetLike.GradedMonoid G₂.piece]
    (k : (Σ i, ι₁ i) × (Σ i, ι₂ i)) {m : ℕ}
    {t : TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)}
    (ht : t ∈ grading K _ _ m) :
    blockMap v₁ v₂ k t ∈ (G₁.tensorProduct G₂).piece (m + (k.1.1 + k.2.1)) := by
  rw [← span_x_pow_mul_y_pow] at ht
  refine (Submodule.span_le (p := ((G₁.tensorProduct G₂).piece _).comap (blockMap v₁ v₂ k))).mpr
    ?_ ht
  rintro _ ⟨i, rfl⟩
  have hi := Finset.mem_Icc.mp i.property
  rw [SetLike.mem_coe, Submodule.mem_comap, blockMap_x_pow_mul_y_pow,
    show m + (k.1.1 + k.2.1) = (i + k.1.1) + (m - i + k.2.1) by omega]
  exact G₁.tmul_mem_tensorProduct G₂
    (by simpa using (SetLike.mul_mem_graded (SetLike.pow_mem_graded i ℓ₁.property)
      (v₁ k.1.1 k.1.2 : G₁.piece k.1.1).property))
    (by simpa using (SetLike.mul_mem_graded (SetLike.pow_mem_graded _ ℓ₂.property)
      (v₂ k.2.1 k.2.2 : G₂.piece k.2.1).property))

end Block

section Pairing

variable {K R₁ R₂ : Type*} [CommRing K] [CommRing R₁] [CommRing R₂] [Algebra K R₁]
  [Algebra K R₂] {G₁ : InternalGrading K R₁ ℕ} {G₂ : InternalGrading K R₂ ℕ}
  [SetLike.GradedMonoid G₁.piece] [SetLike.GradedMonoid G₂.piece]
  {ℓ₁ : G₁.piece 1} {ℓ₂ : G₂.piece 1} {deg₁ : R₁ →ₗ[K] K} {deg₂ : R₂ →ₗ[K] K} {r₁ r₂ : ℕ}
  {ι₁ ι₂ : ℕ → Type*} {v₁ : ∀ i, ι₁ i → primitive ℓ₁ r₁ i} {v₂ : ∀ i, ι₂ i → primitive ℓ₂ r₂ i}

omit [SetLike.GradedMonoid G₁.piece] [SetLike.GradedMonoid G₂.piece] in
/-- The product of the images of two monomials under two blocks. -/
private theorem blockMap_mul_blockMap_monomial (k k' : (Σ i, ι₁ i) × (Σ i, ι₂ i))
    (α β γ δ : ℕ) :
    blockMap v₁ v₂ k (x ^ α * y ^ β) * blockMap v₁ v₂ k' (x ^ γ * y ^ δ) =
      ((ℓ₁ : R₁) ^ (α + γ) * (((v₁ k.1.1 k.1.2 : G₁.piece k.1.1) : R₁) *
        ((v₁ k'.1.1 k'.1.2 : G₁.piece k'.1.1) : R₁))) ⊗ₜ
      ((ℓ₂ : R₂) ^ (β + δ) * (((v₂ k.2.1 k.2.2 : G₂.piece k.2.1) : R₂) *
        ((v₂ k'.2.1 k'.2.2 : G₂.piece k'.2.1) : R₂))) := by
  rw [blockMap_x_pow_mul_y_pow, blockMap_x_pow_mul_y_pow, Algebra.TensorProduct.tmul_mul_tmul,
    pow_add, pow_add]
  congr 1 <;> ring

/-- Blocks of distinct pairs of primitive vectors are orthogonal for the degree pairing in
complementary degrees, on monomials. -/
private theorem deg_blockMap_mul_blockMap_monomial_of_ne
    (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥) (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hv₁ : ∀ i, 2 * i ≤ r₁ → Pairwise fun j j' ↦ form ℓ₁ deg₁ r₁ i (v₁ i j) (v₁ i j') = 0)
    (hv₂ : ∀ i, 2 * i ≤ r₂ → Pairwise fun j j' ↦ form ℓ₂ deg₂ r₂ i (v₂ i j) (v₂ i j') = 0)
    {k k' : (Σ i, ι₁ i) × (Σ i, ι₂ i)} (hkk' : k ≠ k') (hk₁ : 2 * k.1.1 ≤ r₁)
    (hk₂ : 2 * k.2.1 ≤ r₂) (hk₁' : 2 * k'.1.1 ≤ r₁) (hk₂' : 2 * k'.2.1 ≤ r₂) {α β γ δ : ℕ}
    (h : α + β + (k.1.1 + k.2.1) + (γ + δ + (k'.1.1 + k'.2.1)) = r₁ + r₂) :
    (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂)
      (blockMap v₁ v₂ k (x ^ α * y ^ β) * blockMap v₁ v₂ k' (x ^ γ * y ^ δ)) = 0 := by
  rw [blockMap_mul_blockMap_monomial, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply]
  have hm₁ := SetLike.mul_mem_graded (v₁ k.1.1 k.1.2 : G₁.piece k.1.1).property
    (v₁ k'.1.1 k'.1.2 : G₁.piece k'.1.1).property
  have hm₂ := SetLike.mul_mem_graded (v₂ k.2.1 k.2.2 : G₂.piece k.2.1).property
    (v₂ k'.2.1 k'.2.2 : G₂.piece k'.2.1).property
  rcases lt_or_ge r₁ (α + γ + (k.1.1 + k'.1.1)) with h₁ | h₁
  · rw [pow_mul_eq_zero_of_eq_bot hA₁ hm₁ h₁, map_zero, zero_mul]
  rcases lt_or_ge r₂ (β + δ + (k.2.1 + k'.2.1)) with h₂ | h₂
  · rw [pow_mul_eq_zero_of_eq_bot hA₂ hm₂ h₂, map_zero, mul_zero]
  obtain ⟨⟨p, s⟩, ⟨p', s'⟩⟩ := k
  obtain ⟨⟨q, t⟩, ⟨q', t'⟩⟩ := k'
  by_cases he : (⟨p, s⟩ : Σ i, ι₁ i) = ⟨q, t⟩
  · have he' : (⟨p', s'⟩ : Σ i, ι₂ i) ≠ ⟨q', t'⟩ := fun he' ↦ hkk' (by rw [he, he'])
    rw [deg_pow_mul_mul_eq_zero hv₂ he' hk₂ hk₂' (by dsimp at *; omega), mul_zero]
  · rw [deg_pow_mul_mul_eq_zero hv₁ he hk₁ hk₁' (by dsimp at *; omega), zero_mul]

/-- On a single block, the degree pairing in complementary degrees is the degree pairing of the
truncated algebra, scaled by `(-1) ^ (p₁ + p₂) * Q₁ (v₁, v₁) * Q₂ (v₂, v₂)`, on monomials. -/
private theorem deg_blockMap_mul_blockMap_monomial
    (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥) (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    {k : (Σ i, ι₁ i) × (Σ i, ι₂ i)} (hk₁ : 2 * k.1.1 ≤ r₁) (hk₂ : 2 * k.2.1 ≤ r₂)
    {α β γ δ : ℕ} (h : α + β + γ + δ + 2 * (k.1.1 + k.2.1) = r₁ + r₂) :
    (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂)
      (blockMap v₁ v₂ k (x ^ α * y ^ β) * blockMap v₁ v₂ k (x ^ γ * y ^ δ)) =
      ((-1) ^ (k.1.1 + k.2.1) * (form ℓ₁ deg₁ r₁ k.1.1 (v₁ k.1.1 k.1.2) (v₁ k.1.1 k.1.2) *
        form ℓ₂ deg₂ r₂ k.2.1 (v₂ k.2.1 k.2.2) (v₂ k.2.1 k.2.2))) *
        deg K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1) (x ^ α * y ^ β * (x ^ γ * y ^ δ)) := by
  rw [blockMap_mul_blockMap_monomial, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply,
    show (x : TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)) ^ α * y ^ β *
      (x ^ γ * y ^ δ) = x ^ (α + γ) * y ^ (β + δ) by ring, deg_x_pow_mul_y_pow]
  have hm₁ := SetLike.mul_mem_graded (v₁ k.1.1 k.1.2 : G₁.piece k.1.1).property
    (v₁ k.1.1 k.1.2 : G₁.piece k.1.1).property
  have hm₂ := SetLike.mul_mem_graded (v₂ k.2.1 k.2.2 : G₂.piece k.2.1).property
    (v₂ k.2.1 k.2.2 : G₂.piece k.2.1).property
  rcases lt_or_ge r₁ (α + γ + (k.1.1 + k.1.1)) with h₁ | h₁
  · rw [pow_mul_eq_zero_of_eq_bot hA₁ hm₁ h₁, map_zero, zero_mul, ite_eq_right (by omega),
      mul_zero]
  rcases lt_or_ge r₂ (β + δ + (k.2.1 + k.2.1)) with h₂ | h₂
  · rw [pow_mul_eq_zero_of_eq_bot hA₂ hm₂ h₂, map_zero, mul_zero, ite_eq_right (by omega),
      mul_zero]
  rw [deg_pow_mul_mul_eq_neg_one_pow_mul_form (r := r₁) (by omega),
    deg_pow_mul_mul_eq_neg_one_pow_mul_form (r := r₂) (by omega), ite_eq_left (by omega), pow_add]
  ring

/-- Blocks of distinct pairs of primitive vectors are orthogonal for the degree pairing in
complementary degrees. -/
private theorem deg_blockMap_mul_blockMap_of_ne
    (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥) (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hv₁ : ∀ i, 2 * i ≤ r₁ → Pairwise fun j j' ↦ form ℓ₁ deg₁ r₁ i (v₁ i j) (v₁ i j') = 0)
    (hv₂ : ∀ i, 2 * i ≤ r₂ → Pairwise fun j j' ↦ form ℓ₂ deg₂ r₂ i (v₂ i j) (v₂ i j') = 0)
    {k k' : (Σ i, ι₁ i) × (Σ i, ι₂ i)} (hkk' : k ≠ k') (hk₁ : 2 * k.1.1 ≤ r₁)
    (hk₂ : 2 * k.2.1 ≤ r₂) (hk₁' : 2 * k'.1.1 ≤ r₁) (hk₂' : 2 * k'.2.1 ≤ r₂) {m m' : ℕ}
    {t : TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)} (ht : t ∈ grading K _ _ m)
    {t' : TruncatedBivariate K (r₁ - 2 * k'.1.1) (r₂ - 2 * k'.2.1)} (ht' : t' ∈ grading K _ _ m')
    (h : m + (k.1.1 + k.2.1) + (m' + (k'.1.1 + k'.2.1)) = r₁ + r₂) :
    (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂)
      (blockMap v₁ v₂ k t * blockMap v₁ v₂ k' t') = 0 := by
  -- Both sides are bilinear in `(t, t')`, so it suffices to compare them on monomials.
  have := eq_of_mem_grading₂ (g := 0)
    (f := ((LinearMap.mul K (R₁ ⊗[K] R₂)).compr₂
      (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂)).compl₁₂
        (blockMap v₁ v₂ k) (blockMap v₁ v₂ k'))
    (fun i _ j _ ↦ by
      simpa using deg_blockMap_mul_blockMap_monomial_of_ne hA₁ hA₂ hv₁ hv₂ hkk' hk₁ hk₂ hk₁'
        hk₂' (by omega)) ht ht'
  simpa using this

/-- On a single block, the degree pairing in complementary degrees is the degree pairing of the
truncated algebra, scaled by `(-1) ^ (p₁ + p₂) * Q₁ (v₁, v₁) * Q₂ (v₂, v₂)`. -/
private theorem deg_blockMap_mul_blockMap
    (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥) (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    {k : (Σ i, ι₁ i) × (Σ i, ι₂ i)} (hk₁ : 2 * k.1.1 ≤ r₁) (hk₂ : 2 * k.2.1 ≤ r₂) {m m' : ℕ}
    {t t' : TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)} (ht : t ∈ grading K _ _ m)
    (ht' : t' ∈ grading K _ _ m') (h : m + m' + 2 * (k.1.1 + k.2.1) = r₁ + r₂) :
    (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂)
      (blockMap v₁ v₂ k t * blockMap v₁ v₂ k t') =
      ((-1) ^ (k.1.1 + k.2.1) * (form ℓ₁ deg₁ r₁ k.1.1 (v₁ k.1.1 k.1.2) (v₁ k.1.1 k.1.2) *
        form ℓ₂ deg₂ r₂ k.2.1 (v₂ k.2.1 k.2.2) (v₂ k.2.1 k.2.2))) *
        deg K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1) (t * t') := by
  -- Both sides are bilinear in `(t, t')`, so it suffices to compare them on monomials.
  have := eq_of_mem_grading₂
    (g := ((-1) ^ (k.1.1 + k.2.1) * (form ℓ₁ deg₁ r₁ k.1.1 (v₁ k.1.1 k.1.2) (v₁ k.1.1 k.1.2) *
      form ℓ₂ deg₂ r₂ k.2.1 (v₂ k.2.1 k.2.2) (v₂ k.2.1 k.2.2))) •
      (LinearMap.mul K (TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1))).compr₂
        (deg K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)))
    (f := ((LinearMap.mul K (R₁ ⊗[K] R₂)).compr₂
      (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂)).compl₁₂
        (blockMap v₁ v₂ k) (blockMap v₁ v₂ k))
    (fun i _ j _ ↦ by
      simpa using deg_blockMap_mul_blockMap_monomial (v₁ := v₁) (v₂ := v₂) (deg₁ := deg₁)
        (deg₂ := deg₂) hA₁ hA₂ hk₁ hk₂ (α := i) (β := m - i) (γ := j) (δ := m' - j)
        (by omega)) ht ht'
  simpa using this

end Pairing

section Blocks

variable {K R₁ R₂ : Type*} [CommRing K] [CommRing R₁] [CommRing R₂] [Algebra K R₁]
  [Algebra K R₂] {G₁ : InternalGrading K R₁ ℕ} {G₂ : InternalGrading K R₂ ℕ}
  [SetLike.GradedMonoid G₁.piece] [SetLike.GradedMonoid G₂.piece]
  {ℓ₁ : G₁.piece 1} {ℓ₂ : G₂.piece 1} {r₁ r₂ : ℕ}
  {ι₁ ι₂ : ℕ → Type*} [∀ i, Fintype (ι₁ i)] [∀ i, Fintype (ι₂ i)]
  {b₁ : ∀ i, Basis (ι₁ i) K (primitive ℓ₁ r₁ i)} {b₂ : ∀ i, Basis (ι₂ i) K (primitive ℓ₂ r₂ i)}

variable (r₁ r₂ ι₁ ι₂) in
/-- The blocks of degree at most `n`: pairs of indices of primitive vectors of degrees
`p₁ ≤ r₁ / 2` and `p₂ ≤ r₂ / 2` with `p₁ + p₂ ≤ n`. -/
private def blocks (n : ℕ) : Finset ((Σ i, ι₁ i) × (Σ i, ι₂ i)) :=
  (((Finset.range (r₁ / 2 + 1)).sigma fun _ ↦ Finset.univ) ×ˢ
    ((Finset.range (r₂ / 2 + 1)).sigma fun _ ↦ Finset.univ)).filter
      fun k ↦ k.1.1 + k.2.1 ≤ n

private theorem mem_blocks {n : ℕ} {k : (Σ i, ι₁ i) × (Σ i, ι₂ i)} :
    k ∈ blocks r₁ r₂ ι₁ ι₂ n ↔ 2 * k.1.1 ≤ r₁ ∧ 2 * k.2.1 ≤ r₂ ∧ k.1.1 + k.2.1 ≤ n := by
  simp only [blocks, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_univ, and_true]
  omega

/-- Every homogeneous element of degree `n` of the tensor product is a sum over the blocks of
degree at most `n` of images of elements of the complementary degrees `n - p₁ - p₂` of the
truncated algebras. -/
private theorem exists_eq_sum_blockMap (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥)
    (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hl₁ : ∀ p (hp : 2 * p ≤ r₁), Bijective (powMul ℓ₁ p (r₁ - p) (by omega)))
    (hl₂ : ∀ p (hp : 2 * p ≤ r₂), Bijective (powMul ℓ₂ p (r₂ - p) (by omega)))
    {n : ℕ} {z : R₁ ⊗[K] R₂} (hz : z ∈ (G₁.tensorProduct G₂).piece n) :
    ∃ t : ∀ k : (Σ i, ι₁ i) × (Σ i, ι₂ i), TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1),
      (∀ k, t k ∈ grading K _ _ (n - (k.1.1 + k.2.1))) ∧
        z = ∑ k ∈ blocks r₁ r₂ ι₁ ι₂ n,
          blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k (t k) := by
  set M := ⨆ k ∈ blocks r₁ r₂ ι₁ ι₂ n, (grading K _ _ (n - (k.1.1 + k.2.1))).map
    (blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k)
  have hle : (G₁.tensorProduct G₂).piece n ≤ M := by
    refine G₁.tensorProduct_piece_le_of_add_eq G₂ fun i j hij u hu w hw ↦ ?_
    have h := Submodule.apply_mem_map₂ (TensorProduct.mk K R₁ R₂)
      (mem_span_pow_mul_basis hA₁ hl₁ b₁ hu) (mem_span_pow_mul_basis hA₂ hl₂ b₂ hw)
    rw [Submodule.map₂_span_span] at h
    refine (Submodule.span_le (p := M)).mpr ?_ h
    rintro _ ⟨_, ⟨x₁, hx₁, hx₁i, rfl⟩, _, ⟨x₂, hx₂, hx₂j, rfl⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem (x₁, x₂) (Submodule.mem_iSup_of_mem
      (mem_blocks.mpr ⟨hx₁, hx₂, by dsimp; omega⟩) ⟨x ^ (i - x₁.1) * y ^ (j - x₂.1), ?_, ?_⟩)
    · have := x_pow_mul_y_pow_mem_grading (K := K) (a := r₁ - 2 * x₁.1) (b := r₂ - 2 * x₂.1)
        (i - x₁.1) (j - x₂.1)
      rwa [show i - x₁.1 + (j - x₂.1) = n - (x₁.1 + x₂.1) by omega] at this
    · rw [blockMap_x_pow_mul_y_pow]
      exact (TensorProduct.mk_apply _ _).symm
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ z).mp (hle hz)
  choose t ht hφ using fun k ↦ Submodule.mem_map.mp (μ k).property
  exact ⟨t, ht, by rw [← hμ]; exact Finset.sum_congr rfl fun k _ ↦ (hφ k).symm⟩

end Blocks

section HardLefschetz

variable {K R₁ R₂ : Type*} [Field K] [CharZero K] [CommRing R₁] [CommRing R₂] [Algebra K R₁]
  [Algebra K R₂] {G₁ : InternalGrading K R₁ ℕ} {G₂ : InternalGrading K R₂ ℕ}
  [SetLike.GradedMonoid G₁.piece] [SetLike.GradedMonoid G₂.piece]
  {ℓ₁ : G₁.piece 1} {ℓ₂ : G₂.piece 1} {r₁ r₂ : ℕ}

/-- Surjectivity in hard Lefschetz for the tensor product, given bases of the primitive subspaces
of the factors. -/
private theorem powMul_surjective_of_basis {ι₁ ι₂ : ℕ → Type*} [∀ i, Finite (ι₁ i)]
    [∀ i, Finite (ι₂ i)] (b₁ : ∀ i, Basis (ι₁ i) K (primitive ℓ₁ r₁ i))
    (b₂ : ∀ i, Basis (ι₂ i) K (primitive ℓ₂ r₂ i)) (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥)
    (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hl₁ : ∀ p (hp : 2 * p ≤ r₁), Bijective (powMul ℓ₁ p (r₁ - p) (by omega)))
    (hl₂ : ∀ p (hp : 2 * p ≤ r₂), Bijective (powMul ℓ₂ p (r₂ - p) (by omega)))
    {q : ℕ} (hq : 2 * q ≤ r₁ + r₂) :
    Surjective (powMul (tensorClass G₁ G₂ ℓ₁ ℓ₂) q (r₁ + r₂ - q) (by omega)) := by
  have := fun i ↦ Fintype.ofFinite (ι₁ i)
  have := fun i ↦ Fintype.ofFinite (ι₂ i)
  rintro ⟨w, hw⟩
  obtain ⟨t, ht, rfl⟩ := exists_eq_sum_blockMap (b₁ := b₁) (b₂ := b₂) hA₁ hA₂ hl₁ hl₂ hw
  -- On each block of degree at most `q`, hard Lefschetz for the truncated algebra gives a preimage.
  have hpre (k : (Σ i, ι₁ i) × (Σ i, ι₂ i)) : ∃ u ∈ grading K _ _ (q - (k.1.1 + k.2.1)),
      k ∈ blocks r₁ r₂ ι₁ ι₂ q → (x + y) ^ (r₁ + r₂ - 2 * q) * u = t k := by
    by_cases hk : k ∈ blocks r₁ r₂ ι₁ ι₂ q
    · obtain ⟨h₁, h₂, h₃⟩ := mem_blocks.mp hk
      have hb := TruncatedBivariate.powMul_bijective (K := K) (a := r₁ - 2 * k.1.1)
        (b := r₂ - 2 * k.2.1) (q := q - (k.1.1 + k.2.1)) (by omega)
      obtain ⟨u, hu⟩ := hb.2 ⟨t k, by
        rw [show r₁ - 2 * k.1.1 + (r₂ - 2 * k.2.1) - (q - (k.1.1 + k.2.1)) =
          r₁ + r₂ - q - (k.1.1 + k.2.1) by omega]
        exact ht k⟩
      refine ⟨u, u.property, fun _ ↦ ?_⟩
      have hu' := congrArg Subtype.val hu
      rwa [coe_powMul, coe_lefschetzClass, show r₁ - 2 * k.1.1 + (r₂ - 2 * k.2.1) -
        (q - (k.1.1 + k.2.1)) - (q - (k.1.1 + k.2.1)) = r₁ + r₂ - 2 * q by omega] at hu'
    · exact ⟨0, zero_mem _, fun h ↦ absurd h hk⟩
  choose u hu hut using hpre
  refine ⟨⟨∑ k ∈ blocks r₁ r₂ ι₁ ι₂ q, blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k (u k),
    sum_mem fun k hk ↦ ?_⟩, Subtype.ext ?_⟩
  · have hm := blockMap_mem (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k (hu k)
    rwa [Nat.sub_add_cancel (mem_blocks.mp hk).2.2] at hm
  rw [coe_powMul_lefschetz, Finset.mul_sum]
  dsimp only
  have hsub : blocks r₁ r₂ ι₁ ι₂ q ⊆ blocks r₁ r₂ ι₁ ι₂ (r₁ + r₂ - q) := fun k hk ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := mem_blocks.mp hk
    exact mem_blocks.mpr ⟨h₁, h₂, by omega⟩
  -- The blocks of degree above `q` contribute nothing in degree `r₁ + r₂ - q`.
  rw [← Finset.sum_subset hsub fun k hk hk' ↦ ?_]
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [← blockMap_add_pow_mul, hut k hk]
  obtain ⟨h₁, h₂, -⟩ := mem_blocks.mp hk
  have h₄ : q < k.1.1 + k.2.1 := by
    by_contra h₄
    exact hk' (mem_blocks.mpr ⟨h₁, h₂, by omega⟩)
  have htk := ht k
  rw [grading_eq_bot_of_lt (by omega), Submodule.mem_bot] at htk
  rw [htk, map_zero]

variable [∀ n, FiniteDimensional K (G₁.piece n)] [∀ n, FiniteDimensional K (G₂.piece n)]

omit [CharZero K] in
/-- Under hard Lefschetz for the factors, the pieces of the tensor product of complementary total
degrees `q` and `r₁ + r₂ - q` have the same dimension. -/
private theorem finrank_tensorProduct_piece_sub
    (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥) (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hl₁ : ∀ p (hp : 2 * p ≤ r₁), Bijective (powMul ℓ₁ p (r₁ - p) (by omega)))
    (hl₂ : ∀ p (hp : 2 * p ≤ r₂), Bijective (powMul ℓ₂ p (r₂ - p) (by omega)))
    {q : ℕ} (hq : q ≤ r₁ + r₂) :
    finrank K ((G₁.tensorProduct G₂).piece q) =
      finrank K ((G₁.tensorProduct G₂).piece (r₁ + r₂ - q)) := by
  have hle₁ (i : ℕ) (h : finrank K (G₁.piece i) ≠ 0) : i ≤ r₁ := by
    by_contra hi
    exact h (by rw [hA₁ i (by omega), finrank_bot])
  have hle₂ (j : ℕ) (h : finrank K (G₂.piece j) ≠ 0) : j ≤ r₂ := by
    by_contra hj
    exact h (by rw [hA₂ j (by omega), finrank_bot])
  rw [G₁.finrank_tensorProduct_piece G₂, G₁.finrank_tensorProduct_piece G₂]
  -- Reflect the nonzero terms by `(i, j) ↦ (r₁ - i, r₂ - j)`.
  refine Finset.sum_bij_ne_zero (fun ij _ _ ↦ (r₁ - ij.1, r₂ - ij.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    have := hle₁ i h₁
    have := hle₂ j h₂
    rw [Finset.mem_antidiagonal] at hij ⊢
    dsimp only at hij ⊢
    omega
  · rintro ⟨i, j⟩ - hne ⟨i', j'⟩ - hne' h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨h₁', h₂'⟩ := mul_ne_zero_iff.mp hne'
    have := hle₁ i h₁
    have := hle₂ j h₂
    have := hle₁ i' h₁'
    have := hle₂ j' h₂'
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨i, j⟩ hij hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    have hi := hle₁ i h₁
    have hj := hle₂ j h₂
    rw [Finset.mem_antidiagonal] at hij
    dsimp only at hij h₁ h₂ ⊢
    refine ⟨(r₁ - i, r₂ - j), Finset.mem_antidiagonal.mpr (by dsimp only; omega), ?_, ?_⟩
    · rw [finrank_sub_eq_of_powMul_bijective hl₁ hi, finrank_sub_eq_of_powMul_bijective hl₂ hj]
      exact hne
    · simp only [Prod.mk.injEq]
      omega
  · rintro ⟨i, j⟩ - hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    rw [finrank_sub_eq_of_powMul_bijective hl₁ (hle₁ i h₁),
      finrank_sub_eq_of_powMul_bijective hl₂ (hle₂ j h₂)]

/-- **Hard Lefschetz for a tensor product** (Adiprasito–Huh–Katz, Proposition 7.7). Let `R₁` and
`R₂` be graded algebras over a field of characteristic zero with finite-dimensional pieces,
vanishing above the top degrees `r₁` and `r₂`, whose degree-one classes `ℓ₁` and `ℓ₂` satisfy hard
Lefschetz in all degrees up to the middle. Then on the tensor product, graded by total degree, for
`2 * q ≤ r₁ + r₂`, multiplication by `(ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂) ^ (r₁ + r₂ - 2 * q)` maps the piece of
total degree `q` bijectively onto the piece of total degree `r₁ + r₂ - q`. -/
theorem powMul_bijective_tensorProduct (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥)
    (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hl₁ : ∀ p (hp : 2 * p ≤ r₁), Bijective (powMul ℓ₁ p (r₁ - p) (by omega)))
    (hl₂ : ∀ p (hp : 2 * p ≤ r₂), Bijective (powMul ℓ₂ p (r₂ - p) (by omega)))
    {q : ℕ} (hq : 2 * q ≤ r₁ + r₂) :
    Bijective (powMul (tensorClass G₁ G₂ ℓ₁ ℓ₂) q (r₁ + r₂ - q) (by omega)) := by
  have := G₁.moduleFinite_of_piece_eq_bot (Finset.range (r₁ + 1)) fun p hp ↦
    hA₁ p (by simpa using hp)
  have := G₂.moduleFinite_of_piece_eq_bot (Finset.range (r₂ + 1)) fun p hp ↦
    hA₂ p (by simpa using hp)
  -- The pieces are vector spaces, so their primitive subspaces have finite bases.
  have := fun i ↦ Free.of_basis (Basis.ofVectorSpace K (primitive ℓ₁ r₁ i))
  have := fun i ↦ Free.of_basis (Basis.ofVectorSpace K (primitive ℓ₂ r₂ i))
  have hs := powMul_surjective_of_basis (fun i ↦ finBasis K (primitive ℓ₁ r₁ i))
    (fun i ↦ finBasis K (primitive ℓ₂ r₂ i)) hA₁ hA₂ hl₁ hl₂ hq
  -- A surjection between spaces of the same finite dimension is bijective.
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_tensorProduct_piece_sub hA₁ hA₂ hl₁ hl₂ (by omega))).mpr hs, hs⟩

end HardLefschetz

section HodgeRiemann

variable {K R₁ R₂ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CommRing R₁]
  [CommRing R₂] [Algebra K R₁] [Algebra K R₂] {G₁ : InternalGrading K R₁ ℕ}
  {G₂ : InternalGrading K R₂ ℕ} [SetLike.GradedMonoid G₁.piece] [SetLike.GradedMonoid G₂.piece]
  {ℓ₁ : G₁.piece 1} {ℓ₂ : G₂.piece 1} {deg₁ : R₁ →ₗ[K] K} {deg₂ : R₂ →ₗ[K] K} {r₁ r₂ : ℕ}
  {ι₁ ι₂ : ℕ → Type*} [∀ i, Fintype (ι₁ i)] [∀ i, Fintype (ι₂ i)]
  {b₁ : ∀ i, Basis (ι₁ i) K (primitive ℓ₁ r₁ i)} {b₂ : ∀ i, Basis (ι₂ i) K (primitive ℓ₂ r₂ i)}

omit [SetLike.GradedMonoid G₁.piece] [SetLike.GradedMonoid G₂.piece] in
/-- The scale factor `Q₁ (b₁, b₁) * Q₂ (b₂, b₂)` of a block is positive under the Hodge–Riemann
relations of the two factors. -/
private theorem form_mul_form_pos
    (hr₁ : ∀ p, 2 * p ≤ r₁ →
      ((form ℓ₁ deg₁ r₁ p).toQuadraticMap.restrict (primitive ℓ₁ r₁ p)).PosDef)
    (hr₂ : ∀ p, 2 * p ≤ r₂ →
      ((form ℓ₂ deg₂ r₂ p).toQuadraticMap.restrict (primitive ℓ₂ r₂ p)).PosDef)
    {n : ℕ} {k : (Σ i, ι₁ i) × (Σ i, ι₂ i)} (hk : k ∈ blocks r₁ r₂ ι₁ ι₂ n) :
    0 < form ℓ₁ deg₁ r₁ k.1.1 (b₁ k.1.1 k.1.2) (b₁ k.1.1 k.1.2) *
      form ℓ₂ deg₂ r₂ k.2.1 (b₂ k.2.1 k.2.2) (b₂ k.2.1 k.2.2) := by
  obtain ⟨h₁, h₂, -⟩ := mem_blocks.mp hk
  exact mul_pos (by simpa using hr₁ _ h₁ _ ((b₁ k.1.1).ne_zero k.1.2))
    (by simpa using hr₂ _ h₂ _ ((b₂ k.2.1).ne_zero k.2.2))


/-- The images of the blocks of degree at most `n` in degree `n` are linearly independent: if a
sum of images of elements of the degrees `n - p₁ - p₂` vanishes, so does each element. -/
private theorem eq_zero_of_sum_blockMap_eq_zero (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥)
    (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hv₁ : ∀ i, 2 * i ≤ r₁ → Pairwise fun j j' ↦ form ℓ₁ deg₁ r₁ i (b₁ i j) (b₁ i j') = 0)
    (hv₂ : ∀ i, 2 * i ≤ r₂ → Pairwise fun j j' ↦ form ℓ₂ deg₂ r₂ i (b₂ i j) (b₂ i j') = 0)
    (hr₁ : ∀ p, 2 * p ≤ r₁ →
      ((form ℓ₁ deg₁ r₁ p).toQuadraticMap.restrict (primitive ℓ₁ r₁ p)).PosDef)
    (hr₂ : ∀ p, 2 * p ≤ r₂ →
      ((form ℓ₂ deg₂ r₂ p).toQuadraticMap.restrict (primitive ℓ₂ r₂ p)).PosDef)
    {n : ℕ} {S : Finset ((Σ i, ι₁ i) × (Σ i, ι₂ i))} (hS : S ⊆ blocks r₁ r₂ ι₁ ι₂ n)
    {w : ∀ k : (Σ i, ι₁ i) × (Σ i, ι₂ i), TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)}
    (hw : ∀ k ∈ S, w k ∈ grading K _ _ (n - (k.1.1 + k.2.1)))
    (h : ∑ k ∈ S, blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k (w k) = 0)
    {k₀ : (Σ i, ι₁ i) × (Σ i, ι₂ i)} (hk₀ : k₀ ∈ S) : w k₀ = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_blocks.mp (hS hk₀)
  refine eq_zero_of_forall_deg_mul_eq_zero (hw k₀ hk₀) fun u hu ↦ ?_
  rcases lt_or_ge (r₁ - 2 * k₀.1.1 + (r₂ - 2 * k₀.2.1)) (n - (k₀.1.1 + k₀.2.1)) with hn | hn
  · have hw₀ := hw k₀ hk₀
    rw [grading_eq_bot_of_lt hn, Submodule.mem_bot] at hw₀
    rw [hw₀, zero_mul, map_zero]
  have key := congrArg ((LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂) ∘ₗ
    LinearMap.mulRight K (blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k₀ u)) h
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem k₀ hk₀ fun k hk hne ↦ by
    obtain ⟨h₁', h₂', h₃'⟩ := mem_blocks.mp (hS hk)
    simpa using deg_blockMap_mul_blockMap_of_ne hA₁ hA₂ hv₁ hv₂ hne h₁' h₂' h₁ h₂ (hw k hk) hu
      (by omega)] at key
  have hd := deg_blockMap_mul_blockMap (deg₁ := deg₁) (deg₂ := deg₂) (v₁ := fun i ↦ ⇑(b₁ i))
    (v₂ := fun i ↦ ⇑(b₂ i)) hA₁ hA₂ h₁ h₂ (hw k₀ hk₀) hu (by omega)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at key hd
  rw [hd] at key
  have hc := form_mul_form_pos (b₁ := b₁) (b₂ := b₂) hr₁ hr₂ (hS hk₀)
  exact (mul_eq_zero.mp key).resolve_left
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc.ne')


/-- The signed form of the tensor product on a sum of images of blocks of degree at most `q` is
the sum of the signed forms of the truncated algebras, scaled by the factors of the blocks. -/
private theorem form_sum_blockMap (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥)
    (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hv₁ : ∀ i, 2 * i ≤ r₁ → Pairwise fun j j' ↦ form ℓ₁ deg₁ r₁ i (b₁ i j) (b₁ i j') = 0)
    (hv₂ : ∀ i, 2 * i ≤ r₂ → Pairwise fun j j' ↦ form ℓ₂ deg₂ r₂ i (b₂ i j) (b₂ i j') = 0)
    {q : ℕ} (hq : 2 * q ≤ r₁ + r₂)
    {t : ∀ k : (Σ i, ι₁ i) × (Σ i, ι₂ i), TruncatedBivariate K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)}
    (ht : ∀ k, t k ∈ grading K _ _ (q - (k.1.1 + k.2.1)))
    (hz : ∑ k ∈ blocks r₁ r₂ ι₁ ι₂ q, blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k (t k) ∈
      (G₁.tensorProduct G₂).piece q) :
    form (tensorClass G₁ G₂ ℓ₁ ℓ₂) (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂) (r₁ + r₂) q
      ⟨_, hz⟩ ⟨_, hz⟩ = ∑ k ∈ blocks r₁ r₂ ι₁ ι₂ q,
        (form ℓ₁ deg₁ r₁ k.1.1 (b₁ k.1.1 k.1.2) (b₁ k.1.1 k.1.2) *
          form ℓ₂ deg₂ r₂ k.2.1 (b₂ k.2.1 k.2.2) (b₂ k.2.1 k.2.2)) *
        form (lefschetzClass K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)) (deg K _ _)
          (r₁ - 2 * k.1.1 + (r₂ - 2 * k.2.1)) (q - (k.1.1 + k.2.1)) ⟨t k, ht k⟩ ⟨t k, ht k⟩ := by
  have hℓ : (tensorClass G₁ G₂ ℓ₁ ℓ₂ : R₁ ⊗[K] R₂) ^ (r₁ + r₂ - 2 * q) *
      ∑ k ∈ blocks r₁ r₂ ι₁ ι₂ q, blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k (t k) =
      ∑ k ∈ blocks r₁ r₂ ι₁ ι₂ q, blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k
        ((x + y) ^ (r₁ + r₂ - 2 * q) * t k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (blockMap_add_pow_mul _ _ k _ _).symm
  rw [form_apply, ← mul_assoc, hℓ, Finset.sum_mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := mem_blocks.mp hk
  have hu := x_add_y_pow_mul_mem_grading (ht k) (r₁ + r₂ - 2 * q)
  -- The blocks other than `k` pair to zero with the block `k`.
  have hoff : ∀ k' ∈ blocks r₁ r₂ ι₁ ι₂ q, k' ≠ k →
      (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂)
        (blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k ((x + y) ^ (r₁ + r₂ - 2 * q) * t k) *
          blockMap (fun i ↦ ⇑(b₁ i)) (fun i ↦ ⇑(b₂ i)) k' (t k')) = 0 := fun k' hk' hne ↦ by
    obtain ⟨h₁', h₂', h₃'⟩ := mem_blocks.mp hk'
    exact deg_blockMap_mul_blockMap_of_ne hA₁ hA₂ hv₁ hv₂ hne.symm h₁ h₂ h₁' h₂' hu (ht k')
      (by omega)
  -- On the block `k`, the pairing is the scaled degree pairing of the truncated algebra.
  have hdiag := deg_blockMap_mul_blockMap (deg₁ := deg₁) (deg₂ := deg₂)
    (v₁ := fun i ↦ ⇑(b₁ i)) (v₂ := fun i ↦ ⇑(b₂ i)) hA₁ hA₂ h₁ h₂ hu (ht k) (by omega)
  have hform : form (lefschetzClass K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)) (deg K _ _)
      (r₁ - 2 * k.1.1 + (r₂ - 2 * k.2.1)) (q - (k.1.1 + k.2.1)) ⟨t k, ht k⟩ ⟨t k, ht k⟩ =
      (-1) ^ (q - (k.1.1 + k.2.1)) * deg K _ _ ((x + y) ^ (r₁ + r₂ - 2 * q) * t k * t k) := by
    rw [form_apply, coe_lefschetzClass, mul_assoc, show r₁ - 2 * k.1.1 + (r₂ - 2 * k.2.1) -
      2 * (q - (k.1.1 + k.2.1)) = r₁ + r₂ - 2 * q by omega]
  have hsign : (-1 : K) ^ q = (-1) ^ (q - (k.1.1 + k.2.1)) * (-1) ^ (k.1.1 + k.2.1) := by
    rw [← pow_add, Nat.sub_add_cancel h₃]
  have hs : ((-1 : K) ^ (k.1.1 + k.2.1)) * (-1) ^ (k.1.1 + k.2.1) = 1 := by
    rw [← mul_pow]
    simp
  rw [map_sum, Finset.sum_eq_single_of_mem k hk hoff, hdiag, hform, hsign]
  linear_combination (form ℓ₁ deg₁ r₁ k.1.1 (b₁ k.1.1 k.1.2) (b₁ k.1.1 k.1.2) *
    form ℓ₂ deg₂ r₂ k.2.1 (b₂ k.2.1 k.2.2) (b₂ k.2.1 k.2.2) *
    (-1) ^ (q - (k.1.1 + k.2.1)) * deg K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)
      ((x + y) ^ (r₁ + r₂ - 2 * q) * t k * t k)) * hs

omit [∀ i, Fintype (ι₁ i)] [∀ i, Fintype (ι₂ i)] in
/-- The Hodge–Riemann relations for the tensor product, given orthogonal bases of the primitive
subspaces of the factors. -/
private theorem posDef_restrict_primitive_of_basis [∀ i, Finite (ι₁ i)] [∀ i, Finite (ι₂ i)]
    (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥)
    (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hl₁ : ∀ p (hp : 2 * p ≤ r₁), Bijective (powMul ℓ₁ p (r₁ - p) (by omega)))
    (hl₂ : ∀ p (hp : 2 * p ≤ r₂), Bijective (powMul ℓ₂ p (r₂ - p) (by omega)))
    (hv₁ : ∀ i, 2 * i ≤ r₁ → Pairwise fun j j' ↦ form ℓ₁ deg₁ r₁ i (b₁ i j) (b₁ i j') = 0)
    (hv₂ : ∀ i, 2 * i ≤ r₂ → Pairwise fun j j' ↦ form ℓ₂ deg₂ r₂ i (b₂ i j) (b₂ i j') = 0)
    (hr₁ : ∀ p, 2 * p ≤ r₁ →
      ((form ℓ₁ deg₁ r₁ p).toQuadraticMap.restrict (primitive ℓ₁ r₁ p)).PosDef)
    (hr₂ : ∀ p, 2 * p ≤ r₂ →
      ((form ℓ₂ deg₂ r₂ p).toQuadraticMap.restrict (primitive ℓ₂ r₂ p)).PosDef)
    {q : ℕ} (hq : 2 * q ≤ r₁ + r₂) :
    ((form (tensorClass G₁ G₂ ℓ₁ ℓ₂) (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂)
      (r₁ + r₂) q).toQuadraticMap.restrict
        (primitive (tensorClass G₁ G₂ ℓ₁ ℓ₂) (r₁ + r₂) q)).PosDef := by
  have := fun i ↦ Fintype.ofFinite (ι₁ i)
  have := fun i ↦ Fintype.ofFinite (ι₂ i)
  rintro ⟨⟨z, hzq⟩, hzp⟩ hz₀
  obtain ⟨t, ht, rfl⟩ := exists_eq_sum_blockMap (b₁ := b₁) (b₂ := b₂) hA₁ hA₂ hl₁ hl₂ hzq
  -- The components of a primitive vector are primitive in the truncated algebras.
  have hprim (k) (hk : k ∈ blocks r₁ r₂ ι₁ ι₂ q) :
      (⟨t k, ht k⟩ : grading K _ _ (q - (k.1.1 + k.2.1))) ∈ primitive
        (lefschetzClass K (r₁ - 2 * k.1.1) (r₂ - 2 * k.2.1)) (r₁ - 2 * k.1.1 + (r₂ - 2 * k.2.1))
        (q - (k.1.1 + k.2.1)) := by
    obtain ⟨h₁, h₂, h₃⟩ := mem_blocks.mp hk
    rw [mem_primitive_iff, coe_lefschetzClass, show r₁ - 2 * k.1.1 + (r₂ - 2 * k.2.1) -
      2 * (q - (k.1.1 + k.2.1)) + 1 = r₁ + r₂ - 2 * q + 1 by omega]
    refine eq_zero_of_sum_blockMap_eq_zero (n := q + (r₁ + r₂ - 2 * q + 1))
      (w := fun k ↦ (x + y) ^ (r₁ + r₂ - 2 * q + 1) * t k) hA₁ hA₂ hv₁ hv₂ hr₁ hr₂
      (fun k hk ↦ ?_) (fun k hk ↦ ?_) ?_ hk
    · obtain ⟨h₁, h₂, h₃⟩ := mem_blocks.mp hk
      exact mem_blocks.mpr ⟨h₁, h₂, by omega⟩
    · obtain ⟨-, -, h₃⟩ := mem_blocks.mp hk
      have hu := x_add_y_pow_mul_mem_grading (ht k) (r₁ + r₂ - 2 * q + 1)
      rwa [show q - (k.1.1 + k.2.1) + (r₁ + r₂ - 2 * q + 1) =
        q + (r₁ + r₂ - 2 * q + 1) - (k.1.1 + k.2.1) by omega] at hu
    · have h := mem_primitive_iff.mp hzp
      rw [coe_tensorClass, Finset.mul_sum] at h
      rw [← h]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [blockMap_add_pow_mul, coe_tensorClass]
  -- The Hodge–Riemann relations for the truncated algebra of each block.
  have hP (k) (hk : k ∈ blocks r₁ r₂ ι₁ ι₂ q) :=
    TruncatedBivariate.posDef_restrict_primitive (K := K) (a := r₁ - 2 * k.1.1)
      (b := r₂ - 2 * k.2.1) (q := q - (k.1.1 + k.2.1)) (by have := mem_blocks.mp hk; omega)
  simp only [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply]
  rw [form_sum_blockMap hA₁ hA₂ hv₁ hv₂ hq ht hzq]
  obtain ⟨k, hk, htk⟩ : ∃ k ∈ blocks r₁ r₂ ι₁ ι₂ q, t k ≠ 0 := by
    by_contra! hall
    refine hz₀ (Subtype.ext (Subtype.ext ?_))
    simp only [ZeroMemClass.coe_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [hall k hk, map_zero]
  exact Finset.sum_pos' (fun k hk ↦ mul_nonneg (form_mul_form_pos hr₁ hr₂ hk).le
      (by simpa using (hP k hk).nonneg ⟨_, hprim k hk⟩))
    ⟨k, hk, mul_pos (form_mul_form_pos hr₁ hr₂ hk)
      (by simpa using hP k hk ⟨_, hprim k hk⟩ (by simpa using htk))⟩

variable [∀ n, FiniteDimensional K (G₁.piece n)] [∀ n, FiniteDimensional K (G₂.piece n)]

/-- **The Hodge–Riemann relations for a tensor product** (Adiprasito–Huh–Katz, Proposition 7.7).
Let `R₁` and `R₂` be graded algebras over a linearly ordered field with finite-dimensional pieces,
vanishing above the top degrees `r₁` and `r₂`, whose degree-one classes `ℓ₁` and `ℓ₂` satisfy hard
Lefschetz and the Hodge–Riemann relations for the degree functionals `deg₁` and `deg₂` in all
degrees up to the middle. Then on the tensor product, graded by total degree, the class
`ℓ₁ ⊗ 1 + 1 ⊗ ℓ₂` satisfies the Hodge–Riemann relations for the degree functional `deg₁ ⊗ deg₂`
and the top degree `r₁ + r₂`: for `2 * q ≤ r₁ + r₂`, the signed form of degree `q` is positive
definite on the primitive subspace. -/
theorem posDef_restrict_primitive_tensorProduct (hA₁ : ∀ n, r₁ < n → G₁.piece n = ⊥)
    (hA₂ : ∀ n, r₂ < n → G₂.piece n = ⊥)
    (hl₁ : ∀ p (hp : 2 * p ≤ r₁), Bijective (powMul ℓ₁ p (r₁ - p) (by omega)))
    (hl₂ : ∀ p (hp : 2 * p ≤ r₂), Bijective (powMul ℓ₂ p (r₂ - p) (by omega)))
    (hr₁ : ∀ p, 2 * p ≤ r₁ →
      ((form ℓ₁ deg₁ r₁ p).toQuadraticMap.restrict (primitive ℓ₁ r₁ p)).PosDef)
    (hr₂ : ∀ p, 2 * p ≤ r₂ →
      ((form ℓ₂ deg₂ r₂ p).toQuadraticMap.restrict (primitive ℓ₂ r₂ p)).PosDef)
    {q : ℕ} (hq : 2 * q ≤ r₁ + r₂) :
    ((form (tensorClass G₁ G₂ ℓ₁ ℓ₂) (LinearMap.mul' K K ∘ₗ TensorProduct.map deg₁ deg₂)
      (r₁ + r₂) q).toQuadraticMap.restrict
        (primitive (tensorClass G₁ G₂ ℓ₁ ℓ₂) (r₁ + r₂) q)).PosDef := by
  choose b₁ hb₁ using fun i ↦ exists_orthogonal_basis_primitive ℓ₁ deg₁ r₁ i
  choose b₂ hb₂ using fun i ↦ exists_orthogonal_basis_primitive ℓ₂ deg₂ r₂ i
  exact posDef_restrict_primitive_of_basis (b₁ := b₁) (b₂ := b₂) hA₁ hA₂ hl₁ hl₂
    (fun i _ ↦ hb₁ i) (fun i _ ↦ hb₂ i) hr₁ hr₂ hq

end HodgeRiemann

end TauCeti.Lefschetz
