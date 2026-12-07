/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# The power sums and the Hall inner product on the symmetric functions

The power-sum products `p_μ` of the partitions `μ` of `n` are orthogonal for the Hall inner product
`TauCeti.stableHallInner R n` on the symmetric functions of degree `n`: `⟨p_μ, p_ν⟩ = z_μ δ_(μν)`,
where `z_μ` is the order of the centralizer of a permutation of cycle type `μ` (`TauCeti.zPart`).
In `n` variables this is `TauCeti.hallInner_psumPart`, which rests on the character table of the
symmetric group; it passes to the symmetric functions because projection to an alphabet of `n`
letters is an isometry (`TauCeti.hallInner_stableSymmetricProj`).

Over a `ℚ`-algebra the families `z_μ⁻¹ p_μ` and `p_μ` are therefore dual for the Hall inner
product, and the dual-basis criterion (`TauCeti.sum_tmul_eq_stableCauchy_iff_stableHallInner`)
expands the Cauchy element in the power sums: `Cₙ = ∑_μ z_μ⁻¹ p_μ ⊗ p_μ`. Its reproducing property
then expands every symmetric function in the power sums, `f = ∑_μ z_μ⁻¹ ⟨f, p_μ⟩ p_μ`. Applying
`id ⊗ ω`, with `ω(p_μ) = ε_μ p_μ` for `ε_μ = (-1)^(n - ℓ(μ))`, expands the dual Cauchy element:
`C′ₙ = ∑_μ ε_μ z_μ⁻¹ p_μ ⊗ p_μ`.

The pairing of a power sum with a Schur function is a character value, `⟨p_ρ, s_μ⟩ = χ^μ(ρ)`
(Frobenius's formula). Since `hₙ = s_((n))` and `eₙ = s_((1ⁿ))` are the Schur functions of the
trivial and the sign character, `⟨hₙ, p_ρ⟩ = 1` and `⟨eₙ, p_ρ⟩ = ε_ρ = (-1)^(n - ℓ(ρ))`, which
gives the power-sum expansions `hₙ = ∑_μ z_μ⁻¹ p_μ` and `eₙ = ∑_μ ε_μ z_μ⁻¹ p_μ` over a `ℚ`-algebra.

## Main results

* `TauCeti.stableHallInner_stablePsumPart`: **the power sums are orthogonal**,
  `⟨p_μ, p_ν⟩ = z_μ δ_(μν)`.
* `TauCeti.stableCauchy_eq_sum_smul_stablePsumPart_tmul`: over a `ℚ`-algebra, **the power-sum
  form of the Cauchy element** `Cₙ = ∑_μ z_μ⁻¹ p_μ ⊗ p_μ`.
* `TauCeti.stableDualCauchy_eq_sum_smul_stablePsumPart_tmul`: over a `ℚ`-algebra, **the power-sum
  form of the dual Cauchy element** `C′ₙ = ∑_μ ε_μ z_μ⁻¹ p_μ ⊗ p_μ`.
* `TauCeti.eq_sum_smul_stablePsumPart`: over a `ℚ`-algebra, `f = ∑_μ z_μ⁻¹ ⟨f, p_μ⟩ p_μ`.
* `TauCeti.stableHallInner_stablePsumPart_stableSchur`: Frobenius's formula `⟨p_ρ, s_μ⟩ = χ^μ(ρ)`.
* `TauCeti.stableHallInner_stableHsymm_stablePsumPart`,
  `TauCeti.stableHallInner_stableEsymm_stablePsumPart`: `⟨hₙ, p_ρ⟩ = 1` and
  `⟨eₙ, p_ρ⟩ = (-1)^(n - ℓ(ρ))`.
* `TauCeti.stableHsymm_eq_sum_smul_stablePsumPart`,
  `TauCeti.stableEsymm_eq_sum_smul_stablePsumPart`: over a `ℚ`-algebra, **the power-sum
  expansions** `hₙ = ∑_μ z_μ⁻¹ p_μ` and `eₙ = ∑_μ ε_μ z_μ⁻¹ p_μ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: the expansions (2.14) and (2.14') of `hₙ` and `eₙ` in the power sums; Section 4: the
  orthogonality (4.7) of the power sums, and the power-sum forms (4.1) and (4.1′) of the Cauchy
  kernel and the dual Cauchy kernel; Section 7: Frobenius's formula (7.8).
-/

public section

namespace TauCeti

open MvPolynomial TensorProduct

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The power sums are orthogonal for the Hall inner product**: `⟨p_μ, p_ν⟩ = z_μ δ_(μν)` for
the power-sum products of partitions of `n`, where `z_μ = ∏ᵢ i^(mᵢ) mᵢ!` is the order of the
centralizer of a permutation of cycle type `μ` (`TauCeti.zPart`). This holds over every commutative
ring. -/
@[simp]
theorem stableHallInner_stablePsumPart (μ ν : n.Partition) :
    stableHallInner R n (stablePsumPart R μ) (stablePsumPart R ν) =
      if μ = ν then (zPart μ : R) else 0 := by
  have h (ρ : n.Partition) : stableSymmetricProj R n n (stablePsumPart R ρ) =
      ⟨psumPart (Fin n) R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stablePsumPart R ρ n)
  rw [← hallInner_stableSymmetricProj le_rfl, h, h, hallInner_psumPart (by simp)]

/-- **The power-sum form of the Cauchy element**: over a `ℚ`-algebra,
`Cₙ = ∑_{μ ⊢ n} z_μ⁻¹ p_μ ⊗ p_μ`, since the families `z_μ⁻¹ p_μ` and `p_μ` are dual for the Hall
inner product. Over `𝔽₂` the coefficient `z_((2))⁻¹ = 1/2` has no meaning. -/
theorem stableCauchy_eq_sum_smul_stablePsumPart_tmul [Algebra ℚ R] :
    stableCauchy R n = ∑ μ : n.Partition,
      algebraMap ℚ R (zPart μ : ℚ)⁻¹ • (stablePsumPart R μ ⊗ₜ[R] stablePsumPart R μ) := by
  simp_rw [smul_tmul']
  refine ((sum_tmul_eq_stableCauchy_iff_stableHallInner _ _).mpr fun μ ν => ?_).symm
  rw [LinearMap.map_smul₂, stableHallInner_stablePsumPart]
  split_ifs <;>
    simp [← Algebra.smul_def, inv_smul_eq_iff₀, Nat.cast_smul_eq_nsmul, (zPart_pos μ).ne']

/-- **The power-sum form of the dual Cauchy element**: over a `ℚ`-algebra,
`C′ₙ = ∑_{μ ⊢ n} ε_μ z_μ⁻¹ p_μ ⊗ p_μ` with the sign `ε_μ = (-1)^(n - ℓ(μ))`, the image of
`Cₙ = ∑_μ z_μ⁻¹ p_μ ⊗ p_μ` under `id ⊗ ω`, since `ω(p_μ) = ε_μ p_μ`. -/
theorem stableDualCauchy_eq_sum_smul_stablePsumPart_tmul [Algebra ℚ R] :
    stableDualCauchy R n = ∑ μ : n.Partition,
      ((-1 : R) ^ (n - μ.parts.card) * algebraMap ℚ R (zPart μ : ℚ)⁻¹) •
        (stablePsumPart R μ ⊗ₜ[R] stablePsumPart R μ) := by
  rw [← lTensor_stableOmega_stableCauchy, stableCauchy_eq_sum_smul_stablePsumPart_tmul]
  simp [tmul_smul, mul_smul, smul_comm ((-1 : R) ^ _)]

/-- **Frobenius's formula in the symmetric functions**: `⟨p_ρ, s_μ⟩ = χ^μ(ρ)`, the value of the
irreducible character of `Sₙ` indexed by `μ` on the permutations of cycle type `ρ`, over every
commutative ring. Read in the Schur basis, it says `p_ρ = ∑_μ χ^μ(ρ) s_μ`. -/
theorem stableHallInner_stablePsumPart_stableSchur (ρ μ : n.Partition) :
    stableHallInner R n (stablePsumPart R ρ) (stableSchur R μ) = spechtCharValue μ ρ := by
  have hμ : μ.parts.card ≤ Fintype.card (Fin n) := by simpa using μ.card_parts_le
  have hp : stableSymmetricProj R n n (stablePsumPart R ρ) =
      ⟨psumPart (Fin n) R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stablePsumPart R ρ n)
  have hs : stableSymmetricProj R n n (stableSchur R μ) = schurPolyBasis (Fin n) R n ⟨μ, hμ⟩ :=
    Subtype.ext (by rw [coe_stableSymmetricProj_stableSchur, coe_schurPolyBasis])
  rw [← hallInner_stableSymmetricProj le_rfl, hp, hs, hallInner_psumPart_schurPolyBasis]

/-- **The complete homogeneous symmetric function pairs to one with every power sum**:
`⟨hₙ, p_ρ⟩ = 1`, the value of the trivial character of `Sₙ`. -/
@[simp]
theorem stableHallInner_stableHsymm_stablePsumPart (ρ : n.Partition) :
    stableHallInner R n (stableHsymm R n) (stablePsumPart R ρ) = 1 := by
  rw [stableHallInner_comm, ← stableSchur_indiscrete, stableHallInner_stablePsumPart_stableSchur,
    spechtCharValue_indiscrete, Int.cast_one]

/-- **The elementary symmetric function pairs with a power sum to its sign**:
`⟨eₙ, p_ρ⟩ = (-1)^(n - ℓ(ρ))`, the value of the sign character of `Sₙ` on the permutations of
cycle type `ρ`. -/
@[simp]
theorem stableHallInner_stableEsymm_stablePsumPart (ρ : n.Partition) :
    stableHallInner R n (stableEsymm R n) (stablePsumPart R ρ) = (-1) ^ (n - ρ.parts.card) := by
  have h : n + ρ.parts.card = n - ρ.parts.card + 2 * ρ.parts.card := by
    have := ρ.card_parts_le
    omega
  rw [stableHallInner_comm, ← stableSchur_ones, stableHallInner_stablePsumPart_stableSchur,
    spechtCharValue_ones, h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

/-- **The power-sum expansion of a symmetric function**: over a `ℚ`-algebra,
`f = ∑_μ z_μ⁻¹ ⟨f, p_μ⟩ p_μ` for every symmetric function `f` of degree `n`. It is the
reproducing property of the power-sum form of the Cauchy element. -/
theorem eq_sum_smul_stablePsumPart [Algebra ℚ R] (f : stableSymmetricSubmodule R n) :
    f = ∑ μ : n.Partition, (algebraMap ℚ R (zPart μ : ℚ)⁻¹ *
      stableHallInner R n f (stablePsumPart R μ)) • stablePsumPart R μ := by
  conv_lhs => rw [← lid_rTensor_stableHallInner_stableCauchy f,
    stableCauchy_eq_sum_smul_stablePsumPart_tmul]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_smul]

/-- **The power-sum expansion of the complete homogeneous symmetric function**: over a
`ℚ`-algebra, `hₙ = ∑_{μ ⊢ n} z_μ⁻¹ p_μ`. -/
theorem stableHsymm_eq_sum_smul_stablePsumPart [Algebra ℚ R] :
    stableHsymm R n = ∑ μ : n.Partition, algebraMap ℚ R (zPart μ : ℚ)⁻¹ • stablePsumPart R μ := by
  conv_lhs => rw [eq_sum_smul_stablePsumPart (stableHsymm R n)]
  simp

/-- **The power-sum expansion of the elementary symmetric function**: over a `ℚ`-algebra,
`eₙ = ∑_{μ ⊢ n} ε_μ z_μ⁻¹ p_μ`, with the sign `ε_μ = (-1)^(n - ℓ(μ))` of a permutation of cycle
type `μ`. -/
theorem stableEsymm_eq_sum_smul_stablePsumPart [Algebra ℚ R] :
    stableEsymm R n = ∑ μ : n.Partition,
      algebraMap ℚ R ((-1) ^ (n - μ.parts.card) / zPart μ) • stablePsumPart R μ := by
  conv_lhs => rw [eq_sum_smul_stablePsumPart (stableEsymm R n)]
  simp [div_eq_mul_inv, mul_comm]

end TauCeti
