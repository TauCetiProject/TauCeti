/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Basic
import TauCeti.Algebra.Ring.Parity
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

For single power sums the orthogonality reads `⟨p_m, p_n⟩ = n δ_(mn)`. The power sums are
primitive, so the commutator of the skewing operator `p_m^⊥` (`TauCeti.SymmetricFunction.skew`)
with multiplication by `p_n` is multiplication by `n δ_(mn)`, over every commutative ring.
Being primitive, `p_n` also makes `p_n^⊥` a derivation, which sends `p_m` to `n δ_(mn)`. Hence, for
a polynomial `q` in variables `X r` standing for `p_(r + 1)`,
`p_n^⊥ q(p₁, p₂, …) = n (∂q/∂X_(n - 1))(p₁, p₂, …)`, over every commutative ring. Over a
`ℚ`-algebra, where the power sums are free generators
(`TauCeti.SymmetricFunction.psumAlgEquiv`), this says that `p_n^⊥` is `n ∂/∂X_(n - 1)`.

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
* `TauCeti.SymmetricFunction.hallInner_of_stablePsum_of_stablePsum`: `⟨p_m, p_n⟩ = n δ_(mn)`.
* `TauCeti.SymmetricFunction.hallInner_psumPartBasis`: over a `ℚ`-algebra, the power-sum basis of
  `Λ_R` is orthogonal, `⟨p_μ, p_ν⟩ = δ_(μν) z_μ`.
* `TauCeti.SymmetricFunction.skew_of_stablePsum_comp_mulLeft_sub_mulLeft_comp_skew`: the commutator
  `p_m^⊥ ∘ p_n - p_n ∘ p_m^⊥` of the skewing operator `p_m^⊥` with multiplication by `p_n` is
  multiplication by `n δ_(mn)`.
* `TauCeti.SymmetricFunction.skew_of_stablePsum_apply_of_stablePsum`: `p_m^⊥ p_n = n δ_(mn)`.
* `TauCeti.SymmetricFunction.skew_psumOrZero_apply_of_stablePsum`: `p_r^⊥ p_n = n δ_(rn)`.
* `TauCeti.SymmetricFunction.skew_of_stablePsum_apply_of_stableEsymm`:
  `p_r^⊥ e_n = (-1)^(r - 1) e_(n - r)`.
* `TauCeti.SymmetricFunction.skew_of_stablePsum_apply_psumAlgHom`,
  `TauCeti.SymmetricFunction.psumAlgEquiv_symm_skew_of_stablePsum_apply`: `p_n^⊥` is
  `n ∂/∂X_(n - 1)` in the power sums.
* `TauCeti.eq_sum_smul_stablePsumPart`: over a `ℚ`-algebra, `f = ∑_μ z_μ⁻¹ ⟨f, p_μ⟩ p_μ`.
* `TauCeti.stablePsumPartBasis_repr_apply`: over a `ℚ`-algebra, the coordinate of `f` at `p_μ` is
  `z_μ⁻¹ ⟨f, p_μ⟩`.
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
  kernel and the dual Cauchy kernel; Section 5, Example 3: the adjoints `p_n^⊥`, and
  `p_n^⊥ = n ∂/∂p_n` over `ℚ`; Section 7: Frobenius's formula (7.8).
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
  rw [stableHallInner_comm, ← stableSchur_ones, stableHallInner_stablePsumPart_stableSchur,
    spechtCharValue_ones]
  push_cast
  rw [add_comm, neg_one_pow_add_eq_sub ρ.card_parts_le]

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

/-- **The power-sum coordinates of a symmetric function are its scaled pairings with the power
sums**: the coordinate of `f` at `p_μ` is `z_μ⁻¹ ⟨f, p_μ⟩`. -/
theorem stablePsumPartBasis_repr_apply [Algebra ℚ R] (f : stableSymmetricSubmodule R n)
    (μ : n.Partition) :
    (stablePsumPartBasis R n).repr f μ =
      algebraMap ℚ R (zPart μ : ℚ)⁻¹ * stableHallInner R n f (stablePsumPart R μ) := by
  conv_lhs => rw [eq_sum_smul_stablePsumPart f]
  simp only [← stablePsumPartBasis_apply, Module.Basis.repr_sum_self]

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

namespace SymmetricFunction

open DirectSum

/-- **The power sums are orthogonal in `Λ_R`**: `⟨p_m, p_n⟩ = n δ_(mn)` for positive `m` and `n`,
since `z_((n)) = n`. -/
theorem hallInner_of_stablePsum_of_stablePsum {m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    hallInner R (of _ m (stablePsum R hm)) (of _ n (stablePsum R hn)) =
      if m = n then (n : R) else 0 := by
  split_ifs with h
  · subst h
    rw [hallInner_of_of, ← stablePsumPart_indiscrete R hm, stableHallInner_stablePsumPart,
      ite_eq_left rfl, zPart_indiscrete hm]
  · exact hallInner_of_of_of_ne h _ _

/-- **The commutator of `p_m^⊥` with multiplication by `p_n`**: `p_m^⊥ ∘ p_n - p_n ∘ p_m^⊥` is
multiplication by `n δ_(mn)`, over every commutative ring, where `p_n` stands for multiplication
by `p_n`. -/
theorem skew_of_stablePsum_comp_mulLeft_sub_mulLeft_comp_skew {m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    skew R (of _ m (stablePsum R hm)) ∘ₗ LinearMap.mulLeft R (of _ n (stablePsum R hn)) -
        LinearMap.mulLeft R (of _ n (stablePsum R hn)) ∘ₗ skew R (of _ m (stablePsum R hm)) =
      (if m = n then (n : R) else 0) • LinearMap.id := by
  rw [skew_comp_mulLeft_sub_mulLeft_comp_skew (isPrimitiveElem_of_stablePsum R hm)
    (isPrimitiveElem_of_stablePsum R hn), hallInner_of_stablePsum_of_stablePsum]

/-- **Skewing a power sum by a power sum**: `p_m^⊥ p_n = n δ_(mn)` for positive `m` and `n`, over
every commutative ring. -/
@[simp]
theorem skew_of_stablePsum_apply_of_stablePsum {m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    skew R (of _ m (stablePsum R hm)) (of _ n (stablePsum R hn)) =
      if m = n then (n : SymmetricFunction R) else 0 := by
  rw [skew_apply_of_isPrimitiveElem _ (isPrimitiveElem_of_stablePsum R hn),
    (isPrimitiveElem_of_stablePsum R hm).counit_eq_zero, hallInner_of_stablePsum_of_stablePsum]
  split_ifs <;> simp [Algebra.smul_def]

/-- **Skewing a power sum by a power sum**: `p_r^⊥ p_n = n δ_(rn)`, over every commutative ring. -/
@[simp]
theorem skew_psumOrZero_apply_of_stablePsum (r : ℕ) (hn : n ≠ 0) :
    skew R (psumOrZero R r) (of _ n (stablePsum R hn)) =
      if r = n then (n : SymmetricFunction R) else 0 := by
  obtain rfl | hr := eq_or_ne r 0
  · simp [hn.symm]
  rw [psumOrZero_of_ne_zero R hr, skew_of_stablePsum_apply_of_stablePsum]

/-- **Skewing an elementary symmetric function by a power sum**:
`p_r^⊥ e_n = (-1)^(r - 1) e_(n - r)` for `r ≥ 1`, over every commutative ring, with
`e_(n - r) = 0` for `r > n`. -/
@[simp]
theorem skew_of_stablePsum_apply_of_stableEsymm {r : ℕ} (hr : r ≠ 0) (n : ℕ) :
    skew R (of _ r (stablePsum R hr)) (of _ n (stableEsymm R n)) =
      (-1 : R) ^ (r - 1) • esymmInt R (n - r) := by
  have h (k : ℕ) : hallInner R (of _ r (stablePsum R hr)) (of _ k (stableEsymm R k)) =
      if k = r then (-1) ^ (r - 1) else 0 := by
    split_ifs with hk
    · subst hk
      rw [hallInner_of_of, stableHallInner_comm, ← stablePsumPart_indiscrete R hr,
        stableHallInner_stableEsymm_stablePsumPart, Nat.Partition.indiscrete_parts hr,
        Multiset.card_singleton]
    · exact hallInner_of_of_of_ne (Ne.symm hk) _ _
  simp [skew_apply_of_stableEsymm, h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    esymmInt_natCast_sub, ite_smul]

/-- **Skewing by `p_n` differentiates in the power sums**: for `n ≥ 1` and a polynomial `q` in
the variables `X r`, with `X r` standing for the power sum `p_(r + 1)`,
`p_n^⊥ q(p₁, p₂, …) = n (∂q/∂X_(n - 1))(p₁, p₂, …)`, over every commutative ring. -/
theorem skew_of_stablePsum_apply_psumAlgHom (hn : n ≠ 0) (q : MvPolynomial ℕ R) :
    skew R (of _ n (stablePsum R hn)) (psumAlgHom R q) = n • psumAlgHom R (pderiv (n - 1) q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have h1 : skew R (of _ n (stablePsum R hn)) 1 = 0 := by
      simpa using skew_of_stablePsum_apply_mul hn (1 : SymmetricFunction R) 1
    simp [Algebra.algebraMap_eq_smul_one, h1]
  | add p q hp hq => simp [hp, hq]
  | mul_X p r hp =>
    rw [map_mul, skew_of_stablePsum_apply_mul, hp, psumAlgHom_X,
      skew_of_stablePsum_apply_of_stablePsum, Derivation.leibniz, pderiv_X, Pi.single_apply]
    by_cases h : n = r + 1
    · subst h
      simp [psumAlgHom_X, nsmul_eq_mul]
      ring
    · simp [h, show r ≠ n - 1 by omega, psumAlgHom_X, nsmul_eq_mul]
      ring

/-- **Over a `ℚ`-algebra, `p_n^⊥` is `n ∂/∂X_(n - 1)` in the power-sum presentation**: under
`TauCeti.SymmetricFunction.psumAlgEquiv`, which identifies `Λ_R` with the polynomials in the
variables `X r` standing for `p_(r + 1)`, the skewing operator `p_n^⊥` for `n ≥ 1` is `n` times the
partial derivative in `X_(n - 1)`. -/
theorem psumAlgEquiv_symm_skew_of_stablePsum_apply [Algebra ℚ R] (hn : n ≠ 0)
    (x : SymmetricFunction R) :
    (psumAlgEquiv R).symm (skew R (of _ n (stablePsum R hn)) x) =
      n • pderiv (n - 1) ((psumAlgEquiv R).symm x) := by
  obtain ⟨q, rfl⟩ := psumAlgHom_surjective R x
  rw [skew_of_stablePsum_apply_psumAlgHom, map_nsmul, psumAlgEquiv_symm_psumAlgHom,
    psumAlgEquiv_symm_psumAlgHom]

/-- **The power-sum basis is orthogonal for the Hall inner product**: over a `ℚ`-algebra,
`⟨p_μ, p_ν⟩ = δ_(μν) z_μ` for the vectors of `TauCeti.SymmetricFunction.psumPartBasis` of all
degrees. -/
theorem hallInner_psumPartBasis [Algebra ℚ R] (μ ν : Σ n : ℕ, n.Partition) :
    hallInner R (psumPartBasis R μ) (psumPartBasis R ν) = if μ = ν then (zPart μ.2 : R) else 0 := by
  obtain ⟨n, μ⟩ := μ
  obtain ⟨k, ν⟩ := ν
  simp only [psumPartBasis_apply]
  by_cases hnk : n = k
  · subst hnk
    simp [stableHallInner_stablePsumPart]
  · simp [hallInner_of_of_of_ne hnk, hnk]

end SymmetricFunction

end TauCeti
