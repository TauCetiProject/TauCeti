/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Basic

/-!
# The orthogonality of the power sums in the symmetric functions

The power-sum products `p_μ` of the partitions `μ` of `n` are orthogonal for the Hall inner product
`TauCeti.stableHallInner R n` on the symmetric functions of degree `n`: `⟨p_μ, p_ν⟩ = z_μ δ_(μν)`,
where `z_μ` is the order of the centralizer of a permutation of cycle type `μ` (`TauCeti.zPart`).
In `n` variables this is `TauCeti.hallInner_psumPart`, which rests on the character table of the
symmetric group; it passes to the symmetric functions because projection to an alphabet of `n`
letters is an isometry (`TauCeti.hallInner_stableSymmetricProj`).

Over a `ℚ`-algebra the families `z_μ⁻¹ p_μ` and `p_μ` are therefore dual for the Hall inner
product, and the dual-basis criterion (`TauCeti.sum_tmul_eq_stableCauchy_iff_stableHallInner`)
expands the Cauchy element in the power sums: `Cₙ = ∑_μ z_μ⁻¹ p_μ ⊗ p_μ`. Applying `id ⊗ ω`, with
`ω(p_μ) = ε_μ p_μ` for `ε_μ = (-1)^(n - ℓ(μ))`, expands the dual Cauchy element:
`C′ₙ = ∑_μ ε_μ z_μ⁻¹ p_μ ⊗ p_μ`.

For single power sums the orthogonality reads `⟨p_m, p_n⟩ = n δ_(mn)`. The power sums are
primitive, so the commutator of the skewing operator `p_m^⊥` (`TauCeti.SymmetricFunction.skew`)
with multiplication by `p_n` is multiplication by `n δ_(mn)`, over every commutative ring.

## Main results

* `TauCeti.stableHallInner_stablePsumPart`: **the power sums are orthogonal**,
  `⟨p_μ, p_ν⟩ = z_μ δ_(μν)`.
* `TauCeti.stableCauchy_eq_sum_smul_stablePsumPart_tmul`: over a `ℚ`-algebra, **the power-sum
  form of the Cauchy element** `Cₙ = ∑_μ z_μ⁻¹ p_μ ⊗ p_μ`.
* `TauCeti.stableDualCauchy_eq_sum_smul_stablePsumPart_tmul`: over a `ℚ`-algebra, **the power-sum
  form of the dual Cauchy element** `C′ₙ = ∑_μ ε_μ z_μ⁻¹ p_μ ⊗ p_μ`.
* `TauCeti.SymmetricFunction.hallInner_of_stablePsum_of_stablePsum`: `⟨p_m, p_n⟩ = n δ_(mn)`.
* `TauCeti.SymmetricFunction.skew_of_stablePsum_comp_mulLeft_sub_mulLeft_comp_skew`: the commutator
  `p_m^⊥ ∘ p_n - p_n ∘ p_m^⊥` of the skewing operator `p_m^⊥` with multiplication by `p_n` is
  multiplication by `n δ_(mn)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4: the orthogonality (4.7) of the power sums, and the power-sum forms (4.1) and (4.1′)
  of the Cauchy kernel and the dual Cauchy kernel; Section 5, Example 3: the adjoints `p_n^⊥`.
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

end SymmetricFunction

end TauCeti
