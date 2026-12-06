/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi

/-!
# The Cauchy element and the dual-basis criterion

Write `Λⁿ` for the symmetric functions of degree `n` over a commutative ring `R`. The **Cauchy
element** of degree `n` is

`Cₙ = ∑_{λ ⊢ n} s_λ ⊗ s_λ ∈ Λⁿ ⊗ Λⁿ`,

the tensor dual to the Hall inner product, for which the Schur functions are orthonormal. It
encodes the Hall inner product without reference to any basis:

* it **reproduces**: contracting its first factor against `⟨f, ·⟩` returns `f`, and no other
  element of `Λⁿ ⊗ Λⁿ` does this for every `f`; it is fixed by the swap of the two factors;
* it detects **dual bases**: two families `u`, `v` in `Λⁿ` indexed by the partitions of `n` have
  `∑_λ u_λ ⊗ v_λ = Cₙ` exactly when they are dual bases for the Hall inner product,
  `⟨u_λ, v_μ⟩ = δ_(λμ)`. No basis hypothesis is needed on the left: such a pair of families is
  automatically a pair of bases.

Every pair of dual bases therefore gives an expansion of `Cₙ`. For a `ℚ`-algebra, the power sums
satisfy `⟨p_λ, p_μ⟩ = z_λ δ_(λμ)`, so `Cₙ = ∑_λ z_λ⁻¹ p_λ ⊗ p_λ`; this is
`TauCeti.stableCauchy_eq_sum_smul_stablePsumPart_tmul` in
`TauCeti.RepresentationTheory.Symmetric.Stable.HallInner`.

Under the specialization of the two tensor factors to the alphabets `x = (x_i)_(i < d)` and
`y = (y_j)_(j < e)`, the Cauchy element becomes the complete homogeneous symmetric polynomial
`hₙ` of the products `x_i y_j`: this is the Cauchy identity
`∑_λ s_λ(x) s_λ(y) = hₙ(x_i y_j)` of `TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly`.

The **dual Cauchy element** `C′ₙ = ∑_λ s_λ ⊗ s_(λᵗ)` is the image of `Cₙ` under `id ⊗ ω`.

## Main definitions

* `TauCeti.stableCauchy R n`: the Cauchy element `Cₙ = ∑_λ s_λ ⊗ s_λ`.
* `TauCeti.stableDualCauchy R n`: the dual Cauchy element `C′ₙ = ∑_λ s_λ ⊗ s_(λᵗ)`.

## Main results

* `TauCeti.lid_rTensor_stableHallInner_stableCauchy`,
  `TauCeti.forall_lid_rTensor_stableHallInner_eq_iff`: `Cₙ` is the unique element of `Λⁿ ⊗ Λⁿ`
  with `(⟨f, ·⟩ ⊗ id)(Cₙ) = f` for every `f`.
* `TauCeti.comm_stableCauchy`: `Cₙ` is fixed by the swap of the two factors.
* `TauCeti.sum_tmul_eq_stableCauchy_iff_stableHallInner`, `TauCeti.sum_tmul_eq_stableCauchy_iff`:
  **the dual-basis criterion**, `∑_λ u_λ ⊗ v_λ = Cₙ` exactly when `u` and `v` are bases with
  `⟨u_λ, v_μ⟩ = δ_(λμ)`.
* `TauCeti.splitSpecialization_map_lof_stableCauchy`: in two finite alphabets `Cₙ` becomes
  `hₙ(x_i y_j)`.
* `TauCeti.lTensor_stableOmega_stableCauchy`: `C′ₙ = (id ⊗ ω)(Cₙ)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4: the power-sum form (4.1) of the Cauchy kernel, the Cauchy identity (4.3) and the
  dual-basis criterion (4.6).
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Proposition 2.5.15.
-/

public section

namespace TauCeti

open MvPolynomial TensorProduct

variable (R : Type*) [CommRing R] (n : ℕ)

/-- **The Cauchy element** `Cₙ = ∑_{λ ⊢ n} s_λ ⊗ s_λ` of `Λⁿ ⊗ Λⁿ`, the tensor dual to the Hall
inner product on the symmetric functions of degree `n`. -/
noncomputable def stableCauchy :
    stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n :=
  ∑ μ : n.Partition, stableSchur R μ ⊗ₜ[R] stableSchur R μ

/-- **The dual Cauchy element** `C′ₙ = ∑_{λ ⊢ n} s_λ ⊗ s_(λᵗ)` of `Λⁿ ⊗ Λⁿ`, the image of the
Cauchy element under `id ⊗ ω` (`TauCeti.lTensor_stableOmega_stableCauchy`). -/
noncomputable def stableDualCauchy :
    stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n :=
  ∑ μ : n.Partition, stableSchur R μ ⊗ₜ[R] stableSchur R μ.conjugate

variable {R n}

/-- The Cauchy element is `∑_λ s_λ ⊗ s_λ`. -/
theorem stableCauchy_def :
    stableCauchy R n = ∑ μ : n.Partition, stableSchur R μ ⊗ₜ[R] stableSchur R μ :=
  (rfl)

/-- The dual Cauchy element is `∑_λ s_λ ⊗ s_(λᵗ)`. -/
theorem stableDualCauchy_def :
    stableDualCauchy R n = ∑ μ : n.Partition, stableSchur R μ ⊗ₜ[R] stableSchur R μ.conjugate :=
  (rfl)

/-- The Cauchy element is the tensor `∑ μ, b μ ⊗ b μ` of the Schur basis `b`. -/
theorem stableCauchy_eq_sum_stableSchurBasis :
    stableCauchy R n = ∑ μ, stableSchurBasis R n μ ⊗ₜ[R] stableSchurBasis R n μ := by
  simp [stableCauchy_def, stableSchurBasis_apply]

/-- **The Cauchy element reproduces**: contracting the first factor of `Cₙ` against the Hall
inner product with `f` returns `f`, that is `(⟨f, ·⟩ ⊗ id)(Cₙ) = f`. -/
@[simp]
theorem lid_rTensor_stableHallInner_stableCauchy (f : stableSymmetricSubmodule R n) :
    TensorProduct.lid R _ ((stableHallInner R n f).rTensor _ (stableCauchy R n)) = f := by
  rw [stableCauchy_eq_sum_stableSchurBasis, stableHallInner_def]
  exact (stableSchurBasis R n).lid_rTensor_toDual_sum_tmul_self f

/-- **The Cauchy element is the unique reproducing element**: an element `x` of `Λⁿ ⊗ Λⁿ` with
`(⟨f, ·⟩ ⊗ id)(x) = f` for every symmetric function `f` of degree `n` is the Cauchy element. -/
theorem forall_lid_rTensor_stableHallInner_eq_iff
    (x : stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) :
    (∀ f, TensorProduct.lid R _ ((stableHallInner R n f).rTensor _ x) = f) ↔
      x = stableCauchy R n := by
  rw [stableCauchy_eq_sum_stableSchurBasis, stableHallInner_def]
  exact (stableSchurBasis R n).forall_lid_rTensor_toDual_eq_iff x

/-- **The Cauchy element is symmetric**: it is fixed by the swap of the two tensor factors. -/
@[simp]
theorem comm_stableCauchy : TensorProduct.comm R _ _ (stableCauchy R n) = stableCauchy R n := by
  simp [stableCauchy_def]

/-- **The dual-basis criterion**: for families `u` and `v` of symmetric functions of degree `n`
indexed by the partitions of `n`, `∑_λ u_λ ⊗ v_λ = Cₙ` exactly when `⟨u_λ, v_μ⟩ = δ_(λμ)` for the
Hall inner product. Both families are then bases (`TauCeti.sum_tmul_eq_stableCauchy_iff`). -/
theorem sum_tmul_eq_stableCauchy_iff_stableHallInner
    (u v : n.Partition → stableSymmetricSubmodule R n) :
    ∑ μ, u μ ⊗ₜ[R] v μ = stableCauchy R n ↔
      ∀ μ ν, stableHallInner R n (u μ) (v ν) = if μ = ν then 1 else 0 := by
  rw [stableCauchy_eq_sum_stableSchurBasis, stableHallInner_def]
  exact (stableSchurBasis R n).sum_tmul_eq_sum_tmul_self_iff u v

/-- **The dual-basis criterion, with the bases made explicit**: for families `u` and `v` of
symmetric functions of degree `n` indexed by the partitions of `n`, `∑_λ u_λ ⊗ v_λ = Cₙ` exactly
when `u` and `v` are both bases of the symmetric functions of degree `n` and are dual for the Hall
inner product, `⟨u_λ, v_μ⟩ = δ_(λμ)`. No basis hypothesis is made on the left. -/
theorem sum_tmul_eq_stableCauchy_iff (u v : n.Partition → stableSymmetricSubmodule R n) :
    ∑ μ, u μ ⊗ₜ[R] v μ = stableCauchy R n ↔
      (LinearIndependent R u ∧ Submodule.span R (Set.range u) = ⊤) ∧
        (LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤) ∧
          ∀ μ ν, stableHallInner R n (u μ) (v ν) = if μ = ν then 1 else 0 := by
  rw [sum_tmul_eq_stableCauchy_iff_stableHallInner]
  refine ⟨fun h => ?_, fun h => h.2.2⟩
  have h' : ∀ μ ν, (stableSchurBasis R n).toDual (u μ) (v ν) = if μ = ν then 1 else 0 := by
    rw [← stableHallInner_def]
    exact h
  have hu := (stableSchurBasis R n).dualBases_of_toDual_eq (u := v) (v := u) fun μ ν => by
    rw [Module.Basis.toDual_comm, h' ν μ]
    exact if_congr eq_comm rfl rfl
  have hv := (stableSchurBasis R n).dualBases_of_toDual_eq h'
  exact ⟨⟨hu.coe_basis ▸ hu.basis.linearIndependent, hu.coe_basis ▸ hu.basis.span_eq⟩,
    ⟨hv.coe_basis ▸ hv.basis.linearIndependent, hv.coe_basis ▸ hv.basis.span_eq⟩, h⟩

/-- **The Cauchy element in two alphabets**: placing `Cₙ` in `Λ_R ⊗ Λ_R` and specializing the two
tensor factors to the alphabets `x = (x_i)_(i < d)` and `y = (y_j)_(j < e)` gives the complete
homogeneous symmetric polynomial `hₙ` of the products `x_i y_j`. This is the Cauchy identity
`∑_λ s_λ(x) s_λ(y) = hₙ(x_i y_j)`. -/
theorem splitSpecialization_map_lof_stableCauchy (d e : ℕ) :
    SymmetricFunction.splitSpecialization R d e
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      aeval (fun p : Fin d × Fin e => (X (Sum.inl p.1) * X (Sum.inr p.2) :
        MvPolynomial (Fin d ⊕ Fin e) R)) (hsymm (Fin d × Fin e) R n) := by
  rw [← sum_aeval_schurPoly_mul_aeval_schurPoly (R := R)
    (fun i : Fin d => (X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin e) R)) (fun j => X (Sum.inr j))]
  simp [stableCauchy_def, DirectSum.lof_eq_of, SymmetricFunction.specialization_of, rename_eq_aeval,
    Function.comp_def]

/-- **The dual Cauchy element is the image of the Cauchy element under `id ⊗ ω`**:
`C′ₙ = (id ⊗ ω)(Cₙ)`, since `ω(s_λ) = s_(λᵗ)`. -/
@[simp]
theorem lTensor_stableOmega_stableCauchy :
    (stableOmega R n).toLinearMap.lTensor _ (stableCauchy R n) = stableDualCauchy R n := by
  simp [stableCauchy_def, stableDualCauchy_def]

end TauCeti
