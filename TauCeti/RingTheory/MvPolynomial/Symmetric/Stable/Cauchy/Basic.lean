/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Partitions
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis

import Mathlib.RingTheory.MvPolynomial.Tower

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

The complete homogeneous products `h_λ` and the monomial symmetric functions `m_λ` are dual bases
(`TauCeti.stableHallInner_stableHsymmPart_stableMsymm`), so `Cₙ = ∑_λ h_λ ⊗ m_λ`.

The **dual Cauchy element** `C′ₙ = ∑_λ s_λ ⊗ s_(λᵗ)` is the image of `Cₙ` under `id ⊗ ω`, and also
under `ω ⊗ id`. Applying these to `Cₙ = ∑_λ h_λ ⊗ m_λ` gives `C′ₙ = ∑_λ e_λ ⊗ m_λ` and
`C′ₙ = ∑_λ h_λ ⊗ f_λ`, where `f_λ = ω(m_λ)` is the forgotten symmetric function. Over a
`ℚ`-algebra, `C′ₙ = ∑_λ ε_λ z_λ⁻¹ p_λ ⊗ p_λ` with `ε_λ = (-1)^(n - ℓ(λ))`; this is
`TauCeti.stableDualCauchy_eq_sum_smul_stablePsumPart_tmul` in
`TauCeti.RepresentationTheory.Symmetric.Stable.HallInner`.

In two finite alphabets `C′ₙ` becomes the elementary symmetric polynomial `eₙ` of the products
`x_i y_j`, by its `e ⊗ m` form and `TauCeti.sum_aeval_esymmPart_mul_aeval_msymm`. Reading the same
specialization off the definition of `C′ₙ` gives the **dual Cauchy identity**
`∑_λ s_λ(x) s_(λᵗ)(y) = eₙ(x_i y_j)`. Summing over `n`, the `eₙ(x_i y_j)` add up to
`∏_(i,j) (1 + x_i y_j)`, and a term `s_λ(x) s_(λᵗ)(y)` vanishes unless `λ` has at most `d` rows and
at most `e` columns, so `∏_(i,j) (1 + x_i y_j) = ∑_λ s_λ(x) s_(λᵗ)(y)`, the sum running over the
diagrams in the `d × e` rectangle.

## Main definitions

* `TauCeti.stableCauchy R n`: the Cauchy element `Cₙ = ∑_λ s_λ ⊗ s_λ`.
* `TauCeti.stableDualCauchy R n`: the dual Cauchy element `C′ₙ = ∑_λ s_λ ⊗ s_(λᵗ)`.

## Main results

* `TauCeti.lid_rTensor_stableHallInner_stableCauchy`,
  `TauCeti.forall_lid_rTensor_stableHallInner_eq_iff`: `Cₙ` is the unique element of `Λⁿ ⊗ Λⁿ`
  with `(⟨f, ·⟩ ⊗ id)(Cₙ) = f` for every `f`.
* `TauCeti.comm_stableCauchy`, `TauCeti.comm_stableDualCauchy`: `Cₙ` and `C′ₙ` are fixed by the
  swap of the two factors.
* `TauCeti.sum_tmul_eq_stableCauchy_iff_stableHallInner`, `TauCeti.sum_tmul_eq_stableCauchy_iff`:
  **the dual-basis criterion**, `∑_λ u_λ ⊗ v_λ = Cₙ` exactly when `u` and `v` are bases with
  `⟨u_λ, v_μ⟩ = δ_(λμ)`.
* `TauCeti.map_lof_stableCauchy`: `Cₙ`, placed in `Λ_R ⊗ Λ_R`, is `∑_λ s_λ ⊗ s_λ`.
* `TauCeti.splitSpecialization_map_lof_stableCauchy`: in two finite alphabets `Cₙ` becomes
  `hₙ(x_i y_j)`.
* `TauCeti.map_lof_stableCauchy_zero`: in `Λ_R ⊗ Λ_R`, `C₀ = 1 ⊗ 1`.
* `TauCeti.stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm`,
  `TauCeti.stableCauchy_eq_sum_stableMsymm_tmul_stableHsymmPart`:
  `Cₙ = ∑_λ h_λ ⊗ m_λ = ∑_λ m_λ ⊗ h_λ`.
* `TauCeti.lTensor_stableOmega_stableCauchy`, `TauCeti.rTensor_stableOmega_stableCauchy`:
  `C′ₙ = (id ⊗ ω)(Cₙ) = (ω ⊗ id)(Cₙ)`.
* `TauCeti.map_omega_map_lof_stableCauchy`: `C′ₙ = (id ⊗ ω)(Cₙ)` for `Cₙ` and `C′ₙ` placed in
  `Λ_R ⊗ Λ_R`.
* `TauCeti.stableDualCauchy_eq_sum_stableEsymmPart_tmul_stableMsymm`,
  `TauCeti.stableDualCauchy_eq_sum_stableMsymm_tmul_stableEsymmPart`,
  `TauCeti.stableDualCauchy_eq_sum_stableHsymmPart_tmul_stableForgotten`:
  `C′ₙ = ∑_λ e_λ ⊗ m_λ = ∑_λ m_λ ⊗ e_λ = ∑_λ h_λ ⊗ f_λ`.
* `TauCeti.splitSpecialization_map_lof_stableDualCauchy`: in two finite alphabets `C′ₙ` becomes
  `eₙ(x_i y_j)`.
* `TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate`: **the dual Cauchy identity**
  `∑_{λ ⊢ n} s_λ(x) s_(λᵗ)(y) = eₙ(x_i y_j)`.
* `TauCeti.prod_one_add_mul_eq_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate`: its product
  form `∏_(i,j) (1 + x_i y_j) = ∑_n ∑_{λ ⊢ n} s_λ(x) s_(λᵗ)(y)` for finite alphabets, the sum
  running over `n ≤ |x| |y|`.
* `TauCeti.prod_one_add_mul_eq_sum_aeval_diagramSchurPoly_mul_aeval_diagramSchurPoly_transpose`,
  `TauCeti.prod_one_add_X_mul_X_eq_sum_diagramSchurPoly_mul_diagramSchurPoly_transpose`:
  the same identity in the alphabets `Fin d` and `Fin e`, as a sum over the Young diagrams with at
  most `d` rows and at most `e` columns.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4: the power-sum form (4.1) of the Cauchy kernel, the Cauchy identities (4.2) and (4.3),
  the dual-basis criterion (4.6) and the dual Cauchy identities (4.2′) and (4.3′).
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

/-- The Cauchy element `Cₙ`, placed in `Λ_R ⊗ Λ_R`, is `∑_(λ ⊢ n) s_λ ⊗ s_λ`. -/
theorem map_lof_stableCauchy :
    TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n) =
      ∑ μ : n.Partition,
        DirectSum.of (fun i => stableSymmetricSubmodule R i) n (stableSchur R μ) ⊗ₜ[R]
          DirectSum.of (fun i => stableSymmetricSubmodule R i) n (stableSchur R μ) := by
  simp [stableCauchy_def, DirectSum.lof_eq_of]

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
  simp [map_lof_stableCauchy, SymmetricFunction.specialization_of, rename_eq_aeval,
    Function.comp_def]

/-- **The Cauchy element of degree zero is `1 ⊗ 1`**: placed in `Λ_R ⊗ Λ_R`, `C₀` is the unit, since
the only partition of `0` has Schur function `h₀ = 1`. -/
theorem map_lof_stableCauchy_zero :
    TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) 0)
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) 0) (stableCauchy R 0) = 1 := by
  -- the only partition of `0` is the one-row partition, whose Schur function is `h₀ = 1`
  have h : (default : Nat.Partition 0) = .indiscrete 0 := Subsingleton.elim _ _
  simp [stableCauchy_def, h, stableSchur_indiscrete, stableHsymm_zero, DirectSum.lof_eq_of,
    SymmetricFunction.of_stableSymmetricOne, Algebra.TensorProduct.one_def]

/-- **The dual Cauchy element is the image of the Cauchy element under `id ⊗ ω`**:
`C′ₙ = (id ⊗ ω)(Cₙ)`, since `ω(s_λ) = s_(λᵗ)`. -/
@[simp]
theorem lTensor_stableOmega_stableCauchy :
    (stableOmega R n).toLinearMap.lTensor _ (stableCauchy R n) = stableDualCauchy R n := by
  simp [stableCauchy_def, stableDualCauchy_def]

/-- **The dual Cauchy element is also the image of the Cauchy element under `ω ⊗ id`**:
`C′ₙ = (ω ⊗ id)(Cₙ)`, since `ω(s_λ) = s_(λᵗ)` and `λ ↦ λᵗ` is a bijection of the partitions of
`n`. -/
@[simp]
theorem rTensor_stableOmega_stableCauchy :
    (stableOmega R n).toLinearMap.rTensor _ (stableCauchy R n) = stableDualCauchy R n := by
  simp only [stableCauchy_def, stableDualCauchy_def, map_sum, LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap, stableOmega_stableSchur]
  exact Fintype.sum_bijective _root_.Nat.Partition.conjugate
    (Function.Involutive.bijective _root_.Nat.Partition.conjugate_conjugate) _ _ fun μ => by
      rw [_root_.Nat.Partition.conjugate_conjugate]

/-- **The dual Cauchy element is symmetric**: it is fixed by the swap of the two tensor factors. -/
@[simp]
theorem comm_stableDualCauchy :
    TensorProduct.comm R _ _ (stableDualCauchy R n) = stableDualCauchy R n := by
  rw [← lTensor_stableOmega_stableCauchy, ← LinearMap.rTensor_comm, comm_stableCauchy,
    rTensor_stableOmega_stableCauchy, lTensor_stableOmega_stableCauchy]

/-- **The dual Cauchy element is the image of the Cauchy element under `id ⊗ ω`, in `Λ_R ⊗ Λ_R`**:
placing `Cₙ` and `C′ₙ` in `Λ_R ⊗ Λ_R`, the algebra map `id ⊗ ω` sends the first to the second. -/
@[simp]
theorem map_omega_map_lof_stableCauchy :
    Algebra.TensorProduct.map (AlgHom.id R (SymmetricFunction R))
        (SymmetricFunction.omega R).toAlgHom
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) =
      TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n) := by
  -- `C′ₙ = (id ⊗ ωₙ)(Cₙ)` in degree `n`, and `lof ∘ ωₙ = ω ∘ lof` moves `ω` past the inclusion.
  rw [← lTensor_stableOmega_stableCauchy, ← LinearMap.comp_apply, LinearMap.map_comp_lTensor,
    ← SymmetricFunction.omega_comp_lof, ← LinearMap.lTensor_comp_map, LinearMap.comp_apply]
  -- The algebra map `id ⊗ ω` and `LinearMap.lTensor _ ω` agree on pure tensors, hence everywhere.
  induction TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)
      using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- **The `h ⊗ m` form of the Cauchy element**: `Cₙ = ∑_{λ ⊢ n} h_λ ⊗ m_λ`, since the complete
homogeneous products `h_λ` and the monomial symmetric functions `m_λ` are dual for the Hall inner
product (`TauCeti.stableHallInner_stableHsymmPart_stableMsymm`). -/
theorem stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm :
    stableCauchy R n = ∑ μ : n.Partition, stableHsymmPart R μ ⊗ₜ[R] stableMsymm R μ :=
  ((sum_tmul_eq_stableCauchy_iff_stableHallInner _ _).mpr
    (stableHallInner_stableHsymmPart_stableMsymm R)).symm

/-- **The `m ⊗ h` form of the Cauchy element**: `Cₙ = ∑_{λ ⊢ n} m_λ ⊗ h_λ`, the swap of
`Cₙ = ∑_λ h_λ ⊗ m_λ`. -/
theorem stableCauchy_eq_sum_stableMsymm_tmul_stableHsymmPart :
    stableCauchy R n = ∑ μ : n.Partition, stableMsymm R μ ⊗ₜ[R] stableHsymmPart R μ := by
  rw [← comm_stableCauchy, stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm]
  simp

/-- **The `e ⊗ m` form of the dual Cauchy element**: `C′ₙ = ∑_{λ ⊢ n} e_λ ⊗ m_λ`, the image of
`Cₙ = ∑_λ h_λ ⊗ m_λ` under `ω ⊗ id`. -/
theorem stableDualCauchy_eq_sum_stableEsymmPart_tmul_stableMsymm :
    stableDualCauchy R n = ∑ μ : n.Partition, stableEsymmPart R μ ⊗ₜ[R] stableMsymm R μ := by
  rw [← rTensor_stableOmega_stableCauchy, stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm]
  simp

/-- **The `m ⊗ e` form of the dual Cauchy element**: `C′ₙ = ∑_{λ ⊢ n} m_λ ⊗ e_λ`, the swap of
`C′ₙ = ∑_λ e_λ ⊗ m_λ`. -/
theorem stableDualCauchy_eq_sum_stableMsymm_tmul_stableEsymmPart :
    stableDualCauchy R n = ∑ μ : n.Partition, stableMsymm R μ ⊗ₜ[R] stableEsymmPart R μ := by
  rw [← comm_stableDualCauchy, stableDualCauchy_eq_sum_stableEsymmPart_tmul_stableMsymm]
  simp

/-- **The `h ⊗ f` form of the dual Cauchy element**: `C′ₙ = ∑_{λ ⊢ n} h_λ ⊗ f_λ` for the forgotten
symmetric functions `f_λ = ω(m_λ)`, the image of `Cₙ = ∑_λ h_λ ⊗ m_λ` under `id ⊗ ω`. -/
theorem stableDualCauchy_eq_sum_stableHsymmPart_tmul_stableForgotten :
    stableDualCauchy R n = ∑ μ : n.Partition, stableHsymmPart R μ ⊗ₜ[R] stableForgotten R μ := by
  rw [← lTensor_stableOmega_stableCauchy, stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm]
  simp

/-- **The dual Cauchy element in two alphabets**: placing `C′ₙ` in `Λ_R ⊗ Λ_R` and specializing the
two tensor factors to the alphabets `x = (x_i)_(i < d)` and `y = (y_j)_(j < e)` gives the
elementary symmetric polynomial `eₙ` of the products `x_i y_j`. -/
theorem splitSpecialization_map_lof_stableDualCauchy (d e : ℕ) :
    SymmetricFunction.splitSpecialization R d e
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n)) =
      aeval (fun p : Fin d × Fin e => (X (Sum.inl p.1) * X (Sum.inr p.2) :
        MvPolynomial (Fin d ⊕ Fin e) R)) (esymm (Fin d × Fin e) R n) := by
  rw [← sum_aeval_esymmPart_mul_aeval_msymm (R := R)
    (fun i : Fin d => (X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin e) R)) (fun j => X (Sum.inr j)),
    stableDualCauchy_eq_sum_stableEsymmPart_tmul_stableMsymm]
  simp [DirectSum.lof_eq_of, SymmetricFunction.specialization_of, rename_eq_aeval,
    Function.comp_def]

/-- **The dual Cauchy identity in degree `n`**: for families `f : σ → S` and `g : τ → S` in a
commutative `R`-algebra `S`, `R` being any commutative semiring,

`∑_{λ ⊢ n} s_λ(f) s_(λᵗ)(g) = eₙ(fᵢ gⱼ)`,

the elementary symmetric polynomial `eₙ` in the alphabet `σ × τ` being evaluated at the products
`fᵢ gⱼ`. This is the coefficient of `tⁿ` in `∏_{i,j} (1 + fᵢ gⱼ t)`. -/
theorem sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate {R σ τ S : Type*} [CommSemiring R]
    [Fintype σ] [Fintype τ] [CommSemiring S] [Algebra R S] (f : σ → S) (g : τ → S) :
    ∑ μ : n.Partition, aeval f (schurPoly σ R μ) * aeval g (schurPoly τ R μ.conjugate) =
      aeval (fun p : σ × τ => f p.1 * g p.2) (esymm (σ × τ) R n) := by
  classical
  -- Over `ℤ`, in the letters of `σ ⊕ τ`: rename both alphabets to `Fin`, and evaluate the
  -- specialization of `C′ₙ` to two alphabets.
  let x : σ ⊕ τ → MvPolynomial (σ ⊕ τ) ℤ := X
  have hℤ : ∑ μ : n.Partition, aeval (x ∘ Sum.inl) (schurPoly σ ℤ μ) *
      aeval (x ∘ Sum.inr) (schurPoly τ ℤ μ.conjugate) =
      aeval (fun p : σ × τ => x (Sum.inl p.1) * x (Sum.inr p.2)) (esymm (σ × τ) ℤ n) := by
    let eσ := (Fintype.equivFin σ).symm
    let eτ := (Fintype.equivFin τ).symm
    have h := congrArg (aeval (Sum.elim ((x ∘ Sum.inl) ∘ eσ) ((x ∘ Sum.inr) ∘ eτ)))
      (splitSpecialization_map_lof_stableDualCauchy (R := ℤ) (n := n) _ _)
    simp only [stableDualCauchy_def, map_sum, TensorProduct.map_tmul, DirectSum.lof_eq_of,
      SymmetricFunction.splitSpecialization_tmul, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableSchur, map_mul, aeval_rename, comp_aeval_apply, aeval_X,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr] at h
    rw [← rename_esymm (R := ℤ) (n := n) (e := eσ.prodCongr eτ), aeval_rename]
    simpa only [← rename_schurPoly (R := ℤ) _ eσ, ← rename_schurPoly (R := ℤ) _ eτ, aeval_rename,
      Function.comp_def, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd] using h
  -- The identity has coefficients in `ℕ`, so it descends to `ℕ`, and then holds over any `R`.
  have hℕ : ∑ μ : n.Partition, aeval (X ∘ Sum.inl) (schurPoly σ ℕ μ) *
      aeval (X ∘ Sum.inr) (schurPoly τ ℕ μ.conjugate) =
      aeval (fun p : σ × τ => (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPolynomial (σ ⊕ τ) ℕ))
        (esymm (σ × τ) ℕ n) := by
    refine map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    simp only [map_sum, map_mul, map_aeval_eq_aeval_map_map, Function.comp_apply, map_X,
      map_schurPoly, map_esymm]
    simpa only [x, Function.comp_def] using hℤ
  have := congrArg (aeval (Sum.elim f g)) hℕ
  simp only [map_sum, map_mul, comp_aeval_apply, Function.comp_def, aeval_X, Sum.elim_inl,
    Sum.elim_inr] at this
  simpa only [← map_schurPoly (f := algebraMap ℕ R), ← map_esymm (σ := σ × τ) (f := algebraMap ℕ R),
    aeval_map_algebraMap] using this

/-- **The dual Cauchy identity in product form**: for families `f : σ → S` and `g : τ → S` in a
commutative `R`-algebra `S`, `R` being any commutative semiring,

`∏_{i,j} (1 + fᵢ gⱼ) = ∑_{n ≤ |σ| |τ|} ∑_{λ ⊢ n} s_λ(f) s_(λᵗ)(g)`.

The degree-`n` part on the right is `eₙ(fᵢ gⱼ)`
(`TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate`), and `eₙ` vanishes on the alphabet
`σ × τ` once `n` exceeds its size. -/
theorem prod_one_add_mul_eq_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate {R σ τ S : Type*}
    [CommSemiring R] [Fintype σ] [Fintype τ] [CommSemiring S] [Algebra R S] (f : σ → S)
    (g : τ → S) :
    ∏ p : σ × τ, (1 + f p.1 * g p.2) =
      ∑ n ∈ Finset.range (Fintype.card σ * Fintype.card τ + 1), ∑ μ : n.Partition,
        aeval f (schurPoly σ R μ) * aeval g (schurPoly τ R μ.conjugate) := by
  have h := prod_one_add_mul_eq_sum_esymm (fun p : σ × τ => f p.1 * g p.2) 1
  simp only [one_mul, one_pow, mul_one, Fintype.card_prod] at h
  rw [h]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate, aeval_esymm_eq_multiset_esymm,
    ← aeval_eq_eval, aeval_esymm_eq_multiset_esymm]

/-- **The dual Cauchy identity in product form, over diagrams in a rectangle**: for families
`f : Fin d → S` and `g : Fin e → S` in a commutative `R`-algebra `S`,

`∏_{i,j} (1 + fᵢ gⱼ) = ∑_λ s_λ(f) s_(λᵗ)(g)`,

the sum running over the Young diagrams `λ` with at most `d` rows and at most `e` columns, that
is, those contained in the `d × e` rectangle `YoungDiagram.rect d e`. -/
theorem prod_one_add_mul_eq_sum_aeval_diagramSchurPoly_mul_aeval_diagramSchurPoly_transpose
    {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {d e : ℕ} (f : Fin d → S)
    (g : Fin e → S) :
    ∏ p : Fin d × Fin e, (1 + f p.1 * g p.2) =
      ∑ μ : Set.Iic (YoungDiagram.rect d e),
        aeval f (diagramSchurPoly d R μ) *
          aeval g (diagramSchurPoly e R (μ : YoungDiagram).transpose) := by
  classical
  rw [prod_one_add_mul_eq_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate (R := R),
    Fintype.card_fin, Fintype.card_fin,
    ← Finset.sum_fiberwise_of_maps_to (g := fun μ : Set.Iic (YoungDiagram.rect d e) => μ.val.card)
      (t := Finset.range (d * e + 1)) fun μ _ => Finset.mem_range_succ_iff.mpr <| by
        simpa [YoungDiagram.card_rect] using Finset.card_le_card
          (YoungDiagram.cells_subset_iff.mpr μ.property)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [schurPoly_eq_rename, rename_diagramSchurPoly, YoungDiagram.ofPartition_conjugate]
  -- A diagram leaving the rectangle has too many rows for `d` variables, or its transpose has too
  -- many for `e` variables, so its term vanishes.
  have hle {μ : YoungDiagram}
      (h : aeval f (diagramSchurPoly d R μ) * aeval g (diagramSchurPoly e R μ.transpose) ≠ 0) :
      μ ≤ YoungDiagram.rect d e := by
    refine YoungDiagram.le_rect_iff.mpr ⟨not_lt.mp fun hd => h ?_, not_lt.mp fun he => h ?_⟩
    · rw [diagramSchurPoly_eq_zero_of_lt_colLen (R := R) hd, map_zero, zero_mul]
    · rw [← YoungDiagram.colLen_transpose] at he
      rw [diagramSchurPoly_eq_zero_of_lt_colLen (R := R) he, map_zero, mul_zero]
  -- The remaining partitions of `n` are the diagrams of size `n` in the rectangle. The terms match
  -- by `rfl`: the diagram underlying `⟨ofPartition μ, _⟩` is `ofPartition μ`.
  refine Finset.sum_bij_ne_zero (fun μ _ h => ⟨_, hle h⟩)
    (fun μ _ _ => by simp [YoungDiagram.card_ofPartition])
    (fun μ _ _ ν _ _ h => YoungDiagram.ofPartition_injective (congrArg Subtype.val h))
    (fun μ hμ _ => ⟨YoungDiagram.toPartition μ.val (Finset.mem_filter.mp hμ).2, Finset.mem_univ _,
      ?_, Subtype.ext (YoungDiagram.ofPartition_toPartition _)⟩) fun _ _ _ => rfl
  rwa [YoungDiagram.ofPartition_toPartition]

/-- **The dual Cauchy identity in two alphabets**: in `MvPolynomial (Fin d ⊕ Fin e) R`, with
`xᵢ` the variable `Sum.inl i` and `yⱼ` the variable `Sum.inr j`,

`∏_{i,j} (1 + xᵢ yⱼ) = ∑_λ s_λ(x) s_(λᵗ)(y)`,

the sum running over the Young diagrams `λ` with at most `d` rows and at most `e` columns. -/
theorem prod_one_add_X_mul_X_eq_sum_diagramSchurPoly_mul_diagramSchurPoly_transpose
    (R : Type*) [CommSemiring R] (d e : ℕ) :
    ∏ p : Fin d × Fin e, (1 + X (Sum.inl p.1) * X (Sum.inr p.2) : MvPolynomial (Fin d ⊕ Fin e) R) =
      ∑ μ : Set.Iic (YoungDiagram.rect d e),
        rename Sum.inl (diagramSchurPoly d R μ) *
          rename Sum.inr (diagramSchurPoly e R (μ : YoungDiagram).transpose) := by
  simpa only [rename_eq_aeval, Function.comp_apply] using
    prod_one_add_mul_eq_sum_aeval_diagramSchurPoly_mul_aeval_diagramSchurPoly_transpose (R := R)
      (X ∘ Sum.inl : Fin d → MvPolynomial (Fin d ⊕ Fin e) R) (X ∘ Sum.inr)

end TauCeti
