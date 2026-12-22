/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Macdonald's operator on the ring of symmetric functions

Let `R` be a commutative domain, `q : R` and `t` a unit of `R`. Macdonald's operator `E` on the ring
`Λ_R` of symmetric functions is built from his first difference operators `D_N^1` on the symmetric
polynomials in `N` variables, normalized as

`E_N = t^{-N} D_N^1 - (t^{-1} + t^{-2} + ⋯ + t^{-N})`.

A symmetric function of degree `n` is determined by its member in `n` variables, and `E` is defined
in degree `n` as the operator that acts on this member as `E_n`
(`TauCeti.Macdonald.algebraMap_stableSymmetricProj_stableDifferenceComponent`). It exists because
`D_n^1` sends each monomial symmetric polynomial of degree `n` to a combination of such polynomials.
This file does not treat the members in other numbers of variables.

An eigenvector of `E` in degree `n` is the same as a symmetric function of degree `n` whose member
in `n` variables is an eigenvector of `D_n^1` with the corresponding eigenvalue
(`TauCeti.Macdonald.stableDifferenceComponent_eq_smul_iff`). So the eigenvectors of `D_n^1` among
the symmetric polynomials of degree `n` in `n` variables lift to eigenvectors of `E`.

The operator `E` is triangular in dominance order on the monomial symmetric functions,

`E m_λ = (∑_i (q^{λ_i} - 1) t^{-i}) m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ`, with `i = 1, 2, …`.

The diagonal coefficient, unlike that of `D_N^1`, does not involve a number of variables. Over the
field `ℚ(q, t)` of rational functions in independent indeterminates `q` and `t`, the Macdonald
symmetric function `P_λ(q, t)` is the unique eigenvector of `E` with this eigenvalue that is `m_λ`
plus a combination of the `m_μ` with `μ` strictly dominated by `λ`. For special values of the
parameters such an eigenvector need not exist or be unique. For the least partition `(1ⁿ)` there is
no such `μ`, so `m_{(1ⁿ)} = e_n` is an eigenvector for all `q` and `t`.

## Main definitions

* `TauCeti.Macdonald.stableDifferenceComponent n q t`: the operator `E` on the symmetric functions
  of degree `n`.
* `TauCeti.Macdonald.stableDifference q t`: the operator `E` on `Λ_R`.

## Main results

* `TauCeti.Macdonald.algebraMap_stableSymmetricProj_stableDifferenceComponent`: in degree `n`, the
  operator `E` acts on members in `n` variables as `E_n`.
* `TauCeti.Macdonald.difference_one_stableSymmetricProj`: `D_n^1` on the members in `n` variables
  of symmetric functions of degree `n`, in terms of `E`.
* `TauCeti.Macdonald.stableDifferenceComponent_eq_smul_iff`: the eigenvectors of `E`.
* `TauCeti.Macdonald.dominates_of_stableMsymmBasis_repr_stableDifferenceComponent_ne_zero`,
  `TauCeti.Macdonald.stableMsymmBasis_repr_stableDifferenceComponent_self`: `E` is triangular on
  the monomial symmetric functions, with diagonal coefficients `∑_i (q^{λ_i} - 1) t^{-i}`.
* `TauCeti.Macdonald.stableDifferenceComponent_stableEsymm`: `e_n` is an eigenvector of `E`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4: the operators `E_n` and `E`, their triangularity and their eigenvalues.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

omit [IsDomain R] in
/-- A scalar multiple of a polynomial, regarded as a rational function. -/
private theorem algebraMap_smul_eq_algebraMap_mul (c : R) (p : MvPolynomial (Fin n) R) :
    algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R)) (c • p) =
      algebraMap R _ c * algebraMap _ _ p := by
  rw [smul_eq_C_mul, map_mul, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- The operator `E_n` sends `m_λ`, for a partition `λ` of `n`, to the member in `n` variables of a
dominance-triangular combination of monomial symmetric functions. -/
private theorem exists_algebraMap_stableSymmetricProj_sum_smul_stableMsymm_eq (q : R) (t : Rˣ)
    (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = ∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1) ∧
      algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R))
          (stableSymmetricProj R n n (∑ μ, c μ • stableMsymm R μ)) =
        algebraMap R _ ((↑t⁻¹ : R) ^ n) * difference q (t : R) 1 (msymm (Fin n) R lam) -
          algebraMap R _ (∑ i ∈ range n, (↑t⁻¹ : R) ^ (i + 1)) *
            algebraMap _ _ (msymm (Fin n) R lam) := by
  classical
  obtain ⟨c, hc, hclam, hD⟩ :=
    exists_algebraMap_sum_smul_msymm_eq_difference_msymm (N := n) q (t : R) 1 lam
  set s : R := ∑ i ∈ range n, (↑t⁻¹ : R) ^ (i + 1)
  refine ⟨fun μ ↦ (↑t⁻¹ : R) ^ n * c μ - if μ = lam then s else 0, fun μ hμ ↦ ?_, ?_, ?_⟩
  · by_cases h : μ = lam
    · exact h ▸ lam.dominates_refl
    · exact hc μ fun h0 ↦ hμ (by simp [h, h0])
  · beta_reduce
    rw [ite_eq_left rfl, hclam, Multiset.esymm_one, ← Finset.sum_eq_multiset_sum,
      Fin.sum_univ_eq_sum_range fun i ↦ q ^ (ofPartition lam).rowLen i * (t : R) ^ (n - 1 - i),
      mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have ht : (↑t⁻¹ : R) ^ n * (t : R) ^ (n - 1 - i) = (↑t⁻¹ : R) ^ (i + 1) := by
      obtain ⟨k, hk⟩ : ∃ k, n = i + 1 + k := ⟨n - 1 - i, by have := mem_range.1 hi; omega⟩
      rw [show n - 1 - i = k by omega, hk, pow_add, mul_assoc, ← mul_pow, Units.inv_mul, one_pow,
        mul_one]
    linear_combination q ^ (ofPartition lam).rowLen i * ht
  · have hsum : ∑ μ, ((↑t⁻¹ : R) ^ n * c μ - if μ = lam then s else 0) • msymm (Fin n) R μ =
        (↑t⁻¹ : R) ^ n • ∑ μ, c μ • msymm (Fin n) R μ - s • msymm (Fin n) R lam := by
      simp only [sub_smul, sum_sub_distrib, mul_smul, smul_sum, ite_smul, zero_smul, sum_ite_eq',
        mem_univ, ite_true]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
      coe_stableSymmetricProj_stableMsymm]
    rw [← map_sum, hsum, map_sub, algebraMap_smul_eq_algebraMap_mul,
      algebraMap_smul_eq_algebraMap_mul, hD]

variable (n) in
/-- **Macdonald's operator `E` on the symmetric functions of degree `n`**, for a unit `t`: the
operator that acts on members in `n` variables as `t^{-n} D_n^1 - (t^{-1} + ⋯ + t^{-n})`
(`TauCeti.Macdonald.algebraMap_stableSymmetricProj_stableDifferenceComponent`). It is unique, since
a symmetric function of degree `n` is determined by its member in `n` variables. -/
noncomputable def stableDifferenceComponent (q : R) (t : Rˣ) :
    stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R n :=
  (stableMsymmBasis R n).constr R fun lam ↦ ∑ μ,
    (exists_algebraMap_stableSymmetricProj_sum_smul_stableMsymm_eq q t lam).choose μ •
      stableMsymm R μ

/-- The value of `E` on `m_λ` is the combination of the `m_μ` chosen in its definition. -/
private theorem stableDifferenceComponent_stableMsymm (q : R) (t : Rˣ) (lam : n.Partition) :
    stableDifferenceComponent n q t (stableMsymm R lam) = ∑ μ,
      (exists_algebraMap_stableSymmetricProj_sum_smul_stableMsymm_eq q t lam).choose μ •
        stableMsymm R μ := by
  rw [← stableMsymmBasis_apply, stableDifferenceComponent, Module.Basis.constr_basis]

/-- **The defining property of the operator `E` in degree `n`**: on members in `n` variables it is
`t^{-n} D_n^1 - (t^{-1} + ⋯ + t^{-n})`. -/
theorem algebraMap_stableSymmetricProj_stableDifferenceComponent (q : R) (t : Rˣ)
    (f : stableSymmetricSubmodule R n) :
    algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R))
        (stableSymmetricProj R n n (stableDifferenceComponent n q t f)) =
      algebraMap R _ ((↑t⁻¹ : R) ^ n) *
          difference q (t : R) 1 (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) -
        algebraMap R _ (∑ i ∈ range n, (↑t⁻¹ : R) ^ (i + 1)) *
          algebraMap _ _ (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) := by
  induction (stableMsymmBasis R n).mem_span f using Submodule.span_induction with
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [map_add, Submodule.coe_add, difference_add, hf, hg]
    ring
  | smul a f _ hf =>
    simp only [map_smul, Submodule.coe_smul, algebraMap_smul_eq_algebraMap_mul, hf]
    rw [smul_eq_C_mul, difference_C_mul]
    ring
  | mem f hf =>
    obtain ⟨lam, rfl⟩ := hf
    rw [stableMsymmBasis_apply, stableDifferenceComponent_stableMsymm,
      coe_stableSymmetricProj_stableMsymm]
    exact (exists_algebraMap_stableSymmetricProj_sum_smul_stableMsymm_eq q t lam).choose_spec.2.2

/-- **Macdonald's first difference operator on the members in `n` variables** of the symmetric
functions of degree `n`: `D_n^1` is `t^n E + (1 + t + ⋯ + t^{n-1})`. -/
theorem difference_one_stableSymmetricProj (q : R) (t : Rˣ) (f : stableSymmetricSubmodule R n) :
    difference q (t : R) 1 (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) =
      algebraMap R _ ((t : R) ^ n) * algebraMap (MvPolynomial (Fin n) R) _
          (stableSymmetricProj R n n (stableDifferenceComponent n q t f)) +
        algebraMap R _ (∑ i ∈ range n, (t : R) ^ i) *
          algebraMap _ _ (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) := by
  have ht : algebraMap R (FractionRing (MvPolynomial (Fin n) R)) ((t : R) ^ n) *
      algebraMap R _ ((↑t⁻¹ : R) ^ n) = 1 := by
    rw [← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]
  rw [algebraMap_stableSymmetricProj_stableDifferenceComponent, ← t.pow_mul_sum_inv_pow_succ,
    map_mul]
  linear_combination
    -difference q (t : R) 1 (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) * ht

/-- **The eigenvectors of Macdonald's operator `E` in degree `n`**: `E f = c f` exactly when the
member `f_n` of `f` in `n` variables satisfies
`D_n^1 f_n = (t^n c + (1 + t + ⋯ + t^{n-1})) f_n`. -/
theorem stableDifferenceComponent_eq_smul_iff {q : R} {t : Rˣ} {c : R}
    {f : stableSymmetricSubmodule R n} :
    stableDifferenceComponent n q t f = c • f ↔
      difference q (t : R) 1 (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) =
        algebraMap R _ ((t : R) ^ n * c + ∑ i ∈ range n, (t : R) ^ i) *
          algebraMap (MvPolynomial (Fin n) R) _
            (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) := by
  -- Both sides of `E f = c f` are determined by their members in `n` variables.
  have hinj : stableDifferenceComponent n q t f = c • f ↔
      algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R))
          (stableSymmetricProj R n n (stableDifferenceComponent n q t f)) =
        algebraMap R _ c *
          algebraMap _ _ (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) := by
    rw [← algebraMap_smul_eq_algebraMap_mul, ← Submodule.coe_smul, ← map_smul,
      (IsFractionRing.injective _ _).eq_iff, Subtype.coe_inj,
      (stableSymmetricProj_injective le_rfl).eq_iff]
  -- The equation for `D_n^1` is `t^n` times this one, plus the same multiple of `f` on both sides.
  rw [hinj, difference_one_stableSymmetricProj]
  simp only [map_add, map_mul, add_mul, mul_assoc, add_left_inj]
  exact (mul_right_inj' ((t.isUnit.pow n).map _).ne_zero).symm

/-! ### Triangularity on the monomial symmetric functions -/

/-- **Macdonald's operator `E` is triangular on the monomial symmetric functions**: `E m_λ` is a
combination of the `m_μ` with `μ` dominated by `λ`. -/
theorem dominates_of_stableMsymmBasis_repr_stableDifferenceComponent_ne_zero {q : R} {t : Rˣ}
    {lam μ : n.Partition}
    (h : (stableMsymmBasis R n).repr
      (stableDifferenceComponent n q t (stableMsymm R lam)) μ ≠ 0) : lam.Dominates μ := by
  refine (exists_algebraMap_stableSymmetricProj_sum_smul_stableMsymm_eq q t lam).choose_spec.1 μ ?_
  simp_rw [stableDifferenceComponent_stableMsymm, ← stableMsymmBasis_apply] at h
  rwa [Module.Basis.repr_sum_self] at h

/-- **The diagonal coefficients of Macdonald's operator `E`**: the coefficient of `m_λ` in `E m_λ`
is `∑_i (q^{λ_i} - 1) t^{-(i + 1)}`, the sum running over the parts `λ₀ ≥ λ₁ ≥ ⋯` of `λ`. -/
theorem stableMsymmBasis_repr_stableDifferenceComponent_self (q : R) (t : Rˣ)
    (lam : n.Partition) :
    (stableMsymmBasis R n).repr (stableDifferenceComponent n q t (stableMsymm R lam)) lam =
      ∑ i ∈ range lam.parts.card,
        (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1) := by
  simp_rw [stableDifferenceComponent_stableMsymm, ← stableMsymmBasis_apply]
  rw [Module.Basis.repr_sum_self,
    (exists_algebraMap_stableSymmetricProj_sum_smul_stableMsymm_eq q t lam).choose_spec.2.1]
  refine (sum_subset (range_subset_range.2 lam.card_parts_le) fun i _ hi ↦ ?_).symm
  simp [Nat.eq_zero_of_not_pos fun h ↦ hi (mem_range.2 (rowLen_ofPartition_pos_iff.1 h))]

/-- **The elementary symmetric functions are eigenvectors of Macdonald's operator `E`**:
`E e_n = (q - 1) (t^{-1} + ⋯ + t^{-n}) e_n`. -/
@[simp]
theorem stableDifferenceComponent_stableEsymm (q : R) (t : Rˣ) (n : ℕ) :
    stableDifferenceComponent n q t (stableEsymm R n) =
      ((q - 1) * ∑ i ∈ range n, (↑t⁻¹ : R) ^ (i + 1)) • stableEsymm R n := by
  have hcard : (Nat.Partition.ones n).parts.card = n := by simp
  rw [← stableMsymm_ones]
  refine (stableMsymmBasis R n).repr.injective (Finsupp.ext fun μ ↦ ?_)
  rw [map_smul, stableMsymmBasis_repr_stableMsymm, smul_apply, smul_eq_mul]
  by_cases hμ : μ = Nat.Partition.ones n
  · subst hμ
    rw [stableMsymmBasis_repr_stableDifferenceComponent_self, hcard, mul_sum,
      Finsupp.single_eq_same, mul_one]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [rowLen_ofPartition_ones, ite_eq_left (mem_range.1 hi), pow_one]
  · rw [Finsupp.single_eq_of_ne hμ, mul_zero]
    by_contra h
    exact hμ (by simpa using
      dominates_of_stableMsymmBasis_repr_stableDifferenceComponent_ne_zero h)

/-! ### The operator on the ring of symmetric functions -/

/-- **Macdonald's operator `E` on the ring of symmetric functions**, for a unit `t`: the linear
operator that preserves the degree and is `TauCeti.Macdonald.stableDifferenceComponent n q t` in
degree `n`. -/
noncomputable def stableDifference (q : R) (t : Rˣ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  DirectSum.lmap fun n ↦ stableDifferenceComponent n q t

/-- **The operator `E` preserves the degree**: on a symmetric function of degree `n` it is
`TauCeti.Macdonald.stableDifferenceComponent n q t`. -/
@[simp]
theorem stableDifference_of (q : R) (t : Rˣ) (f : stableSymmetricSubmodule R n) :
    stableDifference q t (DirectSum.of _ n f) =
      DirectSum.of _ n (stableDifferenceComponent n q t f) := by
  rw [stableDifference]
  exact DirectSum.lmap_of (fun n ↦ stableDifferenceComponent n q t) n f

/-- The homogeneous components of `E x` are the images of the homogeneous components of `x`. -/
@[simp]
theorem stableDifference_apply (q : R) (t : Rˣ) (x : SymmetricFunction R) (n : ℕ) :
    stableDifference q t x n = stableDifferenceComponent n q t (x n) :=
  DirectSum.lmap_apply _ x n

/-- The operator `E` kills the constants. -/
@[simp]
theorem stableDifference_one (q : R) (t : Rˣ) :
    stableDifference q t (1 : SymmetricFunction R) = 0 := by
  have h := stableDifferenceComponent_stableEsymm q t 0
  rw [← SymmetricFunction.of_stableEsymm_zero, stableDifference_of, h]
  simp

end TauCeti.Macdonald
