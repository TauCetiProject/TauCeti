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
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Stability

/-!
# Macdonald's operator on the ring of symmetric functions

Let `R` be a commutative domain, `q : R` and `t` a unit of `R`. Macdonald's operator `E` on the ring
`Λ_R` of symmetric functions is built from his first difference operators `D_N^1` on the symmetric
polynomials in `N` variables, normalized as

`E_N = t^{-N} D_N^1 - (t^{-1} + t^{-2} + ⋯ + t^{-N})`.

Unlike the operators `D_N^1`, the `E_N` are compatible with setting the last variable to zero, by
the restriction formula `TauCeti.Macdonald.algebraMap_aeval_snoc_zero_of_eq_difference`. So they
define an operator `E` on the symmetric functions of degree `n`, which acts on members in `N`
variables as `E_N` for every `N`
(`TauCeti.Macdonald.algebraMap_stableSymmetricProj_stableDifference`). A symmetric function of
degree `n` is determined by its member in `N` variables for any `N ≥ n`, so one such `N` already
determines `E` in degree `n` (`TauCeti.Macdonald.eq_stableDifference_iff`).

For `N ≥ n`, an eigenvector of `E` in degree `n` is the same as a symmetric function of degree `n`
whose member in `N` variables is an eigenvector of `D_N^1` with the corresponding eigenvalue
(`TauCeti.Macdonald.stableDifference_eq_smul_iff`). So the eigenvectors of `D_N^1` among the
symmetric polynomials of degree `n` in `N` variables lift to eigenvectors of `E`.

The operator `E` is triangular in dominance order on the monomial symmetric functions,

`E m_λ = (∑_i (q^{λ_i} - 1) t^{-i}) m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ`, with `i = 1, 2, …`.

The diagonal coefficient, unlike that of `D_N^1`, does not involve a number of variables. Over the
field `ℚ(q, t)` of rational functions in independent indeterminates `q` and `t`, the Macdonald
symmetric function `P_λ(q, t)` is the unique eigenvector of `E` with this eigenvalue that is `m_λ`
plus a combination of the `m_μ` with `μ` strictly dominated by `λ`. For special values of the
parameters such an eigenvector need not exist or be unique. For the least partition `(1ⁿ)` there is
no such `μ`, so `m_{(1ⁿ)} = e_n` is an eigenvector for all `q` and `t`.

## Main definitions

* `TauCeti.Macdonald.stableDifference n q t`: the operator `E` on the symmetric functions
  of degree `n`.
* `TauCeti.Macdonald.symmetricFunctionDifference q t`: the operator `E` on `Λ_R`.

## Main results

* `TauCeti.Macdonald.stableSymmetricProj_stableDifference`,
  `TauCeti.Macdonald.algebraMap_stableSymmetricProj_stableDifference`: the operator `E` acts on
  members in `N` variables as `E_N`.
* `TauCeti.Macdonald.eq_stableDifference_iff`: this property for one `N ≥ n` characterizes `E` in
  degree `n`.
* `TauCeti.Macdonald.difference_one_stableSymmetricProj`: `D_N^1` on the members in `N` variables
  of symmetric functions of degree `n`, in terms of `E`.
* `TauCeti.Macdonald.stableDifference_eq_smul_iff`,
  `TauCeti.Macdonald.difference_one_stableSymmetricProj_of_stableDifference_eq_smul`: the
  eigenvectors of `E` in terms of their members.
* `TauCeti.Macdonald.dominates_of_stableMsymmBasis_repr_stableDifference_ne_zero`,
  `TauCeti.Macdonald.stableMsymmBasis_repr_stableDifference_self`: `E` is triangular on
  the monomial symmetric functions, with diagonal coefficients `∑_i (q^{λ_i} - 1) t^{-i}`.
* `TauCeti.Macdonald.stableDifference_stableEsymm`: `e_n` is an eigenvector of `E`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4: the operators `E_n` and `E`, their triangularity and their eigenvalues.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

variable (n) in
/-- The operator `E_N = t^{-N} D_N^1 - (t^{-1} + ⋯ + t^{-N})` on the symmetric polynomials of degree
`n` in `N` variables. -/
private noncomputable def normalizedDifferenceEnd (N : ℕ) (q : R) (t : Rˣ) :
    Module.End R (symmetricHomogeneousSubmodule (Fin N) R n) :=
  (↑t⁻¹ : R) ^ N • differenceEnd N q (t : R) 1 n - (∑ i ∈ range N, (↑t⁻¹ : R) ^ (i + 1)) • 1

/-- The operators `E_N` are compatible with setting the last variable to zero. -/
private theorem aeval_snoc_zero_normalizedDifferenceEnd (N : ℕ) (q : R) (t : Rˣ)
    (f : stableSymmetricSubmodule R n) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (normalizedDifferenceEnd n (N + 1) q t (stableSymmetricProj R n (N + 1) f) :
          MvPolynomial (Fin (N + 1)) R) =
      normalizedDifferenceEnd n N q t (stableSymmetricProj R n N f) := by
  -- `D_{N+1}^1` restricts to `t D_N^1 + 1`.
  have h : aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (differenceEnd (N + 1) q (t : R) 1 n (stableSymmetricProj R n (N + 1) f) :
          MvPolynomial (Fin (N + 1)) R) =
      (t : R) • (differenceEnd N q (t : R) 1 n (stableSymmetricProj R n N f) :
          MvPolynomial (Fin N) R) + (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) R)) ?_
    rw [algebraMap_aeval_snoc_zero_of_eq_difference
        (algebraMap_differenceEnd_apply q (t : R) 1 n _),
      aeval_snoc_zero_stableSymmetricProj, map_add, algebraMap.smul, Algebra.smul_def,
      algebraMap_differenceEnd_apply]
    simp
  simp only [normalizedDifferenceEnd, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, h,
    aeval_snoc_zero_stableSymmetricProj, smul_add, smul_smul]
  rw [sum_range_succ, add_smul, pow_succ, mul_assoc, t.inv_mul, mul_one]
  abel

variable (n) in
/-- **Macdonald's operator `E` on the symmetric functions of degree `n`**, for a unit `t`: the
operator that acts on members in `N` variables as `t^{-N} D_N^1 - (t^{-1} + ⋯ + t^{-N})`, for every
`N` (`TauCeti.Macdonald.algebraMap_stableSymmetricProj_stableDifference`). The members in `n`
variables already determine it (`TauCeti.Macdonald.eq_stableDifference_iff`). -/
noncomputable def stableDifference (q : R) (t : Rˣ) :
    stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R n :=
  LinearMap.codRestrict _
    (LinearMap.pi fun N ↦ normalizedDifferenceEnd n N q t ∘ₗ stableSymmetricProj R n N)
    fun f ↦ mem_stableSymmetricSubmodule.2 fun N ↦ aeval_snoc_zero_normalizedDifferenceEnd N q t f

/-- **The operator `E` in terms of the endomorphisms `D_N^1`** of the symmetric polynomials of
degree `n` in `N` variables. -/
@[simp]
theorem stableSymmetricProj_stableDifference (N : ℕ) (q : R) (t : Rˣ)
    (f : stableSymmetricSubmodule R n) :
    stableSymmetricProj R n N (stableDifference n q t f) =
      (↑t⁻¹ : R) ^ N • differenceEnd N q (t : R) 1 n (stableSymmetricProj R n N f) -
        (∑ i ∈ range N, (↑t⁻¹ : R) ^ (i + 1)) • stableSymmetricProj R n N f := by
  -- The member of `E f` in `N` variables is, by the definition of `E`, `E_N` of that of `f`.
  rw [stableSymmetricProj_apply]
  rfl

/-- **The defining property of the operator `E` in degree `n`**: on members in `N` variables it is
`t^{-N} D_N^1 - (t^{-1} + ⋯ + t^{-N})`. -/
theorem algebraMap_stableSymmetricProj_stableDifference (N : ℕ) (q : R) (t : Rˣ)
    (f : stableSymmetricSubmodule R n) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (stableSymmetricProj R n N (stableDifference n q t f)) =
      algebraMap R _ ((↑t⁻¹ : R) ^ N) *
          difference q (t : R) 1 (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) -
        algebraMap R _ (∑ i ∈ range N, (↑t⁻¹ : R) ^ (i + 1)) *
          algebraMap _ _ (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) := by
  rw [stableSymmetricProj_stableDifference, Submodule.coe_sub, Submodule.coe_smul,
    Submodule.coe_smul, map_sub, algebraMap.smul, algebraMap.smul, Algebra.smul_def,
    Algebra.smul_def, algebraMap_differenceEnd_apply]

/-- **Uniqueness of the operator `E` in degree `n`**: an operator on the symmetric functions of
degree `n` is `E` as soon as it acts on members in `N` variables as
`t^{-N} D_N^1 - (t^{-1} + ⋯ + t^{-N})` for one `N ≥ n`. -/
theorem eq_stableDifference_iff {N : ℕ} (hN : n ≤ N) {q : R} {t : Rˣ}
    {T : stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R n} :
    T = stableDifference n q t ↔ ∀ f,
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
          (stableSymmetricProj R n N (T f)) =
        algebraMap R _ ((↑t⁻¹ : R) ^ N) *
            difference q (t : R) 1 (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) -
          algebraMap R _ (∑ i ∈ range N, (↑t⁻¹ : R) ^ (i + 1)) *
            algebraMap _ _ (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) := by
  simp only [← algebraMap_stableSymmetricProj_stableDifference,
    (IsFractionRing.injective _ _).eq_iff, Subtype.coe_inj,
    (stableSymmetricProj_injective hN).eq_iff, LinearMap.ext_iff]

/-- **Macdonald's first difference operator on the members in `N` variables** of the symmetric
functions of degree `n`: `D_N^1` is `t^N E + (1 + t + ⋯ + t^{N-1})`. -/
theorem difference_one_stableSymmetricProj (N : ℕ) (q : R) (t : Rˣ)
    (f : stableSymmetricSubmodule R n) :
    difference q (t : R) 1 (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) =
      algebraMap R _ ((t : R) ^ N) * algebraMap (MvPolynomial (Fin N) R) _
          (stableSymmetricProj R n N (stableDifference n q t f)) +
        algebraMap R _ (∑ i ∈ range N, (t : R) ^ i) *
          algebraMap _ _ (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) := by
  have ht := map_mul_eq_one (algebraMap R (FractionRing (MvPolynomial (Fin N) R)))
    (pow_mul_pow_eq_one N t.mul_inv)
  rw [algebraMap_stableSymmetricProj_stableDifference, ← t.pow_mul_sum_inv_pow_succ, map_mul]
  linear_combination
    -difference q (t : R) 1 (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) * ht

/-- **The members of an eigenvector of Macdonald's operator `E`**: if `E f = c f`, then the member
`f_N` of `f` in any number `N` of variables satisfies
`D_N^1 f_N = (t^N c + (1 + t + ⋯ + t^{N-1})) f_N`. -/
theorem difference_one_stableSymmetricProj_of_stableDifference_eq_smul (N : ℕ) {q : R} {t : Rˣ}
    {c : R} {f : stableSymmetricSubmodule R n} (h : stableDifference n q t f = c • f) :
    difference q (t : R) 1 (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) =
      algebraMap R _ ((t : R) ^ N * c + ∑ i ∈ range N, (t : R) ^ i) *
        algebraMap (MvPolynomial (Fin N) R) _
          (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) := by
  rw [difference_one_stableSymmetricProj, h, map_smul, Submodule.coe_smul, algebraMap.smul,
    Algebra.smul_def, map_add, map_mul, add_mul, mul_assoc]

/-- **The eigenvectors of Macdonald's operator `E` in degree `n`**: for `N ≥ n`, `E f = c f` exactly
when the member `f_N` of `f` in `N` variables satisfies
`D_N^1 f_N = (t^N c + (1 + t + ⋯ + t^{N-1})) f_N`. -/
theorem stableDifference_eq_smul_iff {N : ℕ} (hN : n ≤ N) {q : R} {t : Rˣ} {c : R}
    {f : stableSymmetricSubmodule R n} :
    stableDifference n q t f = c • f ↔
      difference q (t : R) 1 (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) =
        algebraMap R _ ((t : R) ^ N * c + ∑ i ∈ range N, (t : R) ^ i) *
          algebraMap (MvPolynomial (Fin N) R) _
            (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) := by
  refine ⟨difference_one_stableSymmetricProj_of_stableDifference_eq_smul N, fun h ↦ ?_⟩
  -- Compare the members in `N` variables in the fraction field, after multiplying by `t^N`.
  refine stableSymmetricProj_injective hN (Subtype.ext (IsFractionRing.injective _
    (FractionRing (MvPolynomial (Fin N) R)) (mul_left_cancel₀
      ((t.isUnit.pow N).map (algebraMap R (FractionRing (MvPolynomial (Fin N) R)))).ne_zero ?_)))
  rw [difference_one_stableSymmetricProj, map_add, map_mul] at h
  rw [map_smul, Submodule.coe_smul, algebraMap.smul, Algebra.smul_def]
  linear_combination h

/-! ### Triangularity on the monomial symmetric functions -/

/-- The monomial coordinates of `E m_λ` in terms of the matrix of `D_n^1`. -/
private theorem stableMsymmBasis_repr_stableDifference_stableMsymm (q : R) (t : Rˣ)
    (lam μ : n.Partition) :
    (stableMsymmBasis R n).repr (stableDifference n q t (stableMsymm R lam)) μ =
      (↑t⁻¹ : R) ^ n * LinearMap.toMatrix (msymmBasis (Fin n) R n) (msymmBasis (Fin n) R n)
          (differenceEnd n q (t : R) 1 n) ⟨μ, by simpa using μ.card_parts_le⟩
            ⟨lam, by simpa using lam.card_parts_le⟩ -
        (∑ i ∈ range n, (↑t⁻¹ : R) ^ (i + 1)) * Finsupp.single lam 1 μ := by
  let lam' : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin n)} :=
    ⟨lam, by simpa using lam.card_parts_le⟩
  let μ' : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin n)} :=
    ⟨μ, by simpa using μ.card_parts_le⟩
  have hlam : msymmBasis (Fin n) R n lam' = stableSymmetricProj R n n (stableMsymm R lam) :=
    Subtype.ext (by simp [lam'])
  -- The coordinates of a symmetric function are those of its member in `n` variables.
  have hrepr (f : stableSymmetricSubmodule R n) :
      (stableMsymmBasis R n).repr f μ =
        (msymmBasis (Fin n) R n).repr (stableSymmetricProj R n n f) μ' :=
    (msymmBasis_repr_stableSymmetricProj f μ').symm
  rw [hrepr, stableSymmetricProj_stableDifference, LinearMap.toMatrix_apply, hlam]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  rw [msymmBasis_repr_stableSymmetricProj, stableMsymmBasis_repr_stableMsymm]

/-- **Macdonald's operator `E` is triangular on the monomial symmetric functions**: `E m_λ` is a
combination of the `m_μ` with `μ` dominated by `λ`. -/
@[grind →]
theorem dominates_of_stableMsymmBasis_repr_stableDifference_ne_zero {q : R} {t : Rˣ}
    {lam μ : n.Partition}
    (h : (stableMsymmBasis R n).repr
      (stableDifference n q t (stableMsymm R lam)) μ ≠ 0) : lam.Dominates μ := by
  by_contra hdom
  have hne : lam ≠ μ := fun h' ↦ hdom (h' ▸ lam.dominates_refl)
  refine h ?_
  rw [stableMsymmBasis_repr_stableDifference_stableMsymm,
    toMatrix_differenceEnd_apply_eq_zero _ _ _ _ hdom, Finsupp.single_eq_of_ne' hne, mul_zero,
    mul_zero, sub_zero]

/-- **The diagonal coefficients of Macdonald's operator `E`**: the coefficient of `m_λ` in `E m_λ`
is `∑_i (q^{λ_i} - 1) t^{-(i + 1)}`, the sum running over the parts `λ₀ ≥ λ₁ ≥ ⋯` of `λ`. -/
@[simp]
theorem stableMsymmBasis_repr_stableDifference_self (q : R) (t : Rˣ)
    (lam : n.Partition) :
    (stableMsymmBasis R n).repr (stableDifference n q t (stableMsymm R lam)) lam =
      ∑ i ∈ range lam.parts.card,
        (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1) := by
  rw [stableMsymmBasis_repr_stableDifference_stableMsymm, toMatrix_differenceEnd_apply_self,
    Multiset.esymm_one, ← Finset.sum_eq_multiset_sum,
    Fin.sum_univ_eq_sum_range fun i ↦ q ^ (ofPartition lam).rowLen i * (t : R) ^ (n - 1 - i),
    Finsupp.single_eq_same, mul_one, mul_sum, ← sum_sub_distrib]
  -- The rows beyond the parts of `λ` contribute nothing.
  rw [sum_subset (range_subset_range.2 lam.card_parts_le) fun i _ hi ↦ by
    simp [Nat.eq_zero_of_not_pos fun h ↦ hi (mem_range.2 (rowLen_ofPartition_pos_iff.1 h))]]
  refine sum_congr rfl fun i hi ↦ ?_
  have hn : n = i + 1 + (n - 1 - i) := by have := mem_range.1 hi; omega
  have ht : (↑t⁻¹ : R) ^ n = (↑t⁻¹ : R) ^ (i + 1) * (↑t⁻¹ : R) ^ (n - 1 - i) := by
    rw [← pow_add, ← hn]
  linear_combination q ^ (ofPartition lam).rowLen i * (t : R) ^ (n - 1 - i) * ht +
    q ^ (ofPartition lam).rowLen i * (↑t⁻¹ : R) ^ (i + 1) *
      pow_mul_pow_eq_one (n - 1 - i) t.inv_mul

/-- **The elementary symmetric functions are eigenvectors of Macdonald's operator `E`**:
`E e_n = (q - 1) (t^{-1} + ⋯ + t^{-n}) e_n`. -/
@[simp]
theorem stableDifference_stableEsymm (q : R) (t : Rˣ) (n : ℕ) :
    stableDifference n q t (stableEsymm R n) =
      ((q - 1) * ∑ i ∈ range n, (↑t⁻¹ : R) ^ (i + 1)) • stableEsymm R n := by
  -- The eigenvalue of `D_n^1` at `e_n` is `q (1 + t + ⋯ + t^{n-1})`.
  have hsum : ∑ i : Fin n, (if (i : ℕ) < n then q else 1) * (t : R) ^ (n - 1 - (i : ℕ)) =
      q * ∑ i ∈ range n, (t : R) ^ i := by
    simp only [Fin.is_lt, ite_true, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range fun i ↦ (t : R) ^ (n - 1 - i), sum_range_reflect]
  rw [stableDifference_eq_smul_iff le_rfl, coe_stableSymmetricProj_stableEsymm, difference_esymm,
    Multiset.esymm_one, ← Finset.sum_eq_multiset_sum, hsum, ← t.pow_mul_sum_inv_pow_succ]
  congr 2
  ring

/-! ### The operator on the ring of symmetric functions -/

/-- **Macdonald's operator `E` on the ring of symmetric functions**, for a unit `t`: the linear
operator that preserves the degree and is `TauCeti.Macdonald.stableDifference n q t` in
degree `n`. -/
noncomputable def symmetricFunctionDifference (q : R) (t : Rˣ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  DirectSum.lmap fun n ↦ stableDifference n q t

/-- **The operator `E` preserves the degree**: on a symmetric function of degree `n` it is
`TauCeti.Macdonald.stableDifference n q t`. -/
@[simp]
theorem symmetricFunctionDifference_of (q : R) (t : Rˣ) (f : stableSymmetricSubmodule R n) :
    symmetricFunctionDifference q t (DirectSum.of _ n f) =
      DirectSum.of _ n (stableDifference n q t f) := by
  rw [symmetricFunctionDifference]
  exact DirectSum.lmap_of (fun n ↦ stableDifference n q t) n f

/-- The homogeneous components of `E x` are the images of the homogeneous components of `x`. -/
@[simp]
theorem symmetricFunctionDifference_apply (q : R) (t : Rˣ) (x : SymmetricFunction R) (n : ℕ) :
    symmetricFunctionDifference q t x n = stableDifference n q t (x n) :=
  DirectSum.lmap_apply _ x n

/-- The operator `E` sends `1` to `0`. -/
@[simp]
theorem symmetricFunctionDifference_one (q : R) (t : Rˣ) :
    symmetricFunctionDifference q t (1 : SymmetricFunction R) = 0 := by
  have h := stableDifference_stableEsymm q t 0
  rw [← SymmetricFunction.of_stableEsymm_zero, symmetricFunctionDifference_of, h]
  simp

end TauCeti.Macdonald
