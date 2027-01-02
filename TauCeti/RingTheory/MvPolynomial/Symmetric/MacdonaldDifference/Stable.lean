/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.StableOperator
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.BaseChange
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Specialization

/-!
# Eigenvectors of Macdonald's operator on the ring of symmetric functions

Let `R` be a commutative domain, `q : R` and `t` a unit of `R`. Macdonald's operator `E` on the
symmetric functions of degree `n` (`TauCeti.Macdonald.stableDifference`) acts on members in `N`
variables as `E_N = t^{-N} D_N^1 - (t^{-1} + t^{-2} + ⋯ + t^{-N})`, for Macdonald's first difference
operator `D_N^1` (`TauCeti.Macdonald.algebraMap_stableSymmetricProj_stableDifference`). A symmetric
function of degree `n` is determined by its member in `N` variables for any `N ≥ n`, so one such `N`
already determines `E` in degree `n` (`TauCeti.Macdonald.eq_stableDifference_iff`).

For `N ≥ n`, an eigenvector of `E` in degree `n` is the same as a symmetric function of degree `n`
whose member in `N` variables is an eigenvector of `D_N^1` with the corresponding eigenvalue
(`TauCeti.Macdonald.stableDifference_eq_smul_iff`). So the eigenvectors of `D_N^1` among the
symmetric polynomials of degree `n` in `N` variables lift to eigenvectors of `E`.

The operator `E` is triangular in dominance order on the monomial symmetric functions,

`E m_λ = (∑_i (q^{λ_i} - 1) t^{-i}) m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ`, with `i = 1, 2, …`,

the sum running over the parts of `λ`. Over the field `ℚ(q, t)` of rational functions in
independent indeterminates `q` and `t`, the Macdonald symmetric function `P_λ(q, t)` is the unique
eigenvector of `E` with this eigenvalue that is `m_λ` plus a combination of the `m_μ` with `μ`
strictly dominated by `λ`. For special values of the parameters such an eigenvector need not exist
or be unique. For the least partition `(1ⁿ)` there is no such `μ`, so `m_{(1ⁿ)} = e_n` is an
eigenvector for all `q` and `t`.

## Main definitions

* `TauCeti.Macdonald.symmetricFunctionDifference q t`: the operator `E` on `Λ_R`.

## Main results

* `TauCeti.Macdonald.algebraMap_stableSymmetricProj_stableDifference`: the operator `E` acts on
  members in `N` variables as `E_N`, as rational functions.
* `TauCeti.Macdonald.eq_stableDifference_iff`: this property for one `N ≥ n` characterizes `E` in
  degree `n`.
* `TauCeti.Macdonald.difference_one_stableSymmetricProj`: `D_N^1` on the members in `N` variables
  of symmetric functions of degree `n`, in terms of `E`.
* `TauCeti.Macdonald.stableDifference_eq_smul_iff`,
  `TauCeti.Macdonald.difference_one_stableSymmetricProj_of_stableDifference_eq_smul`: the
  eigenvectors of `E` in terms of their members.
* `TauCeti.Macdonald.stableSymmetricMap_stableDifference`: `E` is compatible with a change of
  coefficients.
* `TauCeti.Macdonald.dominates_of_stableMsymmBasis_repr_stableDifference_ne_zero`,
  `TauCeti.Macdonald.stableMsymmBasis_repr_stableDifference_self`: `E` is triangular on
  the monomial symmetric functions, with diagonal coefficients `∑_i (q^{λ_i} - 1) t^{-i}` summed
  over the parts of `λ`.
* `TauCeti.Macdonald.stableMsymmBasis_repr_stableDifference_stableMsymm_self_sub`: the differences
  of the diagonal coefficients of `E` are `t^{-n}` times those of the eigenvalues of `D_n^1`.
* `TauCeti.Macdonald.stableDifference_eq_sum_smul_iff`: the eigenvectors of `E` whose eigenvalue is
  the diagonal coefficient at `m_μ`, in terms of the eigenvalue of `D_N^1` at `μ`.
* `TauCeti.Macdonald.stableDifference_stableEsymm`: `e_n` is an eigenvector of `E`.
* `TauCeti.Macdonald.stableDifference_q_q_stableSchur`,
  `TauCeti.Macdonald.stableDifference_t_one_stableMsymm`: the Schur functions are eigenvectors of
  `E` at `t = q`, and the monomial symmetric functions are eigenvectors of `E` at `t = 1`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4: the operators `E_n` and `E`, their triangularity and their eigenvalues.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- **The defining property of the operator `E` in degree `n`**: on members in `N` variables it is
`t^{-N} D_N^1 - (t^{-1} + ⋯ + t^{-N})`. -/
theorem algebraMap_stableSymmetricProj_stableDifference (N : ℕ) (q : R) (t : Rˣ)
    (f : stableSymmetricSubmodule R n) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (stableSymmetricProj R n N (stableDifference q t n f)) =
      algebraMap R _ ((↑t⁻¹ : R) ^ N) *
          difference q (t : R) 1 (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) -
        algebraMap R _ (∑ i ∈ range N, (↑t⁻¹ : R) ^ (i + 1)) *
          algebraMap _ _ (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) := by
  rw [stableSymmetricProj_stableDifference, algebraMap_normalizedDifference,
    Units.val_pow_eq_pow_val]

/-- **Uniqueness of the operator `E` in degree `n`**: an operator on the symmetric functions of
degree `n` is `E` as soon as it acts on members in `N` variables as
`t^{-N} D_N^1 - (t^{-1} + ⋯ + t^{-N})` for one `N ≥ n`. -/
theorem eq_stableDifference_iff {N : ℕ} (hN : n ≤ N) {q : R} {t : Rˣ}
    {T : stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R n} :
    T = stableDifference q t n ↔ ∀ f,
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
          (stableSymmetricProj R n N (stableDifference q t n f)) +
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
    {c : R} {f : stableSymmetricSubmodule R n} (h : stableDifference q t n f = c • f) :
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
    stableDifference q t n f = c • f ↔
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

/-- **Macdonald's operator `E` is compatible with a change of coefficients** `φ : R →+* S` between
domains, which need not be injective: `φ (E_(q,t) f) = E_(φ q, φ t) (φ f)`. -/
@[simp]
theorem stableSymmetricMap_stableDifference {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S)
    (q : R) (t : Rˣ) (f : stableSymmetricSubmodule R n) :
    stableSymmetricMap φ n (stableDifference q t n f) =
      stableDifference (φ q) (Units.map φ t) n (stableSymmetricMap φ n f) := by
  -- Compare `D_n^1` on the members in `n` variables, before and after the change of coefficients.
  have h : algebraMap _ (FractionRing (MvPolynomial (Fin n) R))
      (C ((t : R) ^ n) * (stableSymmetricProj R n n (stableDifference q t n f)).val +
        C (∑ i ∈ range n, (t : R) ^ i) * (stableSymmetricProj R n n f).val) =
      difference q (t : R) 1 (stableSymmetricProj R n n f : MvPolynomial (Fin n) R) := by
    rw [difference_one_stableSymmetricProj]
    simp only [map_add, map_mul, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have h' := difference_one_stableSymmetricProj n (φ q) (Units.map φ t) (stableSymmetricMap φ n f)
  rw [coe_stableSymmetricProj_stableSymmetricMap, Units.coe_map, MonoidHom.coe_ofClass,
    ← algebraMap_map_eq_difference_map φ h] at h'
  simp only [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin n) S) (FractionRing _),
    ← map_mul, ← map_add, (IsFractionRing.injective _ _).eq_iff] at h'
  refine stableSymmetricProj_injective le_rfl (Subtype.ext (mul_left_cancel₀
    (((t.isUnit.pow n).map φ).map C).ne_zero ?_))
  simpa [algebraMap_eq] using h'

/-! ### Triangularity on the monomial symmetric functions -/

/-- **Macdonald's operator `E` is triangular on the monomial symmetric functions**: `E m_λ` is a
combination of the `m_μ` with `μ` dominated by `λ`. -/
@[grind →]
theorem dominates_of_stableMsymmBasis_repr_stableDifference_ne_zero {q : R} {t : Rˣ}
    {lam μ : n.Partition}
    (h : (stableMsymmBasis R n).repr
      (stableDifference q t n (stableMsymm R lam)) μ ≠ 0) : lam.Dominates μ :=
  not_not.1 fun hdom ↦ h (stableMsymmBasis_repr_stableDifference_stableMsymm_eq_zero q t hdom)

/-- **The diagonal coefficients of Macdonald's operator `E`**, summed over the parts of `λ`: the
coefficient of `m_λ` in `E m_λ` is `∑_i (q^{λ_i} - 1) t^{-(i + 1)}`, the sum running over the parts
`λ₀ ≥ λ₁ ≥ ⋯` of `λ`.

Not a `simp` lemma: `simp` uses
`TauCeti.Macdonald.stableMsymmBasis_repr_stableDifference_stableMsymm_self`, the same sum over
`i < n`. -/
theorem stableMsymmBasis_repr_stableDifference_self (q : R) (t : Rˣ)
    (lam : n.Partition) :
    (stableMsymmBasis R n).repr (stableDifference q t n (stableMsymm R lam)) lam =
      ∑ i ∈ range lam.parts.card,
        (q ^ (ofPartition lam).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1) := by
  rw [stableMsymmBasis_repr_stableDifference_stableMsymm_self]
  -- The rows beyond the parts of `λ` contribute nothing.
  exact (sum_subset (range_subset_range.2 lam.card_parts_le) fun i _ hi ↦ by
    simp [Nat.eq_zero_of_not_pos fun h ↦ hi (mem_range.2 (rowLen_ofPartition_pos_iff.1 h))]).symm

/-- **The diagonal coefficients of Macdonald's operator `E` through the eigenvalues of `D_n^1`**:
the coefficient of `m_λ` in `E m_λ` is `t^{-n} ∑_{i < n} q^{λ_i} t^{n-1-i} - (t^{-1} + ⋯ + t^{-n})`,
where `∑_{i < n} q^{λ_i} t^{n-1-i}` is the diagonal coefficient `TauCeti.Macdonald.eigenvalue` of
`D_n^1` at `m_λ`. -/
theorem stableMsymmBasis_repr_stableDifference_stableMsymm_self_eq_mul_eigenvalue_sub (q : R)
    (t : Rˣ) (lam : n.Partition) :
    (stableMsymmBasis R n).repr (stableDifference q t n (stableMsymm R lam)) lam =
      (↑t⁻¹ : R) ^ n * eigenvalue q (t : R) n 1 lam - ∑ i ∈ range n, (↑t⁻¹ : R) ^ (i + 1) := by
  rw [stableMsymmBasis_repr_stableDifference_stableMsymm_self, eigenvalue_one,
    Fin.sum_univ_eq_sum_range (fun i ↦ q ^ (ofPartition lam).rowLen i * (t : R) ^ (n - 1 - i)) n,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  -- `t^{-n} t^{n-1-i} = t^{-(i+1)}` for `i < n`.
  have ht : (↑t⁻¹ : R) ^ n * (t : R) ^ (n - 1 - i) = (↑t⁻¹ : R) ^ (i + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
    rw [show i + k + 1 - 1 - i = k by omega, show i + k + 1 = i + 1 + k by omega, pow_add,
      mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  linear_combination (q ^ (ofPartition lam).rowLen i) * ht.symm

/-- **The differences of the diagonal coefficients of Macdonald's operator `E`** at `m_λ` and `m_ν`
are `t^{-n}` times the differences of the eigenvalues of `D_n^1` at `λ` and `ν`. -/
theorem stableMsymmBasis_repr_stableDifference_stableMsymm_self_sub (q : R) (t : Rˣ)
    (lam ν : n.Partition) :
    (stableMsymmBasis R n).repr (stableDifference q t n (stableMsymm R lam)) lam -
        (stableMsymmBasis R n).repr (stableDifference q t n (stableMsymm R ν)) ν =
      (↑t⁻¹ : R) ^ n * (eigenvalue q (t : R) n 1 lam - eigenvalue q (t : R) n 1 ν) := by
  simp only [stableMsymmBasis_repr_stableDifference_stableMsymm_self_eq_mul_eigenvalue_sub,
    sub_sub_sub_cancel_right, ← mul_sub]

/-- **The eigenvectors of Macdonald's operator `E` for the eigenvalue at `μ`**: for `N ≥ n`, a
symmetric function `f` of degree `n` is an eigenvector of `E` with the diagonal coefficient
`∑_{i < n} (q^{μ_i} - 1) t^{-(i+1)}` of `E` at `m_μ` as eigenvalue exactly when its member in `N`
variables is an eigenvector of `D_N^1` with eigenvalue `∑_{i < N} q^{μ_i} t^{N-1-i}`
(`TauCeti.Macdonald.eigenvalue`). -/
theorem stableDifference_eq_sum_smul_iff {N : ℕ} (hN : n ≤ N) {q : R} {t : Rˣ} (μ : n.Partition)
    {f : stableSymmetricSubmodule R n} :
    stableDifference q t n f =
        (∑ i ∈ range n, (q ^ (ofPartition μ).rowLen i - 1) * (↑t⁻¹ : R) ^ (i + 1)) • f ↔
      difference q (t : R) 1 (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) =
        algebraMap R _ (eigenvalue q (t : R) N 1 μ) * algebraMap (MvPolynomial (Fin N) R) _
          (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  -- The two eigenvalues correspond to each other under `D_N^1 = t^N E + (1 + t + ⋯ + t^{N-1})`.
  have h : (t : R) ^ (n + k) * ∑ i ∈ range n, (q ^ (ofPartition μ).rowLen i - 1) *
      (↑t⁻¹ : R) ^ (i + 1) + ∑ i ∈ range (n + k), (t : R) ^ i =
      eigenvalue q (t : R) (n + k) 1 μ := by
    rw [← stableMsymmBasis_repr_stableDifference_stableMsymm_self,
      stableMsymmBasis_repr_stableDifference_stableMsymm_self_eq_mul_eigenvalue_sub,
      eigenvalue_one_add q _ k μ.card_parts_le, add_comm n k, sum_range_add]
    simp only [pow_add, ← mul_sum, ← t.pow_mul_sum_inv_pow_succ]
    linear_combination (t : R) ^ k * eigenvalue q (t : R) n 1 μ * pow_mul_pow_eq_one n t.mul_inv
  rw [stableDifference_eq_smul_iff hN, h]

/-- **The elementary symmetric functions are eigenvectors of Macdonald's operator `E`**:
`E e_n = (q - 1) (t^{-1} + ⋯ + t^{-n}) e_n`. -/
@[simp]
theorem stableDifference_stableEsymm (q : R) (t : Rˣ) (n : ℕ) :
    stableDifference q t n (stableEsymm R n) =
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

/-- **Schur functions are eigenvectors of Macdonald's operator `E` at `t = q`**, with eigenvalue the
diagonal coefficient `∑_{i < n} (q^{λ_i} - 1) q^{-(i+1)}` of `E` at `m_λ`. -/
@[simp]
theorem stableDifference_q_q_stableSchur (q : Rˣ) (lam : n.Partition) :
    stableDifference (q : R) q n (stableSchur R lam) =
      (∑ i ∈ range n, ((q : R) ^ (ofPartition lam).rowLen i - 1) * (↑q⁻¹ : R) ^ (i + 1)) •
        stableSchur R lam := by
  rw [stableDifference_eq_sum_smul_iff le_rfl, coe_stableSymmetricProj_stableSchur,
    difference_q_q_schurPoly]

/-- **Monomial symmetric functions are eigenvectors of Macdonald's operator `E` at `t = 1`**, with
eigenvalue `∑_{i < n} (q^{λ_i} - 1)`. -/
@[simp]
theorem stableDifference_t_one_stableMsymm (q : R) (lam : n.Partition) :
    stableDifference q 1 n (stableMsymm R lam) =
      (∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1)) • stableMsymm R lam := by
  have h := (stableDifference_eq_sum_smul_iff (q := q) (t := 1) (f := stableMsymm R lam)
    le_rfl lam).2 (by
      rw [coe_stableSymmetricProj_stableMsymm, Units.val_one, difference_t_one_msymm])
  simpa using h

/-! ### The operator on the ring of symmetric functions -/

/-- **Macdonald's operator `E` on the ring of symmetric functions**, for a unit `t`: the linear
operator that preserves the degree and is `TauCeti.Macdonald.stableDifference q t n` in
degree `n`. -/
noncomputable def symmetricFunctionDifference (q : R) (t : Rˣ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  DirectSum.lmap fun n ↦ stableDifference q t n

/-- **The operator `E` preserves the degree**: on a symmetric function of degree `n` it is
`TauCeti.Macdonald.stableDifference q t n`. -/
@[simp]
theorem symmetricFunctionDifference_of (q : R) (t : Rˣ) (f : stableSymmetricSubmodule R n) :
    symmetricFunctionDifference q t (DirectSum.of _ n f) =
      DirectSum.of _ n (stableDifference q t n f) := by
  rw [symmetricFunctionDifference]
  exact DirectSum.lmap_of (fun n ↦ stableDifference q t n) n f

/-- The homogeneous components of `E x` are the images of the homogeneous components of `x`. -/
@[simp]
theorem symmetricFunctionDifference_apply (q : R) (t : Rˣ) (x : SymmetricFunction R) (n : ℕ) :
    symmetricFunctionDifference q t x n = stableDifference q t n (x n) :=
  DirectSum.lmap_apply _ x n

/-- The operator `E` sends `1` to `0`. -/
@[simp]
theorem symmetricFunctionDifference_one (q : R) (t : Rˣ) :
    symmetricFunctionDifference q t (1 : SymmetricFunction R) = 0 := by
  have h := stableDifference_stableEsymm q t 0
  rw [← SymmetricFunction.of_stableEsymm_zero, symmetricFunctionDifference_of, h]
  simp

end TauCeti.Macdonald
