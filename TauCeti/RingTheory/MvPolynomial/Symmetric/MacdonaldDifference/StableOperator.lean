/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Stability

/-!
# Macdonald's operator `E` on symmetric functions

Let `R` be a commutative domain, `q ∈ R` and `t ∈ Rˣ`. Macdonald's difference operators `D_N^r`
send symmetric polynomials of degree `n` in `N` variables to symmetric polynomials of degree `n`
(`TauCeti.Macdonald.difference_preserves_isHomogeneous`), so they are endomorphisms
`TauCeti.Macdonald.differenceEnd` of the module of these polynomials. The operators in different
numbers of variables are not compatible with setting the last variable to zero, but Macdonald's
normalisation of the first one,

`E_N = t^{-N} D_N^1 - ∑_{i=1}^N t^{-i}`,

is (`TauCeti.Macdonald.aeval_snoc_zero_normalizedDifference`): if `f` in `N + 1` variables becomes
`g` when its last variable is set to zero, then `E_{N+1} f` becomes `E_N g`. This is the case
`r = 0` of the restriction formula
`TauCeti.Macdonald.algebraMap_aeval_snoc_zero_of_eq_difference`, since `D_N^0` is the identity.
A symmetric function of degree `n` is a compatible family `(f_N)_N` of symmetric polynomials of
degree `n` (`TauCeti.stableSymmetricSubmodule`), so the operators `E_N` together define an
endomorphism `E` of the symmetric functions of degree `n` (`TauCeti.Macdonald.stableDifference`),
acting by `E_N` in `N` variables.

The operator `E` is triangular on the monomial symmetric functions:
`E m_λ = ∑_{μ ⊴ λ} c_{λμ} m_μ` with diagonal coefficient

`c_{λλ} = ∑_{i ≥ 1} (q^{λ_i} - 1) t^{-i}`

(`TauCeti.Macdonald.exists_sum_smul_stableMsymm_eq_stableDifference_stableMsymm`). This follows from
the triangularity of `D_N^1`
(`TauCeti.Macdonald.exists_algebraMap_sum_smul_msymm_eq_difference_msymm`), whose diagonal
coefficient `∑_{i < N} q^{λ_i} t^{N-1-i}` becomes `c_{λλ}` after the normalisation.
Unlike that of `D_N^1`, this coefficient does not depend on the number of variables. Macdonald
constructs the Macdonald functions `P_λ` in infinitely many variables as the eigenvectors of `E`,
using that for generic `q` and `t` the `c_{λλ}` are pairwise distinct and that `E` is self-adjoint
for the `(q, t)`-scalar product; neither fact is proved here.

## Main definitions

* `TauCeti.Macdonald.differenceEnd q t r n`: the operator `D_N^r` on the symmetric polynomials of
  degree `n` in `N` variables.
* `TauCeti.Macdonald.normalizedDifference q t N n`: the operator
  `E_N = t^{-N} D_N^1 - ∑_{i=1}^N t^{-i}` on the same module.
* `TauCeti.Macdonald.stableDifference q t n`: Macdonald's operator `E` on the symmetric functions of
  degree `n`.

## Main results

* `TauCeti.Macdonald.algebraMap_differenceEnd`, `TauCeti.Macdonald.algebraMap_normalizedDifference`:
  the values of `D_N^r` and `E_N` as rational functions.
* `TauCeti.Macdonald.aeval_snoc_zero_differenceEnd`: the restriction formula
  `(D_{N+1}^{r+1} f)|₀ = t^{r+1} D_N^{r+1} (f|₀) + t^r D_N^r (f|₀)` for the endomorphisms.
* `TauCeti.Macdonald.aeval_snoc_zero_normalizedDifference`: `(E_{N+1} f)|₀ = E_N (f|₀)`.
* `TauCeti.Macdonald.stableSymmetricProj_stableDifference`: `E` acts by `E_N` in `N` variables.
* `TauCeti.Macdonald.exists_sum_smul_msymm_eq_normalizedDifference_msymm`: `E_N` is triangular on
  the monomial symmetric polynomials, with diagonal coefficient
  `∑_{i < N} (q^{λ_i} - 1) t^{-(i+1)}`.
* `TauCeti.Macdonald.exists_sum_smul_stableMsymm_eq_stableDifference_stableMsymm`,
  `TauCeti.Macdonald.stableMsymmBasis_repr_stableDifference_stableMsymm_eq_zero`,
  `TauCeti.Macdonald.stableMsymmBasis_repr_stableDifference_stableMsymm_self`: `E` is triangular on
  the monomial symmetric functions, with diagonal coefficient `∑_{i < n} (q^{λ_i} - 1) t^{-(i+1)}`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, pp. 321–322: the operators `E_n`, their compatibility with the restriction
  maps, the operator `E` on `Λ_F` and its triangularity on the `m_λ`.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] [IsDomain R] {N n : ℕ}

/-! ### The difference operators as endomorphisms -/

/-- The polynomial `D_N^r f` of a symmetric polynomial `f` of degree `n`. -/
private theorem exists_eq_difference (q t : R) (r : ℕ)
    (f : symmetricHomogeneousSubmodule (Fin N) R n) :
    ∃ g : symmetricHomogeneousSubmodule (Fin N) R n,
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (g : MvPolynomial (Fin N) R) = difference q t r (f : MvPolynomial (Fin N) R) := by
  obtain ⟨hsymm, hhom⟩ := mem_symmetricHomogeneousSubmodule.1 f.property
  obtain ⟨g, hgsymm, hghom, hg⟩ :=
    difference_preserves_isHomogeneous q t r (f : MvPolynomial (Fin N) R) hsymm hhom
  exact ⟨⟨g, mem_symmetricHomogeneousSubmodule.2 ⟨hgsymm, hghom⟩⟩, hg⟩

omit [IsDomain R] in
/-- Two symmetric polynomials with the same image in the fraction field are equal. -/
private theorem eq_of_algebraMap_eq {f g : symmetricHomogeneousSubmodule (Fin N) R n}
    (h : algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
      (f : MvPolynomial (Fin N) R) = algebraMap _ _ (g : MvPolynomial (Fin N) R)) : f = g :=
  Subtype.ext (IsFractionRing.injective _ _ h)

/-- **Macdonald's difference operator `D_N^r` as an endomorphism of the symmetric polynomials of
degree `n` in `N` variables**: the rational function `D_N^r f` of such a polynomial `f` is again
one (`TauCeti.Macdonald.difference_preserves_isHomogeneous`). -/
noncomputable def differenceEnd (q t : R) (r n : ℕ) :
    Module.End R (symmetricHomogeneousSubmodule (Fin N) R n) where
  toFun f := (exists_eq_difference q t r f).choose
  map_add' f g := eq_of_algebraMap_eq <| by
    rw [(exists_eq_difference q t r (f + g)).choose_spec, Submodule.coe_add, difference_add,
      Submodule.coe_add, map_add, (exists_eq_difference q t r f).choose_spec,
      (exists_eq_difference q t r g).choose_spec]
  map_smul' a f := eq_of_algebraMap_eq <| by
    rw [(exists_eq_difference q t r (a • f)).choose_spec, RingHom.id_apply, SetLike.val_smul,
      SetLike.val_smul, smul_eq_C_mul, smul_eq_C_mul, difference_C_mul, map_mul,
      (exists_eq_difference q t r f).choose_spec,
      IsScalarTower.algebraMap_apply R (MvPolynomial (Fin N) R), algebraMap_eq]

/-- **The value of `D_N^r` as a rational function**: the image of
`TauCeti.Macdonald.differenceEnd q t r n f` in the fraction field is `D_N^r f`. -/
theorem algebraMap_differenceEnd (q t : R) (r : ℕ) (f : symmetricHomogeneousSubmodule (Fin N) R n) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
      (differenceEnd q t r n f : MvPolynomial (Fin N) R) =
        difference q t r (f : MvPolynomial (Fin N) R) :=
  (exists_eq_difference q t r f).choose_spec

/-- `D_N^r f` is the symmetric polynomial `g` exactly when the rational function `D_N^r f` is the
image of `g`. -/
theorem differenceEnd_eq_iff {q t : R} {r : ℕ} {f g : symmetricHomogeneousSubmodule (Fin N) R n} :
    differenceEnd q t r n f = g ↔
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (g : MvPolynomial (Fin N) R) = difference q t r (f : MvPolynomial (Fin N) R) := by
  refine ⟨fun h ↦ h ▸ algebraMap_differenceEnd q t r f, fun h ↦ eq_of_algebraMap_eq ?_⟩
  rw [algebraMap_differenceEnd, h]

/-- `D_N^0` is the identity. -/
@[simp]
theorem differenceEnd_zero (q t : R) : differenceEnd (N := N) q t 0 n = 1 :=
  LinearMap.ext fun f ↦
    differenceEnd_eq_iff.2 (difference_zero q t (f : MvPolynomial (Fin N) R)).symm

/-- **Restriction of the difference operators**: if setting the last variable to zero turns the
symmetric polynomial `f` in `N + 1` variables into `g`, then it turns `D_{N+1}^{r+1} f` into
`t^{r+1} D_N^{r+1} g + t^r D_N^r g`. -/
theorem aeval_snoc_zero_differenceEnd (q t : R) (r : ℕ)
    {f : symmetricHomogeneousSubmodule (Fin (N + 1)) R n}
    {g : symmetricHomogeneousSubmodule (Fin N) R n}
    (hfg : aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) (f : MvPolynomial _ R) = g) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (differenceEnd q t (r + 1) n f : MvPolynomial (Fin (N + 1)) R) =
      C (t ^ (r + 1)) * (differenceEnd q t (r + 1) n g : MvPolynomial (Fin N) R) +
        C (t ^ r) * (differenceEnd q t r n g : MvPolynomial (Fin N) R) := by
  refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) R)) ?_
  rw [algebraMap_aeval_snoc_zero_of_eq_difference (algebraMap_differenceEnd q t (r + 1) f), hfg]
  simp only [map_add, map_mul, algebraMap_differenceEnd, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

/-! ### Macdonald's normalisation `E_N` -/

/-- The scalar `∑_{i=1}^N t^{-i}` subtracted in `E_N`. -/
private noncomputable abbrev invGeomSum (t : Rˣ) (N : ℕ) : R :=
  ∑ i ∈ range N, ((t⁻¹ : Rˣ) : R) ^ (i + 1)

variable (N) in
/-- **Macdonald's operator `E_N = t^{-N} D_N^1 - ∑_{i=1}^N t^{-i}`** on the symmetric polynomials of
degree `n` in `N` variables, for a unit `t`. Unlike `D_N^1`, it is compatible with setting the last
variable to zero (`TauCeti.Macdonald.aeval_snoc_zero_normalizedDifference`), and it vanishes on the
constants. -/
noncomputable def normalizedDifference (q : R) (t : Rˣ) (n : ℕ) :
    Module.End R (symmetricHomogeneousSubmodule (Fin N) R n) :=
  ((t⁻¹ ^ N : Rˣ) : R) • differenceEnd q t 1 n - invGeomSum t N • 1

/-- `E_N f` as a polynomial: `t^{-N} D_N^1 f - (∑_{i=1}^N t^{-i}) f`. -/
theorem coe_normalizedDifference (q : R) (t : Rˣ)
    (f : symmetricHomogeneousSubmodule (Fin N) R n) :
    (normalizedDifference N q t n f : MvPolynomial (Fin N) R) =
      C ((t⁻¹ ^ N : Rˣ) : R) * (differenceEnd q (t : R) 1 n f : MvPolynomial (Fin N) R) -
        C (∑ i ∈ range N, ((t⁻¹ : Rˣ) : R) ^ (i + 1)) * (f : MvPolynomial (Fin N) R) := by
  simp [normalizedDifference, smul_eq_C_mul]

/-- **The value of `E_N` as a rational function**: `t^{-N} D_N^1 f - (∑_{i=1}^N t^{-i}) f`. -/
theorem algebraMap_normalizedDifference (q : R) (t : Rˣ)
    (f : symmetricHomogeneousSubmodule (Fin N) R n) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (normalizedDifference N q t n f : MvPolynomial (Fin N) R) =
      algebraMap R _ ((t⁻¹ ^ N : Rˣ) : R) * difference q (t : R) 1 (f : MvPolynomial (Fin N) R) -
        algebraMap R _ (∑ i ∈ range N, ((t⁻¹ : Rˣ) : R) ^ (i + 1)) *
          algebraMap (MvPolynomial (Fin N) R) _ (f : MvPolynomial (Fin N) R) := by
  rw [coe_normalizedDifference, map_sub, map_mul, map_mul, algebraMap_differenceEnd,
    ← algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- **Compatibility of `E_N` with restriction**: if setting the last variable to zero turns the
symmetric polynomial `f` in `N + 1` variables into `g`, then it turns `E_{N+1} f` into `E_N g`. -/
theorem aeval_snoc_zero_normalizedDifference (q : R) (t : Rˣ)
    {f : symmetricHomogeneousSubmodule (Fin (N + 1)) R n}
    {g : symmetricHomogeneousSubmodule (Fin N) R n}
    (hfg : aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) (f : MvPolynomial _ R) = g) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (normalizedDifference (N + 1) q t n f : MvPolynomial (Fin (N + 1)) R) =
      (normalizedDifference N q t n g : MvPolynomial (Fin N) R) := by
  have h := aeval_snoc_zero_differenceEnd q (t : R) 0 hfg
  rw [differenceEnd_zero, zero_add, pow_one, pow_zero, map_one, one_mul,
    one_apply_eq_self] at h
  rw [coe_normalizedDifference, coe_normalizedDifference, map_sub, map_mul, map_mul, aeval_C,
    aeval_C, h, hfg, sum_range_succ]
  simp only [algebraMap_eq, pow_succ, Units.val_mul, map_mul, map_add]
  have ht : C ((t⁻¹ : Rˣ) : R) * C (t : R) = (1 : MvPolynomial (Fin N) R) := by
    rw [← map_mul, Units.inv_mul, map_one]
  linear_combination
    (C ((t⁻¹ ^ N : Rˣ) : R) * (differenceEnd q (t : R) 1 n g : MvPolynomial (Fin N) R)) * ht

/-! ### Triangularity of `E_N` -/

omit [IsDomain R] in
/-- `t^{-N} t^{N-1-i} = t^{-(i+1)}` for `i < N`. -/
private theorem inv_pow_mul_pow_sub (t : Rˣ) {i : ℕ} (hi : i < N) :
    ((t⁻¹ ^ N : Rˣ) : R) * (t : R) ^ (N - 1 - i) = ((t⁻¹ : Rˣ) : R) ^ (i + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i + k + 1 - 1 - i = k by omega, show i + k + 1 = k + (i + 1) by omega, pow_add,
    Units.val_mul, mul_right_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow,
    inv_mul_cancel, one_pow, Units.val_one, one_mul, Units.val_pow_eq_pow_val]

/-- **`E_N` is triangular on the monomial symmetric polynomials.** For a partition `λ`,
`E_N m_λ = ∑_μ c_μ m_μ` with coefficients `c_μ ∈ R` that vanish unless `λ` dominates `μ`, and
diagonal coefficient `c_λ = ∑_{i < N} (q^{λ_i} - 1) t^{-(i+1)}`, where `λ_i` is the `i`-th largest
part of `λ` (zero for `i` beyond the number of parts). -/
theorem exists_sum_smul_msymm_eq_normalizedDifference_msymm (q : R) (t : Rˣ) (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = ∑ i : Fin N, (q ^ (ofPartition lam).rowLen i - 1) * ((t⁻¹ : Rˣ) : R) ^ ((i : ℕ) + 1) ∧
      ∑ μ, c μ • msymm (Fin N) R μ =
        (normalizedDifference N q t n
          ⟨msymm (Fin N) R lam, msymm_mem_symmetricHomogeneousSubmodule lam⟩ :
            MvPolynomial (Fin N) R) := by
  classical
  obtain ⟨c, hc, hclam, hcD⟩ := exists_algebraMap_sum_smul_msymm_eq_difference_msymm q (t : R) 1 lam
  set m : symmetricHomogeneousSubmodule (Fin N) R n :=
    ⟨msymm (Fin N) R lam, msymm_mem_symmetricHomogeneousSubmodule lam⟩
  have hD : (differenceEnd q (t : R) 1 n m : MvPolynomial (Fin N) R) =
      ∑ μ, c μ • msymm (Fin N) R μ :=
    IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) R))
      ((algebraMap_differenceEnd _ _ _ m).trans hcD.symm)
  refine ⟨fun μ ↦ ((t⁻¹ ^ N : Rˣ) : R) * c μ - if μ = lam then invGeomSum t N else 0,
    fun μ hμ ↦ ?_, ?_, ?_⟩
  · by_cases h : μ = lam
    · exact h ▸ lam.dominates_refl
    · exact hc μ fun h0 ↦ hμ (by simp [h0, h])
  · simp only [ite_true, hclam, Multiset.esymm_one, sum_map_val, mul_sum, invGeomSum,
      ← Fin.sum_univ_eq_sum_range, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, inv_pow_mul_pow_sub t i.is_lt]
    ring
  · rw [coe_normalizedDifference, hD]
    simp only [sub_smul, mul_smul, sum_sub_distrib, ite_smul, zero_smul,
      sum_ite_eq', mem_univ, ite_true, smul_eq_C_mul, invGeomSum, m, mul_sum]

/-! ### Macdonald's operator `E` on symmetric functions -/

/-- **Macdonald's operator `E`** on the symmetric functions of degree `n` over a domain `R`, for
`q ∈ R` and a unit `t`. It acts on a compatible family `(f_N)_N` member by member, by the operators
`E_N = t^{-N} D_N^1 - ∑_{i=1}^N t^{-i}` (`TauCeti.Macdonald.normalizedDifference`), which are
compatible with setting the last variable to zero. -/
noncomputable def stableDifference (q : R) (t : Rˣ) (n : ℕ) :
    Module.End R (stableSymmetricSubmodule R n) :=
  LinearMap.codRestrict _
    (LinearMap.pi fun d ↦ normalizedDifference d q t n ∘ₗ stableSymmetricProj R n d)
    fun f ↦ mem_stableSymmetricSubmodule.2 fun d ↦
      aeval_snoc_zero_normalizedDifference q t (aeval_snoc_zero_stableSymmetricProj d f)

/-- **`E` acts by `E_N` in `N` variables**: the projection of `E f` to the alphabet `Fin N` is
`E_N` applied to the projection of `f`. -/
@[simp]
theorem stableSymmetricProj_stableDifference (q : R) (t : Rˣ) (d : ℕ)
    (f : stableSymmetricSubmodule R n) :
    stableSymmetricProj R n d (stableDifference q t n f) =
      normalizedDifference d q t n (stableSymmetricProj R n d f) := by
  -- The member of `E f` in `d` variables is, by the definition of `E`, `E_d` of that of `f`.
  rw [stableSymmetricProj_apply]
  rfl

/-- **`E` is triangular on the monomial symmetric functions.** For a partition `λ` of `n`,
`E m_λ = ∑_μ c_μ m_μ` with coefficients `c_μ ∈ R` that vanish unless `λ` dominates `μ`, and
diagonal coefficient `c_λ = ∑_{i < n} (q^{λ_i} - 1) t^{-(i+1)}`, where `λ_i` is the `i`-th largest
part of `λ` (zero for `i` beyond the number of parts, so the sum may run over any range containing
the parts). -/
theorem exists_sum_smul_stableMsymm_eq_stableDifference_stableMsymm (q : R) (t : Rˣ)
    (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = ∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) * ((t⁻¹ : Rˣ) : R) ^ (i + 1) ∧
      ∑ μ, c μ • stableMsymm R μ = stableDifference q t n (stableMsymm R lam) := by
  obtain ⟨c, hc, hclam, hcE⟩ :=
    exists_sum_smul_msymm_eq_normalizedDifference_msymm (N := n) q t lam
  refine ⟨c, hc, hclam.trans (Fin.sum_univ_eq_sum_range (fun i ↦
    (q ^ (ofPartition lam).rowLen i - 1) * ((t⁻¹ : Rˣ) : R) ^ (i + 1)) n), ?_⟩
  refine stableSymmetricProj_injective le_rfl (Subtype.ext ?_)
  rw [stableSymmetricProj_stableDifference, map_sum, Submodule.coe_sum]
  simpa only [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableMsymm] using hcE.trans
    (congrArg _ (congrArg _ (Subtype.ext (coe_stableSymmetricProj_stableMsymm n lam).symm)))

/-- **The coordinates of `E m_λ` vanish off the partitions dominated by `λ`.** -/
theorem stableMsymmBasis_repr_stableDifference_stableMsymm_eq_zero (q : R) (t : Rˣ)
    {lam μ : n.Partition} (h : ¬lam.Dominates μ) :
    (stableMsymmBasis R n).repr (stableDifference q t n (stableMsymm R lam)) μ = 0 := by
  obtain ⟨c, hc, -, hcE⟩ := exists_sum_smul_stableMsymm_eq_stableDifference_stableMsymm q t lam
  rw [← hcE]
  simpa [← stableMsymmBasis_apply, Finsupp.single_apply] using not_imp_comm.1 (hc μ) h

/-- **The diagonal coordinate of `E m_λ`** is `∑_{i < n} (q^{λ_i} - 1) t^{-(i+1)}`, where `λ_i` is
the `i`-th largest part of `λ` (zero for `i` beyond the number of parts). -/
theorem stableMsymmBasis_repr_stableDifference_stableMsymm_self (q : R) (t : Rˣ)
    (lam : n.Partition) :
    (stableMsymmBasis R n).repr (stableDifference q t n (stableMsymm R lam)) lam =
      ∑ i ∈ range n, (q ^ (ofPartition lam).rowLen i - 1) * ((t⁻¹ : Rˣ) : R) ^ (i + 1) := by
  obtain ⟨c, -, hclam, hcE⟩ := exists_sum_smul_stableMsymm_eq_stableDifference_stableMsymm q t lam
  rw [← hcE, ← hclam]
  simp [← stableMsymmBasis_apply, Finsupp.single_apply]

end TauCeti.Macdonald
