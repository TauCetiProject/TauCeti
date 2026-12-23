/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.Combinatorics.Young.StandardTableau.Skew
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import TauCeti.Combinatorics.Enumerative.Partition.MergeCount
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Data.Finsupp.Antidiagonal

/-!
# The squarefree coefficients and the exponential specialization

The **squarefree coefficient** `sf(f)` of a symmetric function `f` of degree `n` is the coefficient
of the squarefree monomial `x₀ x₁ ⋯ x_{n-1}` in its specialization to `n` variables, that is, its
coordinate at the monomial symmetric function `m_(1ⁿ)`. By symmetry it is the coefficient of every
squarefree monomial `∏_{i ∈ S} xᵢ` with `#S = n`, in every alphabet
(`TauCeti.SymmetricFunction.coeff_sum_single_specialization`), and it is the pairing `⟨f, h_1ⁿ⟩`
for the Hall inner product. On all of `Λ_R`, `TauCeti.SymmetricFunction.squarefreeCoeff R n` reads
`sf` off the homogeneous component of degree `n`.

Splitting a squarefree monomial of degree `N` into two squarefree monomials amounts to choosing a
subset of its variables, so the squarefree coefficients satisfy the Leibniz rule
`sf_N(f g) = ∑_{i + j = N} C(N, i) sf_i(f) sf_j(g)` over every commutative ring
(`TauCeti.SymmetricFunction.squarefreeCoeff_mul`). For `f` of degree `n` and `g` of degree `m` it
reads `sf(f g) = C(n + m, n) sf(f) sf(g)`
(`TauCeti.SymmetricFunction.squarefreeCoeff_of_mul_of`). The squarefree coefficient of a Schur
function `s_λ` is the Kostka number `K_{λ (1ⁿ)}`, the number `f^λ` of standard tableaux of shape
`λ`; so `sf(h_n) = sf(e_n) = 1`, while `sf(p_1) = 1` and `sf(p_n) = 0` for `n ≥ 2`.

Over a `ℚ`-algebra the Leibniz rule says that `ex(f) = ∑_n sf(f_n) tⁿ / n!` is multiplicative:
this is the **exponential specialization**
`TauCeti.SymmetricFunction.exponentialSpecialization R : Λ_R →ₐ[R] R⟦t⟧`. It sends `p_1` to `t`
and `p_n` to `0` for `n ≥ 2`, and is the only algebra homomorphism doing so
(`TauCeti.SymmetricFunction.eq_exponentialSpecialization`). It sends `h_n` and `e_n` to `tⁿ / n!`
and `s_λ` to `f^λ tⁿ / n!`.

## Main definitions

* `TauCeti.SymmetricFunction.squarefreeCoeff R n`: the squarefree coefficient in degree `n`, the
  coordinate at `m_(1ⁿ)`.
* `TauCeti.SymmetricFunction.exponentialSpecialization R`: the exponential specialization
  `Λ_R →ₐ[R] R⟦t⟧`, for a `ℚ`-algebra `R`.

## Main results

* `TauCeti.SymmetricFunction.hallInner_of_stableHsymm_one_pow_right`: `⟨x, h_1ⁿ⟩ = sf_n(x)`.
* `TauCeti.SymmetricFunction.squarefreeCoeff_of_mul_of`: `sf(f g) = C(n + m, n) sf(f) sf(g)`.
* `TauCeti.SymmetricFunction.squarefreeCoeff_of_stableSchur`: `sf(s_λ) = f^λ`.
* `TauCeti.SymmetricFunction.exponentialSpecialization_of_stablePsum_one`,
  `TauCeti.SymmetricFunction.exponentialSpecialization_of_stablePsum`,
  `TauCeti.SymmetricFunction.eq_exponentialSpecialization`: `ex` is the algebra homomorphism with
  `ex(p_1) = t` and `ex(p_n) = 0` for `n ≥ 2`.
* `TauCeti.SymmetricFunction.exponentialSpecialization_of_stableHsymm`,
  `TauCeti.SymmetricFunction.exponentialSpecialization_of_stableEsymm`,
  `TauCeti.SymmetricFunction.exponentialSpecialization_of_stableSchur`:
  `ex(h_n) = ex(e_n) = tⁿ / n!` and `ex(s_λ) = f^λ tⁿ / n!`.
* `TauCeti.SymmetricFunction.exponentialSpecialization_hsymmInt`,
  `TauCeti.SymmetricFunction.exponentialSpecialization_esymmInt`: the values at `h_m` and `e_m`
  for an integer `m`, which vanish for `m < 0`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 3, Example 5: the exponential specialization.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.8: the exponential specialization
  `ex`, with `ex(p_1) = t`, `ex(p_n) = 0` for `n ≥ 2`, and `ex(s_λ) = f^λ tⁿ / n!`.
-/

public section

namespace TauCeti

open MvPolynomial DirectSum Finset

namespace SymmetricFunction

section CommRing

variable {R : Type*} [CommRing R] {n m : ℕ}

variable (R) in
/-- **The squarefree coefficient in degree `n`** of a symmetric function: the coordinate of its
homogeneous component of degree `n` at the monomial symmetric function `m_(1ⁿ)`, that is, the
coefficient of `x₀ x₁ ⋯ x_{n-1}` in its specialization to `n` variables
(`TauCeti.SymmetricFunction.coeff_sum_single_specialization`). -/
noncomputable def squarefreeCoeff (n : ℕ) : SymmetricFunction R →ₗ[R] R :=
  (monomialBasis R).coord ⟨n, Nat.Partition.ones n⟩

/-- The squarefree coefficient in degree `n` is the coordinate of the homogeneous component of
degree `n` at `m_(1ⁿ)`. -/
theorem squarefreeCoeff_apply (n : ℕ) (x : SymmetricFunction R) :
    squarefreeCoeff R n x = (stableMsymmBasis R n).repr (x n) (Nat.Partition.ones n) := by
  rw [squarefreeCoeff, Module.Basis.coord_apply, monomialBasis_repr_apply]

/-- The squarefree coefficient in degree `n` of a symmetric function of degree `n` is its
coordinate at `m_(1ⁿ)`. -/
theorem squarefreeCoeff_of (f : stableSymmetricSubmodule R n) :
    squarefreeCoeff R n (of _ n f) = (stableMsymmBasis R n).repr f (Nat.Partition.ones n) := by
  rw [squarefreeCoeff_apply, of_eq_same]

/-- **The squarefree coefficient is the pairing with a power of `h_1`**: `⟨x, h_1ⁿ⟩ = sf_n(x)`.

Not a `simp` lemma: at a Schur function `x` it would compete with
`TauCeti.SymmetricFunction.hallInner_of_stableSchur_left`. -/
theorem hallInner_of_stableHsymm_one_pow_right (n : ℕ) (x : SymmetricFunction R) :
    hallInner R x (of _ 1 (stableHsymm R 1) ^ n) = squarefreeCoeff R n x := by
  have h : (of _ 1 (stableHsymm R 1) ^ n : SymmetricFunction R) =
      of _ n (stableHsymmPart R (Nat.Partition.ones n)) := by
    rw [of_stableHsymmPart, Nat.Partition.ones_parts, Multiset.map_replicate,
      Multiset.prod_replicate]
  rw [h, hallInner_comm, hallInner_of_left, stableHallInner_stableHsymmPart_left,
    squarefreeCoeff_apply]

/-- A symmetric function of degree `n` has no squarefree coefficient in any other degree. -/
@[simp]
theorem squarefreeCoeff_of_of_ne (h : n ≠ m) (f : stableSymmetricSubmodule R n) :
    squarefreeCoeff R m (of _ n f) = 0 := by
  rw [squarefreeCoeff_apply, of_eq_of_ne _ _ _ h.symm, map_zero, _root_.zero_apply]

/-- **The squarefree coefficients of the unit**: `sf_0(1) = 1`, and `sf_n(1) = 0` for `n ≠ 0`. -/
@[simp]
theorem squarefreeCoeff_one (n : ℕ) :
    squarefreeCoeff R n 1 = if n = 0 then 1 else 0 := by
  rw [← of_stableSymmetricOne]
  split_ifs with hn
  · subst hn
    rw [squarefreeCoeff_of, stableMsymmBasis_repr_stableSymmetricOne,
      Subsingleton.elim (Nat.Partition.ones 0) (.indiscrete 0), Finsupp.single_eq_same]
  · exact squarefreeCoeff_of_of_ne (Ne.symm hn) _

/-- **The squarefree coefficients of a specialization are squarefree coefficients**: in any
alphabet `Fin d`, the coefficient of the squarefree monomial `∏_{i ∈ S} xᵢ` in the specialization of
a symmetric function `x` is `sf_{#S}(x)`. -/
theorem coeff_sum_single_specialization {d : ℕ} (x : SymmetricFunction R) (S : Finset (Fin d)) :
    (specialization R d x).coeff (∑ i ∈ S, Finsupp.single i 1) = squarefreeCoeff R #S x := by
  have hdeg : (∑ i ∈ S, Finsupp.single i 1 : Fin d →₀ ℕ).degree = #S := by simp [map_sum]
  have h := coeff_homogeneousComponent (n := #S) (φ := specialization R d x)
    (∑ i ∈ S, Finsupp.single i 1)
  rw [ite_eq_left hdeg] at h
  rw [← h, homogeneousComponent_specialization, coeff_stableSymmetricProj _ _ hdeg,
    weightPartition_sum_single_one, squarefreeCoeff_apply]

/-- **The Leibniz rule for the squarefree coefficients**:
`sf_N(x y) = ∑_{i + j = N} C(N, i) sf_i(x) sf_j(y)`, since splitting the squarefree monomial
`x₀ ⋯ x_{N-1}` into two monomials amounts to choosing a subset of its letters. -/
theorem squarefreeCoeff_mul (N : ℕ) (x y : SymmetricFunction R) :
    squarefreeCoeff R N (x * y) = ∑ p ∈ antidiagonal N,
      (N.choose p.1 : R) * squarefreeCoeff R p.1 x * squarefreeCoeff R p.2 y := by
  -- Split the squarefree monomial `x₀ ⋯ x_{N-1}` over the subsets `t` of its letters.
  have hsplit : squarefreeCoeff R N (x * y) = ∑ t ∈ (univ : Finset (Fin N)).powerset,
      squarefreeCoeff R #t x * squarefreeCoeff R (N - #t) y := by
    have h := coeff_sum_single_specialization (x * y) (univ : Finset (Fin N))
    rw [card_univ, Fintype.card_fin] at h
    rw [← h, map_mul, coeff_mul, Finsupp.sum_antidiagonal_sum_single_one]
    refine sum_congr rfl fun t _ => ?_
    rw [coeff_sum_single_specialization, coeff_sum_single_specialization, card_univ_sdiff,
      Fintype.card_fin]
  -- Group the subsets by their size.
  rw [hsplit,
    sum_powerset_apply_card (fun k => squarefreeCoeff R k x * squarefreeCoeff R (N - k) y),
    card_univ, Fintype.card_fin, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (N.choose i : R) * squarefreeCoeff R i x * squarefreeCoeff R j y)]
  exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul, mul_assoc]

/-- **The squarefree coefficient of a product of homogeneous symmetric functions**: for `f` of
degree `n` and `g` of degree `m`, `sf(f g) = C(n + m, n) sf(f) sf(g)`. -/
theorem squarefreeCoeff_of_mul_of (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) :
    squarefreeCoeff R (n + m) (of _ n f * of _ m g) =
      ((n + m).choose n : R) * squarefreeCoeff R n (of _ n f) * squarefreeCoeff R m (of _ m g) := by
  rw [squarefreeCoeff_mul, sum_eq_single (n, m) (fun p hp hpnm => ?_) fun h => ?_]
  · have hpn : p.1 ≠ n := fun h => hpnm (Prod.ext h (by have := mem_antidiagonal.mp hp; omega))
    rw [squarefreeCoeff_of_of_ne hpn.symm, mul_zero, zero_mul]
  · exact (h (mem_antidiagonal.mpr rfl)).elim

/-- **The squarefree coefficient of a Schur function counts the standard tableaux**:
`sf(s_λ) = K_{λ (1ⁿ)} = f^λ`, the number of standard Young tableaux of the shape of `λ`. -/
@[simp]
theorem squarefreeCoeff_of_stableSchur (μ : n.Partition) :
    squarefreeCoeff R n (of _ n (stableSchur R μ)) =
      standardCount (YoungDiagram.ofPartition μ) := by
  rw [squarefreeCoeff_of, stableMsymmBasis_repr_stableSchur, kostkaNumber_ones]

/-- The squarefree coefficient of the complete homogeneous symmetric function: `sf(h_n) = 1`. -/
@[simp]
theorem squarefreeCoeff_of_stableHsymm (n : ℕ) :
    squarefreeCoeff R n (of _ n (stableHsymm R n)) = 1 := by
  rw [← stableSchur_indiscrete, squarefreeCoeff_of_stableSchur,
    standardCount_eq_one_of_colLen_le_one (YoungDiagram.colLen_ofPartition_indiscrete_le_one n),
    Nat.cast_one]

/-- The squarefree coefficient of the elementary symmetric function: `sf(e_n) = 1`. -/
@[simp]
theorem squarefreeCoeff_of_stableEsymm (n : ℕ) :
    squarefreeCoeff R n (of _ n (stableEsymm R n)) = 1 := by
  rw [← stableSchur_ones, squarefreeCoeff_of_stableSchur,
    standardCount_eq_one_of_rowLen_le_one (YoungDiagram.rowLen_ofPartition_ones_le_one n 0),
    Nat.cast_one]

/-- **The squarefree coefficients of the power sums**: `sf(p_1) = 1`, and `sf(p_n) = 0` for
`n ≥ 2`, since `x₀ ⋯ x_{n-1}` is not a power of a single letter. -/
@[simp]
theorem squarefreeCoeff_of_stablePsum (hn : n ≠ 0) :
    squarefreeCoeff R n (of _ n (stablePsum R hn)) = if n = 1 then 1 else 0 := by
  rw [← stablePsumPart_indiscrete R hn, squarefreeCoeff_of, stableMsymmBasis_repr_stablePsumPart]
  split_ifs with h1
  · subst h1
    rw [Subsingleton.elim (Nat.Partition.ones 1) (.indiscrete 1)]
    simp [Nat.Partition.mergeCount_self]
  · -- The single part `n` cannot be merged into the `n` parts `1` of `(1ⁿ)`.
    have h : (Nat.Partition.indiscrete n).mergeCount (Nat.Partition.ones n) = 0 := by
      by_contra h
      have h' := congrArg Nat.Partition.parts (Nat.Partition.dominates_indiscrete_iff.mp
        (Nat.Partition.dominates_of_mergeCount_ne_zero h))
      rw [Nat.Partition.ones_parts, Nat.Partition.indiscrete_parts hn] at h'
      exact h1 (by simpa using congrArg Multiset.card h')
    rw [h, Nat.cast_zero]

end CommRing

section Rat

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}

variable (R) in
/-- The exponential specialization as a linear map: `x ↦ ∑_n sf_n(x) tⁿ / n!`. -/
private noncomputable def exponentialSpecializationLinearMap :
    SymmetricFunction R →ₗ[R] PowerSeries R where
  toFun x := PowerSeries.mk fun n => (n.factorial : ℚ)⁻¹ • squarefreeCoeff R n x
  map_add' x y := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add, smul_add]
  map_smul' r x := by
    ext n
    simp only [PowerSeries.coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply, mul_smul_comm]

private theorem exponentialSpecializationLinearMap_apply (x : SymmetricFunction R) :
    exponentialSpecializationLinearMap R x =
      PowerSeries.mk fun n => (n.factorial : ℚ)⁻¹ • squarefreeCoeff R n x :=
  (rfl)

private theorem coeff_exponentialSpecializationLinearMap (n : ℕ) (x : SymmetricFunction R) :
    PowerSeries.coeff n (exponentialSpecializationLinearMap R x) =
      (n.factorial : ℚ)⁻¹ • squarefreeCoeff R n x := by
  rw [exponentialSpecializationLinearMap_apply, PowerSeries.coeff_mk]

variable (R) in
/-- **The exponential specialization** `ex : Λ_R →ₐ[R] R⟦t⟧` over a `ℚ`-algebra `R`:
`ex(x) = ∑_n sf_n(x) tⁿ / n!`, with `sf_n(x)` the squarefree coefficient of `x` in degree `n`. It is
multiplicative by the Leibniz rule `TauCeti.SymmetricFunction.squarefreeCoeff_mul`, and its
coefficients are read off by `TauCeti.SymmetricFunction.coeff_exponentialSpecialization`. -/
noncomputable def exponentialSpecialization : SymmetricFunction R →ₐ[R] PowerSeries R :=
  AlgHom.ofLinearMap (exponentialSpecializationLinearMap R)
    (PowerSeries.ext fun n => by
      rw [coeff_exponentialSpecializationLinearMap, squarefreeCoeff_one, PowerSeries.coeff_one]
      split_ifs with hn
      · rw [hn, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
      · exact smul_zero _)
    fun x y => PowerSeries.ext fun N => by
      rw [coeff_exponentialSpecializationLinearMap, squarefreeCoeff_mul, PowerSeries.coeff_mul,
        smul_sum]
      refine sum_congr rfl fun p hp => ?_
      -- The weights match: `C(i + j, i) / (i + j)! = 1 / (i! j!)`.
      have hchoose : (N.factorial : ℚ)⁻¹ * N.choose p.1 =
          (p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹ := by
        rw [← mem_antidiagonal.mp hp, Nat.cast_add_choose, mul_div, inv_mul_cancel₀ (by positivity),
          one_div, mul_inv]
      rw [coeff_exponentialSpecializationLinearMap, coeff_exponentialSpecializationLinearMap,
        smul_mul_smul_comm, ← hchoose, mul_smul]
      -- The binomial coefficient acts on `R` through `ℚ`.
      rw [mul_assoc, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- **The coefficients of the exponential specialization**: the coefficient of `tⁿ` in `ex(x)` is
`sf_n(x) / n!`. -/
@[simp]
theorem coeff_exponentialSpecialization (n : ℕ) (x : SymmetricFunction R) :
    PowerSeries.coeff n (exponentialSpecialization R x) =
      (n.factorial : ℚ)⁻¹ • squarefreeCoeff R n x :=
  coeff_exponentialSpecializationLinearMap n x

/-- **The exponential specialization of a homogeneous symmetric function**: `f` of degree `n` goes
to `sf(f) tⁿ / n!`. -/
theorem exponentialSpecialization_of (f : stableSymmetricSubmodule R n) :
    exponentialSpecialization R (of _ n f) =
      ((n.factorial : ℚ)⁻¹ • squarefreeCoeff R n (of _ n f)) • PowerSeries.X ^ n := by
  ext k
  rw [coeff_exponentialSpecialization, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
  obtain rfl | hk := eq_or_ne k n
  · rw [ite_eq_left rfl, smul_eq_mul, mul_one]
  · rw [ite_eq_right hk, squarefreeCoeff_of_of_ne (Ne.symm hk), smul_zero, smul_eq_mul, mul_zero]

/-- **The exponential specialization of a homogeneous symmetric function with a natural number as
squarefree coefficient**: if `sf(f) = c` for `f` of degree `n`, then `ex(f) = c tⁿ / n!`. -/
theorem exponentialSpecialization_of_eq_natCast_div_smul {f : stableSymmetricSubmodule R n} {c : ℕ}
    (h : squarefreeCoeff R n (of _ n f) = c) :
    exponentialSpecialization R (of _ n f) = ((c : ℚ) / n.factorial) • PowerSeries.X ^ n := by
  rw [exponentialSpecialization_of, h, smul_assoc]
  -- The natural number `c` acts on `R⟦t⟧` through `R` and through `ℚ` alike.
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_eq_div]

/-- **The exponential specialization of a Schur function**: `ex(s_λ) = f^λ tⁿ / n!`, with `f^λ`
the number of standard Young tableaux of the shape of `λ`. -/
@[simp]
theorem exponentialSpecialization_of_stableSchur (μ : n.Partition) :
    exponentialSpecialization R (of _ n (stableSchur R μ)) =
      ((standardCount (YoungDiagram.ofPartition μ) : ℚ) / n.factorial) • PowerSeries.X ^ n :=
  exponentialSpecialization_of_eq_natCast_div_smul (squarefreeCoeff_of_stableSchur μ)

/-- **The exponential specialization of a complete homogeneous symmetric function**:
`ex(h_n) = tⁿ / n!`. -/
@[simp]
theorem exponentialSpecialization_of_stableHsymm (n : ℕ) :
    exponentialSpecialization R (of _ n (stableHsymm R n)) =
      (n.factorial : ℚ)⁻¹ • PowerSeries.X ^ n := by
  rw [exponentialSpecialization_of, squarefreeCoeff_of_stableHsymm, smul_one_smul]

/-- **The exponential specialization of an elementary symmetric function**: `ex(e_n) = tⁿ / n!`. -/
@[simp]
theorem exponentialSpecialization_of_stableEsymm (n : ℕ) :
    exponentialSpecialization R (of _ n (stableEsymm R n)) =
      (n.factorial : ℚ)⁻¹ • PowerSeries.X ^ n := by
  rw [exponentialSpecialization_of, squarefreeCoeff_of_stableEsymm, smul_one_smul]

/-- **The exponential specialization of a complete homogeneous symmetric function of integer
degree**: `ex(h_m) = tᵐ / m!` for `m ≥ 0`, and `ex(h_m) = 0` for `m < 0`. -/
@[simp]
theorem exponentialSpecialization_hsymmInt (m : ℤ) :
    exponentialSpecialization R (hsymmInt R m) =
      if 0 ≤ m then (m.toNat.factorial : ℚ)⁻¹ • PowerSeries.X ^ m.toNat else 0 := by
  split_ifs with hm
  · rw [hsymmInt_of_nonneg hm, exponentialSpecialization_of_stableHsymm]
  · rw [hsymmInt_of_neg (not_le.mp hm), map_zero]

/-- **The exponential specialization of an elementary symmetric function of integer degree**:
`ex(e_m) = tᵐ / m!` for `m ≥ 0`, and `ex(e_m) = 0` for `m < 0`. -/
@[simp]
theorem exponentialSpecialization_esymmInt (m : ℤ) :
    exponentialSpecialization R (esymmInt R m) =
      if 0 ≤ m then (m.toNat.factorial : ℚ)⁻¹ • PowerSeries.X ^ m.toNat else 0 := by
  split_ifs with hm
  · rw [esymmInt_of_nonneg hm, exponentialSpecialization_of_stableEsymm]
  · rw [esymmInt_of_neg (not_le.mp hm), map_zero]

/-- **The exponential specialization of `p_1`** is the variable: `ex(p_1) = t`. -/
@[simp]
theorem exponentialSpecialization_of_stablePsum_one :
    exponentialSpecialization R (of _ 1 (stablePsum R one_ne_zero)) = PowerSeries.X := by
  rw [exponentialSpecialization_of, squarefreeCoeff_of_stablePsum]
  simp

/-- **The exponential specialization kills the higher power sums**: `ex(p_n) = 0` for `n ≥ 2`. -/
@[simp]
theorem exponentialSpecialization_of_stablePsum (hn : n ≠ 0) (h1 : n ≠ 1) :
    exponentialSpecialization R (of _ n (stablePsum R hn)) = 0 := by
  rw [exponentialSpecialization_of, squarefreeCoeff_of_stablePsum, ite_eq_right h1, smul_zero,
    zero_smul]

/-- **The exponential specialization is the only algebra homomorphism with `p_1 ↦ t` and
`p_n ↦ 0` for `n ≥ 2`**, the power sums generating the symmetric functions over a `ℚ`-algebra. -/
theorem eq_exponentialSpecialization {φ : SymmetricFunction R →ₐ[R] PowerSeries R}
    (h₁ : φ (of _ 1 (stablePsum R one_ne_zero)) = PowerSeries.X)
    (h : ∀ {n : ℕ} (hn : n ≠ 0), n ≠ 1 → φ (of _ n (stablePsum R hn)) = 0) :
    φ = exponentialSpecialization R := by
  refine algHom_ext_of_stablePsum fun r => ?_
  rcases r with _ | r
  · exact h₁.trans exponentialSpecialization_of_stablePsum_one.symm
  · rw [h _ (by omega), exponentialSpecialization_of_stablePsum _ (by omega)]

end Rat

end SymmetricFunction

end TauCeti
