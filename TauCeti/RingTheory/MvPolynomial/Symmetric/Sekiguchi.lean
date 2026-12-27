/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Algebra.MvPolynomial.EulerOperator
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Symmetrizer
import TauCeti.Algebra.CharZero.NatCast
import TauCeti.Data.Fin.Basic
import TauCeti.RingTheory.MvPolynomial.Demazure.Staircase
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.AlternantQuotient

/-!
# Sekiguchi's differential operators

Let `δ = (N - 1, …, 1, 0)` and let `a_δ = ∏_{i < j} (xᵢ - xⱼ)` be the Vandermonde alternant in the
variables `x₀, …, x_{N-1}`. For parameters `α` and `u`, Sekiguchi's operator is

`S(u) = a_δ⁻¹ ∑_w sign(w) x^{w δ} ∏ᵢ (u + (w δ)ᵢ + α xᵢ ∂ᵢ)`,

the sum running over the permutations `w` of the variables. For generic `α`, for instance over
the field `ℚ(α)`, the Jack polynomials with parameter `α` are its symmetric eigenfunctions,
simultaneously for all `u`.

This file realises `S(u)` as an `R`-linear endomorphism `TauCeti.Jack.sekiguchi α u` of
`MvPolynomial (Fin N) R` over any commutative ring `R`, without division. For a symmetric
polynomial `f` the sum above is the antisymmetrization of its term `w = 1`, so that `S(u) f` is the
exact quotient `TauCeti.symmetrizer` of `x^δ ∏ᵢ (u + δᵢ + α xᵢ ∂ᵢ) f`, and this is the definition.
On a polynomial that is not symmetric, the value need not be the rational expression above, which
can then have poles. The theorem `TauCeti.Jack.alternant_mul_sekiguchi` recovers Sekiguchi's formula
on symmetric polynomials.

The operators `S(u)` are triangular on the monomial symmetric polynomials,

`S(u) m_λ = ∏ᵢ (u + N - 1 - i + α λᵢ) m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ`,

for a partition `λ` with at most `N` parts. The second-order Laplace–Beltrami operator
`TauCeti.Jack.laplaceBeltrami` is also triangular, but its diagonal coefficients can agree at two
partitions that are not comparable in the dominance order. Over a ring without zero
divisors, the diagonal coefficients of the family `S(u)` separate all partitions with at most `N`
parts, as soon as `a + b α ≠ 0` for all natural numbers `a` and `b` with `b > 0`. This holds for
`α > 0` in an ordered field, and for `α` transcendental over `ℚ`.

## Main definitions

* `TauCeti.Jack.sekiguchi α u`: Sekiguchi's operator `S(u)`, built from the product
  `TauCeti.shiftedEulerProd α c univ` of the shifted Euler operators `cᵢ + α xᵢ ∂ᵢ`.

## Main results

* `TauCeti.Jack.alternant_mul_sekiguchi`: Sekiguchi's formula for `a_δ · S(u) f`, for symmetric `f`.
* `TauCeti.Jack.alternant_mul_sekiguchi_monomial`:
  `a_δ · S(u) (r xᵃ) = r ∏ᵢ (u + δᵢ + α aᵢ) a_{a + δ}`.
* `TauCeti.Jack.alternant_mul_sekiguchi_sum_monomial`: the alternant form of `S(u)`, that is
  `a_δ · S(u) f` for a symmetric `f` written as a sum of monomials, where here `a_δ` is the
  alternant of the increasing exponents `(0, 1, …, N - 1)`.
* `TauCeti.Jack.sekiguchi_isSymmetric`, `TauCeti.Jack.sekiguchi_isHomogeneous`: `S(u)` has symmetric
  values and maps homogeneous polynomials of degree `n` to homogeneous polynomials of degree `n`.
  `TauCeti.Jack.sekiguchi_mem_symmetricHomogeneousSubmodule` combines the two.
* `RingHom.map_sekiguchi`: `S(u)` commutes with a change of the coefficient ring.
* `TauCeti.Jack.exists_sum_smul_msymm_eq_sekiguchi_msymm`: the triangularity of `S(u)`, with its
  diagonal coefficients.
* `TauCeti.Jack.eq_of_forall_prod_add_mul_rowLen_eq`: over a ring without zero divisors, if
  `a + b α ≠ 0` for all natural numbers `a` and `b` with `b > 0`, the diagonal coefficients of the
  family `S(u)` separate the partitions with at most `N` parts.

## References

* J. Sekiguchi, *Zonal spherical functions on some symmetric spaces*, Publ. RIMS Kyoto Univ. 12
  (1977), Suppl., 455–459, for the operators.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320: the generating function of the operators, their
  triangularity on the `m_λ` and their eigenvalues.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Jack

/-! ### Sekiguchi's operators -/

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- **Sekiguchi's operator** `S(u)` with parameter `α`: the quotient of the antisymmetrization of
`x^δ ∏ᵢ (u + δᵢ + α xᵢ ∂ᵢ) f` by the alternant `a_δ`, for `δ = (N - 1, …, 1, 0)`. On symmetric
polynomials it is `a_δ⁻¹ ∑_w sign(w) x^{w δ} ∏ᵢ (u + (w δ)ᵢ + α xᵢ ∂ᵢ)`
(`TauCeti.Jack.alternant_mul_sekiguchi`). -/
noncomputable def sekiguchi (α u : R) : Module.End R (MvPolynomial (Fin N) R) :=
  symmetrizer N R ∘ₗ LinearMap.mulLeft R (∏ i : Fin N, X i ^ (Fin.rev i).val) ∘ₗ
    shiftedEulerProd α (fun i ↦ u + ((Fin.rev i).val : R)) univ

/-- The value of Sekiguchi's operator as a symmetrizer. -/
theorem sekiguchi_apply (α u : R) (f : MvPolynomial (Fin N) R) :
    sekiguchi α u f = symmetrizer N R ((∏ i : Fin N, X i ^ (Fin.rev i).val) *
      shiftedEulerProd α (fun i ↦ u + ((Fin.rev i).val : R)) univ f) := (rfl)

/-- **Sekiguchi's formula**: for a symmetric polynomial `f`,
`a_δ · S(u) f = ∑_w sign(w) x^{w δ} ∏ⱼ (u + (w δ)ⱼ + α xⱼ ∂ⱼ) f`, where `(w δ)ⱼ = δ_{w⁻¹ j}`. As
`a_δ` is regular (`TauCeti.isRegular_alternant_rev_fin_val`), this determines `S(u) f`. -/
theorem alternant_mul_sekiguchi (α u : R) {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) :
    alternant (Fin N) R (fun i ↦ (Fin.rev i).val) * sekiguchi α u f =
      ∑ w : Equiv.Perm (Fin N), Equiv.Perm.sign w • ((∏ i, X (w i) ^ (Fin.rev i).val) *
        shiftedEulerProd α (fun j ↦ u + ((Fin.rev (w⁻¹ j)).val : R)) univ f) := by
  rw [sekiguchi_apply, alternant_mul_symmetrizer, antisymmetrization_apply]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [map_mul, rename_shiftedEulerProd, map_univ_equiv, hf w, map_prod]
  simp only [map_pow, rename_X, Function.comp_def, Equiv.Perm.inv_def]

/-- **Sekiguchi's operator on a monomial**, in alternant form:
`a_δ · S(u) (r xᵃ) = r ∏ᵢ (u + δᵢ + α aᵢ) a_{a + δ}`. -/
theorem alternant_mul_sekiguchi_monomial (α u r : R) (a : Fin N →₀ ℕ) :
    alternant (Fin N) R (fun i ↦ (Fin.rev i).val) * sekiguchi α u (monomial a r) =
      ((∏ i, (u + ((Fin.rev i).val : R) + α * a i)) * r) •
        alternant (Fin N) R fun i ↦ a i + (Fin.rev i).val := by
  -- The exponent of `x^δ · xᵃ` is `a + δ`.
  have hexp : Finsupp.indicator univ (fun i _ ↦ (Fin.rev i).val) + a =
      Finsupp.equivFunOnFinite.symm fun i : Fin N ↦ a i + (Fin.rev i).val := by
    ext i
    simp [Finsupp.indicator_apply, add_comm]
  rw [sekiguchi_apply, alternant_mul_symmetrizer, shiftedEulerProd_monomial, prod_X_pow,
    monomial_mul_monomial, one_mul, hexp, antisymmetrization_monomial,
    Finsupp.coe_equivFunOnFinite_symm, smul_eq_C_mul]

/-- **The alternant form of Sekiguchi's operator**: for a symmetric polynomial
`f = ∑_{i ∈ s} cᵢ x^{dᵢ}`,
`a_δ · S(u) f = ∑_{i ∈ s} cᵢ ∏ⱼ (u + j + α dᵢⱼ) a_{δ + dᵢ}`, where `a_δ` is the Vandermonde
alternant of the increasing exponents `δ = (0, 1, …, N - 1)`. The monomials need not be distinct. -/
theorem alternant_mul_sekiguchi_sum_monomial (α u : R) {ι : Type*} (s : Finset ι)
    (d : ι → Fin N →₀ ℕ) (c : ι → R) (hf : (∑ i ∈ s, monomial (d i) (c i)).IsSymmetric) :
    alternant (Fin N) R (fun j ↦ j) * sekiguchi α u (∑ i ∈ s, monomial (d i) (c i)) =
      ∑ i ∈ s, (c i * ∏ j : Fin N, (u + (j : ℕ) + α * d i j)) •
        alternant (Fin N) R fun j ↦ j + d i j := by
  -- Reverse the variables, to pass from the decreasing exponents of `S(u)` to the increasing ones.
  have hterm (i : ι) : alternant (Fin N) R (fun j ↦ (Fin.rev j).val) *
      sekiguchi α u (rename Fin.revPerm (monomial (d i) (c i))) =
        Equiv.Perm.sign (Fin.revPerm (n := N)) • (c i * ∏ j : Fin N, (u + (j : ℕ) + α * d i j)) •
          alternant (Fin N) R fun j ↦ j + d i j := by
    have hd (j : Fin N) : (d i).mapDomain Fin.revPerm j = d i (Fin.rev j) := by
      rw [Finsupp.mapDomain_equiv_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    have ha : (fun j ↦ d i (Fin.rev j) + (Fin.rev j).val) =
        (fun j : Fin N ↦ j + d i j) ∘ Fin.revPerm := funext fun j ↦ add_comm _ _
    have hp : ∏ j : Fin N, (u + ((Fin.rev j).val : R) + α * d i (Fin.rev j)) =
        ∏ j : Fin N, (u + (j : ℕ) + α * d i j) :=
      Equiv.prod_comp Fin.revPerm fun j : Fin N ↦ u + ((j : ℕ) : R) + α * d i j
    rw [rename_monomial, alternant_mul_sekiguchi_monomial]
    simp only [hd]
    rw [ha, alternant_comp_perm, hp, mul_comm, smul_comm]
  have h := congrArg (alternant (Fin N) R (fun j ↦ (Fin.rev j).val) * sekiguchi α u ·)
    (hf Fin.revPerm)
  simp only [map_sum, mul_sum, hterm, ← smul_sum] at h
  rw [← mul_sum, ← map_sum, alternant_rev_fin_val_eq_sign_smul, smul_mul_assoc] at h
  exact (MulAction.injective (Equiv.Perm.sign (Fin.revPerm (n := N))) h).symm

/-- Sekiguchi's operator multiplies constants by `∏ᵢ (u + N - 1 - i)`. -/
@[simp]
theorem sekiguchi_C (α u r : R) :
    sekiguchi α u (C r : MvPolynomial (Fin N) R) =
      C ((∏ i : Fin N, (u + ((Fin.rev i).val : R))) * r) := by
  apply isRegular_alternant_rev_fin_val.left
  dsimp only
  rw [← monomial_zero', alternant_mul_sekiguchi_monomial]
  simp [smul_eq_C_mul, mul_comm]

/-- Sekiguchi's operator multiplies `1` by `∏ᵢ (u + N - 1 - i)`. -/
@[simp]
theorem sekiguchi_one (α u : R) :
    sekiguchi α u (1 : MvPolynomial (Fin N) R) = C (∏ i : Fin N, (u + ((Fin.rev i).val : R))) := by
  simpa using sekiguchi_C (N := N) α u 1

/-- **Sekiguchi's operator has symmetric values.** -/
@[simp]
theorem sekiguchi_isSymmetric (α u : R) (f : MvPolynomial (Fin N) R) :
    (sekiguchi α u f).IsSymmetric := by
  rw [sekiguchi_apply]
  exact isSymmetric_symmetrizer _

/-- **Homogeneous components are preserved**: Sekiguchi's operator sends a homogeneous polynomial
of degree `n` to a homogeneous polynomial of degree `n` (possibly zero). -/
theorem sekiguchi_isHomogeneous (α u : R) {f : MvPolynomial (Fin N) R} (hf : f.IsHomogeneous n) :
    (sekiguchi α u f).IsHomogeneous n := by
  rw [sekiguchi_apply]
  refine IsHomogeneous.symmetrizer ?_
  -- The staircase monomial `x^δ` has degree `N.choose 2`.
  have hstair : (∏ i : Fin N, X i ^ (Fin.rev i).val : MvPolynomial (Fin N) R).IsHomogeneous
      (N.choose 2) := by
    simpa only [IsHomogeneous, Pi.one_def, Fin.val_rev, smul_eq_mul, mul_one] using
      isWeightedHomogeneous_staircase R (1 : ℕ) N
  exact hstair.mul (hf.shiftedEulerProd _ _ _)

/-- Sekiguchi's operator sends a homogeneous polynomial of degree `n` to a symmetric polynomial that
is homogeneous of degree `n`. -/
theorem sekiguchi_mem_symmetricHomogeneousSubmodule (α u : R) {f : MvPolynomial (Fin N) R}
    (hf : f.IsHomogeneous n) : sekiguchi α u f ∈ symmetricHomogeneousSubmodule (Fin N) R n :=
  mem_symmetricHomogeneousSubmodule.2
    ⟨sekiguchi_isSymmetric α u f, sekiguchi_isHomogeneous α u hf⟩

/-- **Sekiguchi's operators are triangular on the monomial symmetric polynomials.** In `N`
variables, `S(u) m_λ = ∑_μ c_μ m_μ` with coefficients `c_μ ∈ R` that vanish unless `λ` dominates
`μ`, and diagonal coefficient `c_λ = ∏_{i < N} (u + N - 1 - i + α λᵢ)`, where `λᵢ` is the
`i`-th largest part of `λ` (zero beyond the number of parts). If `λ` has more than `N` parts, then
`m_λ = 0`, and this formula only specifies a choice of `c_λ` in the expansion. -/
theorem exists_sum_smul_msymm_eq_sekiguchi_msymm (α u : R) (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = ∏ i : Fin N, (u + ((Fin.rev i).val : R) + α * (ofPartition lam).rowLen i) ∧
      ∑ μ, c μ • msymm (Fin N) R μ = sekiguchi α u (msymm (Fin N) R lam) := by
  obtain ⟨c, hc, hclam, h⟩ := lam.exists_sum_smul_alternant_eq_sum_smul_msymm_mul
    fun d : Fin N →₀ ℕ ↦ ∏ i, (u + ((Fin.rev i).val : R) + α * d i)
  refine ⟨c, hc, by simpa only [rowLenWeight_apply] using hclam, ?_⟩
  have hδ (i : Fin N) : N - 1 - (i : ℕ) = (Fin.rev i).val := by rw [Fin.val_rev]; omega
  simp only [hδ] at h
  apply isRegular_alternant_rev_fin_val.left
  dsimp only
  conv_rhs => rw [as_sum (msymm (Fin N) R lam), map_sum, mul_sum]
  simp only [alternant_mul_sekiguchi_monomial]
  rw [mul_comm, ← h]
  exact sum_congr rfl fun d _ ↦ by rw [mul_comm (∏ i, _)]

/-! ### Separation of partitions by the diagonal coefficients -/

section Separation

variable {α : R}

/-- Two entries `N - 1 - i + α a` and `N - 1 - j + α b` with `i < j` and `b ≤ a` are distinct. -/
private theorem rev_add_mul_ne (hα : ∀ a b : ℕ, 0 < b → (a : R) + b * α ≠ 0) {i j : Fin N}
    (hij : i < j) {a b : ℕ} (hab : b ≤ a) :
    ((Fin.rev i).val : R) + α * a ≠ (Fin.rev j).val + α * b := by
  have : CharZero R := charZero_of_forall_natCast_mul_ne_zero fun b hb ↦ by
    simpa using hα 0 b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt (Fin.rev_lt_rev.2 hij)
  intro h
  rw [hl] at h
  have h' : ((l + 1 : ℕ) : R) + k * α = 0 := by
    push_cast at h ⊢
    linear_combination h
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · rw [Nat.cast_zero, zero_mul, add_zero, Nat.cast_eq_zero] at h'
    omega
  · exact hα _ _ hk h'

/-- Two weakly decreasing sequences with the same entries `N - 1 - i + α aᵢ`, up to order, do not
have `bᵢ < aᵢ` at the first index `i` at which they differ. -/
private theorem apply_le_of_forall_exists_eq (hα : ∀ a b : ℕ, 0 < b → (a : R) + b * α ≠ 0)
    {a b : Fin N → ℕ} (ha : Antitone a) (hb : Antitone b)
    (h : ∀ i, ∃ j, ((Fin.rev j).val : R) + α * b j = (Fin.rev i).val + α * a i) {i : Fin N}
    (hi : ∀ j < i, a j = b j) : a i ≤ b i := by
  by_contra! hlt
  obtain ⟨j, hj⟩ := h i
  obtain hji | rfl | hij := lt_trichotomy j i
  · exact rev_add_mul_ne hα hji (ha hji.le) (hi j hji ▸ hj)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    refine hα 0 (k + 1) k.succ_pos ?_
    rw [hk] at hj
    push_cast at hj ⊢
    linear_combination -hj
  · exact rev_add_mul_ne hα hij ((hb hij.le).trans hlt.le) hj.symm

/-- **The diagonal coefficients of Sekiguchi's operators separate weakly decreasing sequences.** Let
`R` have no zero divisors, and let `a + b α ≠ 0` for all natural numbers `a` and `b > 0`; for
instance, `α > 0` in an ordered field, or `α` is transcendental over `ℚ`. If
`∏ᵢ (u + N - 1 - i + α aᵢ)` and `∏ᵢ (u + N - 1 - i + α bᵢ)` agree for all `u`, for weakly decreasing
`a` and `b`, then `a = b`. -/
theorem eq_of_forall_prod_add_mul_eq [NoZeroDivisors R]
    (hα : ∀ a b : ℕ, 0 < b → (a : R) + b * α ≠ 0) {a b : Fin N → ℕ} (ha : Antitone a)
    (hb : Antitone b)
    (h : ∀ u : R, ∏ i, (u + ((Fin.rev i).val : R) + α * a i) =
      ∏ i, (u + ((Fin.rev i).val : R) + α * b i)) : a = b := by
  have : Nontrivial R := nontrivial_of_ne α 0 (by simpa using hα 0 1 one_pos)
  -- Both products are values at `u` of polynomials with the entries, negated, as roots.
  have key {a b : Fin N → ℕ} (h : ∀ u : R, ∏ i, (u + ((Fin.rev i).val : R) + α * a i) =
      ∏ i, (u + ((Fin.rev i).val : R) + α * b i)) (i : Fin N) :
      ∃ j, ((Fin.rev j).val : R) + α * b j = (Fin.rev i).val + α * a i := by
    have hi := h (-((Fin.rev i).val + α * a i))
    rw [prod_eq_zero (mem_univ i) (by ring)] at hi
    obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.1 hi.symm
    exact ⟨j, by linear_combination hj⟩
  funext i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    exact le_antisymm (apply_le_of_forall_exists_eq hα ha hb (key h) ih)
      (apply_le_of_forall_exists_eq hα hb ha (key fun u ↦ (h u).symm) fun j hj ↦ (ih j hj).symm)

/-- **The diagonal coefficients of Sekiguchi's operators separate partitions.** Let `R` have no zero
divisors, and let `a + b α ≠ 0` for all natural numbers `a` and `b > 0`; for instance, `α > 0` in an
ordered field. Two partitions
of `n` with at most `N` parts are equal if the diagonal coefficients of `S(u)` at them
(`TauCeti.Jack.exists_sum_smul_msymm_eq_sekiguchi_msymm`) agree for all `u`. -/
theorem eq_of_forall_prod_add_mul_rowLen_eq [NoZeroDivisors R]
    (hα : ∀ a b : ℕ, 0 < b → (a : R) + b * α ≠ 0) {lam mu : n.Partition}
    (hlam : lam.parts.card ≤ N) (hmu : mu.parts.card ≤ N)
    (h : ∀ u : R, ∏ i : Fin N, (u + ((Fin.rev i).val : R) + α * (ofPartition lam).rowLen i) =
      ∏ i : Fin N, (u + ((Fin.rev i).val : R) + α * (ofPartition mu).rowLen i)) : lam = mu := by
  have hrow := eq_of_forall_prod_add_mul_eq hα
    (fun i j hij ↦ (ofPartition lam).rowLen_anti i j hij)
    (fun i j hij ↦ (ofPartition mu).rowLen_anti i j hij) h
  have hw : rowLenWeight N (ofPartition lam) = rowLenWeight N (ofPartition mu) :=
    Finsupp.ext fun i ↦ by simpa only [rowLenWeight_apply] using congrFun hrow i
  rw [← weightPartition_rowLenWeight lam hlam (degree_rowLenWeight_ofPartition lam hlam),
    ← weightPartition_rowLenWeight mu hmu (degree_rowLenWeight_ofPartition mu hmu)]
  simp only [hw]

end Separation

end TauCeti.Jack

/-- Sekiguchi's operator commutes with a change of the coefficient ring. -/
@[simp]
theorem RingHom.map_sekiguchi {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (φ : R →+* S)
    (α u : R) (f : MvPolynomial (Fin N) R) :
    map φ (TauCeti.Jack.sekiguchi α u f) = TauCeti.Jack.sekiguchi (φ α) (φ u) (map φ f) := by
  simp [TauCeti.Jack.sekiguchi_apply, Function.comp_def]
