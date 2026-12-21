/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Symmetrizer
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.AlternantQuotient

/-!
# Sekiguchi's differential operators

Let `δ = (N - 1, …, 1, 0)` and let `a_δ = ∏_{i < j} (xᵢ - xⱼ)` be the Vandermonde alternant in the
variables `x₀, …, x_{N-1}`. For parameters `α` and `u`, Sekiguchi's operator is

`S(u) = a_δ⁻¹ ∑_w sign(w) x^{w δ} ∏ᵢ (u + (w δ)ᵢ + α xᵢ ∂ᵢ)`,

the sum running over the permutations `w` of the variables. The Jack polynomials with parameter
`α` are its symmetric eigenfunctions, simultaneously for all `u`.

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
partitions that are not comparable in the dominance order. The diagonal coefficients of the family
`S(u)` separate all partitions with at most `N` parts, as soon as `a + b α ≠ 0` for all natural
numbers `a` and `b` with `b > 0`. This holds for `α > 0` in an ordered field, and for `α`
transcendental over `ℚ`.

## Main definitions

* `TauCeti.Jack.shiftedEuler α c i`: the operator `c + α xᵢ ∂ᵢ`.
* `TauCeti.Jack.shiftedEulerProd α c`: the product `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` of commuting operators.
* `TauCeti.Jack.sekiguchi α u`: Sekiguchi's operator `S(u)`.

## Main results

* `TauCeti.Jack.alternant_mul_sekiguchi`: Sekiguchi's formula for `a_δ · S(u) f`, for symmetric `f`.
* `TauCeti.Jack.alternant_mul_sekiguchi_monomial`:
  `a_δ · S(u) (r xᵃ) = r ∏ᵢ (u + δᵢ + α aᵢ) a_{a + δ}`.
* `TauCeti.Jack.sekiguchi_isSymmetric`, `TauCeti.Jack.sekiguchi_isHomogeneous`: `S(u)` has symmetric
  values and preserves the degree.
* `TauCeti.Jack.map_sekiguchi`: `S(u)` commutes with a change of the coefficient ring.
* `TauCeti.Jack.exists_sum_smul_msymm_eq_sekiguchi_msymm`: the triangularity of `S(u)`, with its
  diagonal coefficients.
* `TauCeti.Jack.eq_of_forall_prod_add_mul_rowLen_eq`: the diagonal coefficients of the family `S(u)`
  separate the partitions with at most `N` parts.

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

/-! ### Products of shifted Euler operators -/

section Euler

variable {R σ : Type*} [CommSemiring R]

/-- The shifted Euler operator `c + α xᵢ ∂ᵢ`, which multiplies a monomial `xᵃ` by `c + α aᵢ`. -/
noncomputable def shiftedEuler (α c : R) (i : σ) : Module.End R (MvPolynomial σ R) :=
  c • LinearMap.id + α • (LinearMap.mulLeft R (X i) ∘ₗ (pderiv i).toLinearMap)

/-- The value of the shifted Euler operator. -/
theorem shiftedEuler_apply (α c : R) (i : σ) (f : MvPolynomial σ R) :
    shiftedEuler α c i f = c • f + α • (X i * pderiv i f) := (rfl)

/-- The shifted Euler operator `c + α xᵢ ∂ᵢ` multiplies the coefficient of `xᵃ` by `c + α aᵢ`. -/
@[simp]
theorem coeff_shiftedEuler (α c : R) (i : σ) (f : MvPolynomial σ R) (a : σ →₀ ℕ) :
    (shiftedEuler α c i f).coeff a = (c + α * a i) * f.coeff a := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [shiftedEuler_apply, X_mul_pderiv_monomial, smul_monomial, smul_monomial, smul_monomial,
      ← map_add, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
      ring
    · rw [mul_zero]
  | add p q hp hq => simp [hp, hq, mul_add]

/-- Shifted Euler operators commute. -/
theorem commute_shiftedEuler (α β c d : R) (i j : σ) :
    Commute (shiftedEuler α c i) (shiftedEuler β d j) :=
  LinearMap.ext fun f ↦ MvPolynomial.ext _ _ fun a ↦ by
    simp only [mul_apply_eq_comp, coeff_shiftedEuler]
    ring

variable [Fintype σ]

/-- The product `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` of the commuting shifted Euler operators in the variables `xᵢ`,
which multiplies a monomial `xᵃ` by `∏ᵢ (cᵢ + α aᵢ)`. -/
noncomputable def shiftedEulerProd (α : R) (c : σ → R) : Module.End R (MvPolynomial σ R) :=
  univ.noncommProd (fun i ↦ shiftedEuler α (c i) i) fun i _ j _ _ ↦
    commute_shiftedEuler α α (c i) (c j) i j

/-- Unfolding `shiftedEulerProd`. -/
theorem shiftedEulerProd_def (α : R) (c : σ → R) :
    shiftedEulerProd α c = univ.noncommProd (fun i ↦ shiftedEuler α (c i) i) fun i _ j _ _ ↦
      commute_shiftedEuler α α (c i) (c j) i j := (rfl)

/-- The operator `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` multiplies the coefficient of `xᵃ` by `∏ᵢ (cᵢ + α aᵢ)`. -/
@[simp]
theorem coeff_shiftedEulerProd (α : R) (c : σ → R) (f : MvPolynomial σ R) (a : σ →₀ ℕ) :
    (shiftedEulerProd α c f).coeff a = (∏ i, (c i + α * a i)) * f.coeff a := by
  classical
  rw [shiftedEulerProd_def]
  generalize_proofs comm
  generalize (univ : Finset σ) = s at comm
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, mul_apply_eq_comp, coeff_shiftedEuler, ih,
      prod_insert hi, mul_assoc]

/-- The operator `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` multiplies the monomial `xᵃ` by `∏ᵢ (cᵢ + α aᵢ)`. -/
@[simp]
theorem shiftedEulerProd_monomial (α : R) (c : σ → R) (a : σ →₀ ℕ) (r : R) :
    shiftedEulerProd α c (monomial a r) = monomial a ((∏ i, (c i + α * a i)) * r) := by
  classical
  ext b
  rw [coeff_shiftedEulerProd, coeff_monomial, coeff_monomial]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- Permuting the variables along `w` carries `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` to the operator with the constants
`c` permuted along `w`. -/
theorem rename_shiftedEulerProd (α : R) (c : σ → R) (w : Equiv.Perm σ) (f : MvPolynomial σ R) :
    rename w (shiftedEulerProd α c f) = shiftedEulerProd α (c ∘ ⇑w⁻¹) (rename w f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a r =>
    rw [shiftedEulerProd_monomial, rename_monomial, rename_monomial, shiftedEulerProd_monomial,
      ← Equiv.prod_comp w⁻¹]
    simp [Finsupp.mapDomain_equiv_apply, Equiv.Perm.inv_def]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The operator `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` commutes with a change of the coefficients. -/
theorem map_shiftedEulerProd {S : Type*} [CommSemiring S] (φ : R →+* S) (α : R) (c : σ → R)
    (f : MvPolynomial σ R) :
    map φ (shiftedEulerProd α c f) = shiftedEulerProd (φ α) (φ ∘ c) (map φ f) := by
  ext a
  simp [coeff_map]

/-- The operator `∏ᵢ (cᵢ + α xᵢ ∂ᵢ)` preserves homogeneity and the degree. -/
theorem shiftedEulerProd_isHomogeneous (α : R) (c : σ → R) {f : MvPolynomial σ R} {n : ℕ}
    (hf : f.IsHomogeneous n) : (shiftedEulerProd α c f).IsHomogeneous n := fun a ha ↦
  hf (right_ne_zero_of_mul (coeff_shiftedEulerProd α c f a ▸ ha))

end Euler

/-! ### Sekiguchi's operators -/

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- **Sekiguchi's operator** `S(u)` with parameter `α`: the quotient of the antisymmetrization of
`x^δ ∏ᵢ (u + δᵢ + α xᵢ ∂ᵢ) f` by the alternant `a_δ`, for `δ = (N - 1, …, 1, 0)`. On symmetric
polynomials it is `a_δ⁻¹ ∑_w sign(w) x^{w δ} ∏ᵢ (u + (w δ)ᵢ + α xᵢ ∂ᵢ)`
(`TauCeti.Jack.alternant_mul_sekiguchi`). -/
noncomputable def sekiguchi (α u : R) : Module.End R (MvPolynomial (Fin N) R) :=
  symmetrizer N R ∘ₗ LinearMap.mulLeft R (∏ i : Fin N, X i ^ (Fin.rev i).val) ∘ₗ
    shiftedEulerProd α fun i ↦ u + ((Fin.rev i).val : R)

/-- The value of Sekiguchi's operator as a symmetrizer. -/
theorem sekiguchi_apply (α u : R) (f : MvPolynomial (Fin N) R) :
    sekiguchi α u f = symmetrizer N R ((∏ i : Fin N, X i ^ (Fin.rev i).val) *
      shiftedEulerProd α (fun i ↦ u + ((Fin.rev i).val : R)) f) := (rfl)

/-- **Sekiguchi's formula**: for a symmetric polynomial `f`,
`a_δ · S(u) f = ∑_w sign(w) x^{w δ} ∏ⱼ (u + (w δ)ⱼ + α xⱼ ∂ⱼ) f`, where `(w δ)ⱼ = δ_{w⁻¹ j}`. As
`a_δ` is regular (`TauCeti.isRegular_alternant_rev_fin_val`), this determines `S(u) f`. -/
theorem alternant_mul_sekiguchi (α u : R) {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) :
    alternant (Fin N) R (fun i ↦ (Fin.rev i).val) * sekiguchi α u f =
      ∑ w : Equiv.Perm (Fin N), Equiv.Perm.sign w • ((∏ i, X (w i) ^ (Fin.rev i).val) *
        shiftedEulerProd α (fun j ↦ u + ((Fin.rev (w⁻¹ j)).val : R)) f) := by
  rw [sekiguchi_apply, alternant_mul_symmetrizer, antisymmetrization_apply]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [map_mul, rename_shiftedEulerProd, hf w, map_prod]
  simp only [map_pow, rename_X, Function.comp_def]

/-- **Sekiguchi's operator on a monomial**, in alternant form:
`a_δ · S(u) (r xᵃ) = r ∏ᵢ (u + δᵢ + α aᵢ) a_{a + δ}`. -/
theorem alternant_mul_sekiguchi_monomial (α u r : R) (a : Fin N →₀ ℕ) :
    alternant (Fin N) R (fun i ↦ (Fin.rev i).val) * sekiguchi α u (monomial a r) =
      ((∏ i, (u + ((Fin.rev i).val : R) + α * a i)) * r) •
        alternant (Fin N) R fun i ↦ a i + (Fin.rev i).val := by
  have hδ : (∏ i : Fin N, X i ^ (Fin.rev i).val : MvPolynomial (Fin N) R) =
      monomial (Finsupp.equivFunOnFinite.symm fun i : Fin N ↦ (Fin.rev i).val) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
  rw [sekiguchi_apply, alternant_mul_symmetrizer, shiftedEulerProd_monomial, hδ,
    monomial_mul_monomial, one_mul, antisymmetrization_monomial, smul_eq_C_mul]
  congr 2
  ext i
  simp [add_comm]

/-- Sekiguchi's operator multiplies constants by `∏ᵢ (u + N - 1 - i)`. -/
@[simp]
theorem sekiguchi_C (α u r : R) :
    sekiguchi α u (C r : MvPolynomial (Fin N) R) =
      C ((∏ i : Fin N, (u + ((Fin.rev i).val : R))) * r) := by
  apply isRegular_alternant_rev_fin_val.left
  dsimp only
  rw [← monomial_zero', alternant_mul_sekiguchi_monomial]
  simp [smul_eq_C_mul, mul_comm]

/-- **Sekiguchi's operator has symmetric values.** -/
theorem sekiguchi_isSymmetric (α u : R) (f : MvPolynomial (Fin N) R) :
    (sekiguchi α u f).IsSymmetric := by
  rw [sekiguchi_apply]
  exact isSymmetric_symmetrizer _

/-- Sekiguchi's operator commutes with a change of the coefficient ring. -/
theorem map_sekiguchi {S : Type*} [CommRing S] (φ : R →+* S) (α u : R)
    (f : MvPolynomial (Fin N) R) :
    map φ (sekiguchi α u f) = sekiguchi (φ α) (φ u) (map φ f) := by
  simp [sekiguchi_apply, map_shiftedEulerProd, Function.comp_def]

/-- **Degree is preserved**: Sekiguchi's operator sends a homogeneous polynomial of degree `n` to a
homogeneous polynomial of degree `n`. -/
theorem sekiguchi_isHomogeneous (α u : R) {f : MvPolynomial (Fin N) R} (hf : f.IsHomogeneous n) :
    (sekiguchi α u f).IsHomogeneous n := by
  set k := ∑ i : Fin N, (Fin.rev i).val
  have ha : (alternant (Fin N) R fun i ↦ (Fin.rev i).val).IsHomogeneous k :=
    isHomogeneous_alternant _
  -- The antisymmetrization `a_δ · S(u) f` is homogeneous of degree `k + n`.
  have h : (sekiguchi α u f * alternant (Fin N) R fun i ↦ (Fin.rev i).val).IsHomogeneous
      (n + k) := by
    rw [mul_comm, sekiguchi_apply, alternant_mul_symmetrizer, antisymmetrization_apply]
    refine IsHomogeneous.sum _ _ _ fun w _ ↦ ?_
    have hstair : (∏ i : Fin N, X i ^ (Fin.rev i).val : MvPolynomial (Fin N) R).IsHomogeneous k :=
      IsHomogeneous.prod _ _ _ fun i _ ↦ isHomogeneous_X_pow i _
    have hw := (hstair.mul (shiftedEulerProd_isHomogeneous α
      (fun i ↦ u + ((Fin.rev i).val : R)) hf)).rename_isHomogeneous (f := w)
    rw [Units.smul_def, add_comm n k]
    exact zsmul_mem ((mem_homogeneousSubmodule _ _).2 hw) _
  -- Cancelling `a_δ` in its component of degree `n + k` identifies `S(u) f` with its component of
  -- degree `n`.
  have hcomp : sekiguchi α u f = homogeneousComponent n (sekiguchi α u f) := by
    have h0 := ha.homogeneousComponent_mul_right (sekiguchi α u f) (n + k)
    rw [homogeneousComponent_eq_self h, ite_eq_left (by omega), Nat.add_sub_cancel] at h0
    exact isRegular_alternant_rev_fin_val.right h0
  rw [hcomp]
  exact homogeneousComponent_isHomogeneous n _

/-- **Sekiguchi's operators are triangular on the monomial symmetric polynomials.** In `N`
variables, `S(u) m_λ = ∑_μ c_μ m_μ` with coefficients `c_μ ∈ R` that vanish unless `λ` dominates
`μ`, and diagonal coefficient `c_λ = ∏_{i < N} (u + N - 1 - i + α λᵢ)`, where `λᵢ` is the
`i`-th largest part of `λ` (zero beyond the number of parts). -/
theorem exists_sum_smul_msymm_eq_sekiguchi_msymm (α u : R) (lam : n.Partition) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = ∏ i : Fin N, (u + ((Fin.rev i).val : R) + α * (ofPartition lam).rowLen i) ∧
      ∑ μ, c μ • msymm (Fin N) R μ = sekiguchi α u (msymm (Fin N) R lam) := by
  obtain ⟨c, hc, hclam, h⟩ := exists_sum_smul_alternant_eq_sum_smul_msymm_mul lam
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

/-- If `a + b α ≠ 0` for all natural numbers `a` and `b > 0`, the ring has characteristic zero. -/
private theorem charZero_of_forall_add_mul_ne_zero
    (hα : ∀ a b : ℕ, 0 < b → (a : R) + b * α ≠ 0) : CharZero R :=
  charZero_of_inj_zero fun b hb ↦ by_contra fun hb0 ↦
    hα 0 b (Nat.pos_of_ne_zero hb0) (by simp [hb])

/-- Two entries `N - 1 - i + α a` and `N - 1 - j + α b` with `i < j` and `b ≤ a` are distinct. -/
private theorem rev_add_mul_ne (hα : ∀ a b : ℕ, 0 < b → (a : R) + b * α ≠ 0) {i j : Fin N}
    (hij : i < j) {a b : ℕ} (hab : b ≤ a) :
    ((Fin.rev i).val : R) + α * a ≠ (Fin.rev j).val + α * b := by
  have := charZero_of_forall_add_mul_ne_zero hα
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
`a + b α ≠ 0` for all natural numbers `a` and `b > 0`; for instance, `α > 0` in an ordered field, or
`α` is transcendental over `ℚ`. If `∏ᵢ (u + N - 1 - i + α aᵢ)` and `∏ᵢ (u + N - 1 - i + α bᵢ)` agree
for all `u`, for weakly decreasing `a` and `b`, then `a = b`. -/
theorem eq_of_forall_prod_add_mul_eq [IsDomain R] (hα : ∀ a b : ℕ, 0 < b → (a : R) + b * α ≠ 0)
    {a b : Fin N → ℕ} (ha : Antitone a) (hb : Antitone b)
    (h : ∀ u : R, ∏ i, (u + ((Fin.rev i).val : R) + α * a i) =
      ∏ i, (u + ((Fin.rev i).val : R) + α * b i)) : a = b := by
  have := charZero_of_forall_add_mul_ne_zero hα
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

/-- **The diagonal coefficients of Sekiguchi's operators separate partitions.** Let `a + b α ≠ 0`
for all natural numbers `a` and `b > 0`; for instance, `α > 0` in an ordered field. Two partitions
of `n` with at most `N` parts are equal if the diagonal coefficients of `S(u)` at them
(`TauCeti.Jack.exists_sum_smul_msymm_eq_sekiguchi_msymm`) agree for all `u`. -/
theorem eq_of_forall_prod_add_mul_rowLen_eq [IsDomain R]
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
