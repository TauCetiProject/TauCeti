/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.PowerSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Elementary
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Ram's deformed power sums

Fix a commutative ring `R` and a parameter `Q ∈ R`, and write `[b]_Q = 1 + Q + ⋯ + Q ^ (b - 1)`.
Ram's symmetric polynomials `q_m` are defined by the generating function

`1 + (Q - 1) ∑_{m ≥ 1} q_m tᵐ = ∏ᵢ (1 - xᵢ t) / (1 - Q xᵢ t)`.

Expanding the right side as `(∑ₐ (-1)ᵃ eₐ tᵃ)(∑_b Q ^ b h_b t ^ b)` and using
`∑_{a + b = m} (-1)ᵃ eₐ h_b = 0` for `m ≥ 1` gives the formula

`q_m = ∑_{a + b = m} (-1)ᵃ [b]_Q eₐ h_b`,

which involves no division by `Q - 1`. This file takes it as the definition
(`TauCeti.ramPsum`), so that `q_m` makes sense over every commutative ring and at every parameter,
`Q = 1` included, and proves the generating function
(`TauCeti.ramPsum_generating_function`). At `Q = 1` the polynomial `q_m` is the power sum `p_m`
for `m ≥ 1` (`TauCeti.ramPsum_one_left`), and in general the logarithmic derivative of the
generating function gives the Newton-type recursion

`m q_m = [m]_Q p_m + (Q - 1) ∑_{j + k = m, 0 < j} [j]_Q p_j q_k`

(`TauCeti.natCast_mul_ramPsum`), so that over a `ℚ`-algebra `q_m` is a polynomial in the power
sums `p₁, …, p_m` (`TauCeti.ramPsum_mem_adjoin_psum`). For a partition `μ`, `q_μ` is the product
of the `q_(μᵢ)` (`TauCeti.ramPsumPart`). In Ram's Frobenius formula the Hall pairings
`⟨q_μ, s_λ⟩` with the Schur functions are the values of the irreducible characters of the type-A
Hecke algebras on the cycle-block elements. The small cases are `q₁ = p₁` and
`q₂ = Q h₂ - e₂ = ((Q + 1) p₂ + (Q - 1) p₁²) / 2`, and in one variable `q_m = Q ^ (m - 1) x ^ m`.

## Main definitions

* `TauCeti.ramPsum σ R Q m`: Ram's polynomial `q_m`.
* `TauCeti.ramPsumPart σ R Q μ`: the product `q_μ = ∏ᵢ q_(μᵢ)` over the parts of a partition `μ`.

## Main results

* `TauCeti.ramPsum_generating_function`: the generating function of the `q_m`.
* `TauCeti.ramPsum_one_left`, `TauCeti.ramPsumPart_one_left`: at `Q = 1`, `q_m = p_m` and
  `q_μ = p_μ`.
* `TauCeti.natCast_mul_ramPsum`: the Newton-type recursion expressing `q_m` through the power sums.
* `TauCeti.ramPsum_mem_adjoin_psum`: over a `ℚ`-algebra, `q_m` is a polynomial in `p₁, …, p_m`.
* `TauCeti.ramPsum_one_right`, `TauCeti.ramPsum_two`, `TauCeti.two_mul_ramPsum_two`,
  `TauCeti.ramPsum_of_unique`: the small cases.

## References

* A. Ram, *A Frobenius formula for the characters of the Hecke algebras*, Invent. Math. 106
  (1991), 461–488, the generating function in the proof of Theorem 4.13(b).
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, for the generating functions of `e`, `h` and `p`.
-/

public section

namespace TauCeti

open Finset PowerSeries

section Defs

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]

/-- **Ram's deformed power sum** `q_m = ∑_{a + b = m} (-1)ᵃ [b]_Q eₐ h_b`, where
`[b]_Q = 1 + Q + ⋯ + Q ^ (b - 1)`. Its generating function is
`1 + (Q - 1) ∑_{m ≥ 1} q_m tᵐ = ∏ᵢ (1 - xᵢ t) / (1 - Q xᵢ t)`
(`TauCeti.ramPsum_generating_function`), and at `Q = 1` it is the power sum `p_m` for `m ≥ 1`
(`TauCeti.ramPsum_one_left`). -/
noncomputable def ramPsum (Q : R) (m : ℕ) : MvPolynomial σ R :=
  ∑ x ∈ antidiagonal m, MvPolynomial.C ((-1) ^ x.1 * ∑ i ∈ range x.2, Q ^ i) *
    (MvPolynomial.esymm σ R x.1 * MvPolynomial.hsymm σ R x.2)

/-- The defining formula of `q_m`. -/
theorem ramPsum_def (Q : R) (m : ℕ) :
    ramPsum σ R Q m = ∑ x ∈ antidiagonal m, MvPolynomial.C ((-1) ^ x.1 * ∑ i ∈ range x.2, Q ^ i) *
      (MvPolynomial.esymm σ R x.1 * MvPolynomial.hsymm σ R x.2) := (rfl)

/-- The product `q_μ = ∏ᵢ q_(μᵢ)` of Ram's deformed power sums over the parts of a partition `μ`. -/
noncomputable def ramPsumPart (Q : R) {n : ℕ} (μ : n.Partition) : MvPolynomial σ R :=
  (μ.parts.map (ramPsum σ R Q)).prod

/-- The defining formula of `q_μ`. -/
theorem ramPsumPart_def (Q : R) {n : ℕ} (μ : n.Partition) :
    ramPsumPart σ R Q μ = (μ.parts.map (ramPsum σ R Q)).prod := (rfl)

/-- `q₀ = 0`. -/
@[simp]
theorem ramPsum_zero_right (Q : R) : ramPsum σ R Q 0 = 0 := by
  simp [ramPsum]

/-- Coefficient change commutes with Ram's deformed power sums. -/
@[simp]
theorem map_ramPsum {S : Type*} [CommRing S] (f : R →+* S) (Q : R) (m : ℕ) :
    MvPolynomial.map f (ramPsum σ R Q m) = ramPsum σ S (f Q) m := by
  simp [ramPsum, MvPolynomial.map_esymm, MvPolynomial.map_hsymm]

/-- Coefficient change commutes with the products `q_μ`. -/
@[simp]
theorem map_ramPsumPart {S : Type*} [CommRing S] (f : R →+* S) (Q : R) {n : ℕ}
    (μ : n.Partition) :
    MvPolynomial.map f (ramPsumPart σ R Q μ) = ramPsumPart σ S (f Q) μ := by
  simp [ramPsumPart, map_multiset_prod, Multiset.map_map]

/-- Renaming the variables along a bijection carries `q_m` to `q_m`. -/
@[simp]
theorem rename_ramPsum {τ : Type*} [Fintype τ] [DecidableEq τ] (e : σ ≃ τ) (Q : R) (m : ℕ) :
    MvPolynomial.rename e (ramPsum σ R Q m) = ramPsum τ R Q m := by
  simp [ramPsum, MvPolynomial.rename_esymm, MvPolynomial.rename_hsymm]

/-- Renaming the variables along a bijection carries `q_μ` to `q_μ`. -/
@[simp]
theorem rename_ramPsumPart {τ : Type*} [Fintype τ] [DecidableEq τ] (e : σ ≃ τ) (Q : R) {n : ℕ}
    (μ : n.Partition) :
    MvPolynomial.rename e (ramPsumPart σ R Q μ) = ramPsumPart τ R Q μ := by
  simp [ramPsumPart, map_multiset_prod, Multiset.map_map]

/-- Ram's deformed power sums are symmetric. -/
theorem ramPsum_isSymmetric (Q : R) (m : ℕ) : (ramPsum σ R Q m).IsSymmetric :=
  fun e ↦ rename_ramPsum σ R e Q m

/-- The products `q_μ` are symmetric. -/
theorem ramPsumPart_isSymmetric (Q : R) {n : ℕ} (μ : n.Partition) :
    (ramPsumPart σ R Q μ).IsSymmetric :=
  fun e ↦ rename_ramPsumPart σ R e Q μ

/-- Ram's deformed power sum `q_m` is homogeneous of degree `m`. -/
theorem isHomogeneous_ramPsum (Q : R) (m : ℕ) :
    (ramPsum σ R Q m).IsHomogeneous m := by
  rw [ramPsum_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [← mem_antidiagonal.mp hx]
  exact ((MvPolynomial.isHomogeneous_esymm x.1).mul
    (MvPolynomial.isHomogeneous_hsymm x.2)).C_mul _

/-- The product `q_μ` for a partition of `n` is homogeneous of degree `n`. -/
theorem isHomogeneous_ramPsumPart (Q : R) {n : ℕ} (μ : n.Partition) :
    (ramPsumPart σ R Q μ).IsHomogeneous n := by
  rw [ramPsumPart_def]
  have h := (mem_symmetricHomogeneousSubmodule.mp
    (μ.parts.prod_map_mem_symmetricHomogeneousSubmodule id (ramPsum σ R Q)
      fun k _ => mem_symmetricHomogeneousSubmodule.mpr
        ⟨ramPsum_isSymmetric σ R Q k, isHomogeneous_ramPsum σ R Q k⟩)).2
  simpa only [Multiset.map_id, μ.parts_sum] using h

/-- The product `q_μ` belongs to the degree-`n` symmetric homogeneous submodule. -/
theorem ramPsumPart_mem_symmetricHomogeneousSubmodule (Q : R) {n : ℕ} (μ : n.Partition) :
    ramPsumPart σ R Q μ ∈ symmetricHomogeneousSubmodule σ R n :=
  mem_symmetricHomogeneousSubmodule.mpr
    ⟨ramPsumPart_isSymmetric σ R Q μ, isHomogeneous_ramPsumPart σ R Q μ⟩

end Defs

/-! ### The generating function -/

section Generating

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

/-- The generating series `1 + (Q - 1) ∑ q_m tᵐ` is the product of the generating series of the
signed `eₐ` and of the `Qᵇ h_b`. -/
private theorem one_add_mk_ramPsum_eq (Q : R) :
    1 + C (MvPolynomial.C (Q - 1)) * mk (ramPsum σ R Q) =
      (mk fun n ↦ (-1 : MvPolynomial σ R) ^ n * MvPolynomial.esymm σ R n) *
        rescale (MvPolynomial.C Q) (mk fun n ↦ MvPolynomial.hsymm σ R n) := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [map_add, coeff_one, coeff_C_mul, coeff_mk, coeff_mul, rescale_mk]
  simp only [coeff_mk]
  -- Split `Qᵇ = 1 + (Q - 1) [b]_Q`; the part with `1` is the `h`--`e` convolution.
  have hconv : ∑ x ∈ antidiagonal m, (-1 : MvPolynomial σ R) ^ x.1 * MvPolynomial.esymm σ R x.1 *
      MvPolynomial.hsymm σ R x.2 = if m = 0 then 1 else 0 := by
    rw [← sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R m,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [Prod.fst_swap, Prod.snd_swap]; ring
  rw [ramPsum_def, Finset.mul_sum, ← hconv, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpow : Q ^ x.2 = 1 + (Q - 1) * ∑ i ∈ range x.2, Q ^ i := by
    linear_combination (mul_geom_sum Q x.2).symm
  rw [← MvPolynomial.C_pow, hpow]
  simp only [map_add, map_mul, map_one, map_pow, map_neg, map_sub]
  ring

/-- **The generating function of Ram's deformed power sums**:
`(1 + (Q - 1) ∑ q_m tᵐ) ∏ᵢ (1 - Q xᵢ t) = ∏ᵢ (1 - xᵢ t)`, that is,
`1 + (Q - 1) ∑_{m ≥ 1} q_m tᵐ = ∏ᵢ (1 - xᵢ t) / (1 - Q xᵢ t)`. -/
theorem ramPsum_generating_function (Q : R) :
    (1 + C (MvPolynomial.C (Q - 1)) * mk (ramPsum σ R Q)) *
        ∏ i, (1 - C (MvPolynomial.C Q * MvPolynomial.X i) * X) =
      ∏ i, (1 - C (MvPolynomial.X i : MvPolynomial σ R) * X) := by
  have hE : ∏ i, (1 - C (MvPolynomial.C Q * MvPolynomial.X i : MvPolynomial σ R) * X) =
      rescale (MvPolynomial.C Q)
        (mk fun n ↦ (-1 : MvPolynomial σ R) ^ n * MvPolynomial.esymm σ R n) := by
    rw [mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X, map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [map_sub, map_one, map_mul, rescale_C, rescale_X]
    ring
  rw [one_add_mk_ramPsum_eq, hE, mul_assoc, ← map_mul,
    mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one, map_one, mul_one,
    mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X]

end Generating

/-! ### The logarithmic derivative and the power sums -/

section PowerSum

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

/-- The generating series of the `q_m` is the product of the generating series of the signed `eₐ`
and of the `[b]_Q h_b`. -/
private theorem mk_ramPsum_eq (Q : R) :
    mk (ramPsum σ R Q) = (mk fun n ↦ (-1 : MvPolynomial σ R) ^ n * MvPolynomial.esymm σ R n) *
      mk fun n ↦ MvPolynomial.C (∑ i ∈ range n, Q ^ i) * MvPolynomial.hsymm σ R n := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_mk, coeff_mul, ramPsum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [coeff_mk, map_mul, map_pow, map_neg, map_one]
  ring

/-- The logarithmic derivative of the generating series `K(t)` of the `[b]_Q h_b`:
`t K'(t) = P(t) K(t) + H(Q t) W(t)`, where `P` and `W` are the generating series of the `p_n` and
of the `[n]_Q p_n`. Coefficientwise this is Newton's identity for the `h_n` combined with
`[a + b]_Q = [a]_Q + Qᵃ [b]_Q`. -/
private theorem X_mul_derivative_mk_geom_sum_mul_hsymm (Q : R) :
    X * d⁄dX (mk fun n ↦ MvPolynomial.C (∑ i ∈ range n, Q ^ i) * MvPolynomial.hsymm σ R n) =
      (mk fun n ↦ if n = 0 then 0 else MvPolynomial.psum σ R n) *
          (mk fun n ↦ MvPolynomial.C (∑ i ∈ range n, Q ^ i) * MvPolynomial.hsymm σ R n) +
        rescale (MvPolynomial.C Q) (mk fun n ↦ MvPolynomial.hsymm σ R n) *
          mk fun n ↦ MvPolynomial.C (∑ i ∈ range n, Q ^ i) * MvPolynomial.psum σ R n := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_X_mul_derivative]
  simp only [coeff_mk, map_add, coeff_mul, rescale_mk]
  -- Newton's identity `n hₙ = ∑_{a + b = n, a < n} hₐ p_b` turns the left side into a sum.
  rw [mul_left_comm, mul_hsymm_eq_sum, sum_filter, mul_sum]
  -- Swapping the antidiagonal in the coefficient of `P(t) K(t)` makes both sums on the right run
  -- over the products `hₐ p_b`, like the sum on the left.
  conv_rhs => arg 1; rw [← Finset.Nat.sum_antidiagonal_swap]
  rw [← sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [mem_antidiagonal] at hx
  simp only [Prod.fst_swap, Prod.snd_swap]
  rcases eq_or_ne x.2 0 with h0 | h0
  · have h1 : x.1 = n := by omega
    simp [h0, h1]
  · simp only [show x.1 < n by omega, h0, ↓reduceIte]
    have hgeom : ∑ i ∈ range (x.1 + x.2), Q ^ i =
        ∑ i ∈ range x.1, Q ^ i + Q ^ x.1 * ∑ i ∈ range x.2, Q ^ i := by
      simp [sum_range_add, mul_sum, pow_add]
    rw [← hx, hgeom, ← MvPolynomial.C_pow]
    simp only [map_add, map_mul, map_pow]
    ring

/-- **The logarithmic derivative of the generating function of Ram's deformed power sums**:
`t F'(t) = (1 + (Q - 1) F(t)) W(t)` for `F(t) = ∑ q_m tᵐ` and `W(t) = ∑ [n]_Q p_n tⁿ`. -/
theorem X_mul_derivative_mk_ramPsum (Q : R) :
    X * d⁄dX (mk (ramPsum σ R Q)) =
      (1 + C (MvPolynomial.C (Q - 1)) * mk (ramPsum σ R Q)) *
        mk fun n ↦ MvPolynomial.C (∑ i ∈ range n, Q ^ i) * MvPolynomial.psum σ R n := by
  have hG := one_add_mk_ramPsum_eq (σ := σ) Q
  have hK := X_mul_derivative_mk_geom_sum_mul_hsymm (σ := σ) Q
  have hE := X_mul_derivative_mk_neg_one_pow_mul_esymm σ R
  rw [hG, mk_ramPsum_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (mk fun n ↦ (-1 : MvPolynomial σ R) ^ n * MvPolynomial.esymm σ R n) * hK +
    (mk fun n ↦ MvPolynomial.C (∑ i ∈ range n, Q ^ i) * MvPolynomial.hsymm σ R n) * hE

/-- **The Newton-type recursion for Ram's deformed power sums**:
`m q_m = [m]_Q p_m + (Q - 1) ∑_{j + k = m} q_j [k]_Q p_k`. The terms with `j = 0` or `k = 0`
vanish, since `q₀ = 0` and `[0]_Q = 0`. -/
theorem natCast_mul_ramPsum (Q : R) (m : ℕ) :
    (m : MvPolynomial σ R) * ramPsum σ R Q m =
      MvPolynomial.C (∑ i ∈ range m, Q ^ i) * MvPolynomial.psum σ R m +
        MvPolynomial.C (Q - 1) * ∑ x ∈ antidiagonal m,
          ramPsum σ R Q x.1 * (MvPolynomial.C (∑ i ∈ range x.2, Q ^ i) *
            MvPolynomial.psum σ R x.2) := by
  have h := congrArg (coeff m) (X_mul_derivative_mk_ramPsum (σ := σ) Q)
  rw [coeff_X_mul_derivative, coeff_mk, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul,
    coeff_mul, coeff_mk] at h
  simpa only [coeff_mk] using h

/-- **Ram's deformed power sums at `Q = 1` are the power sums**: `q_m = p_m` for `m ≠ 0`. -/
theorem ramPsum_one_left {m : ℕ} (hm : m ≠ 0) : ramPsum σ R 1 m = MvPolynomial.psum σ R m := by
  have hK : (mk fun n ↦ MvPolynomial.C (∑ i ∈ range n, (1 : R) ^ i) *
      MvPolynomial.hsymm σ R n) = X * d⁄dX (mk fun n ↦ MvPolynomial.hsymm σ R n) := by
    refine PowerSeries.ext fun n ↦ ?_
    simp [coeff_X_mul_derivative]
  have h := congrArg (coeff m) (mk_ramPsum_eq (σ := σ) (1 : R))
  rw [hK, X_mul_derivative_mk_hsymm, ← mul_assoc, mul_comm (PowerSeries.mk _) (PowerSeries.mk _),
    mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one, one_mul] at h
  simpa [hm] using h

/-- At `Q = 1` the products `q_μ` are the power-sum products `p_μ`. -/
@[simp]
theorem ramPsumPart_one_left {n : ℕ} (μ : n.Partition) :
    ramPsumPart σ R 1 μ = MvPolynomial.psumPart σ R μ := by
  rw [ramPsumPart, MvPolynomial.psumPart]
  congr 1
  exact Multiset.map_congr rfl fun m hm ↦ ramPsum_one_left (μ.parts_pos hm).ne'

/-- **Ram's deformed power sums are polynomials in the power sums.** Over a `ℚ`-algebra, `q_m`
lies in the subalgebra generated by `p₁, …, p_m`. -/
theorem ramPsum_mem_adjoin_psum [Algebra ℚ R] (Q : R) (m : ℕ) :
    ramPsum σ R Q m ∈ Algebra.adjoin R (MvPolynomial.psum σ R '' Set.Icc 1 m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    set A := Algebra.adjoin R (MvPolynomial.psum σ R '' Set.Icc 1 m)
    have hp {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) : MvPolynomial.psum σ R k ∈ A :=
      Algebra.subset_adjoin ⟨k, ⟨hk, hkm⟩, rfl⟩
    have hC (r : R) : MvPolynomial.C r ∈ A := algebraMap_mem A r
    -- The right side of the recursion lies in `A`.
    have hrhs : (m : MvPolynomial σ R) * ramPsum σ R Q m ∈ A := by
      rw [natCast_mul_ramPsum]
      refine add_mem (mul_mem (hC _) (hp hm le_rfl)) (mul_mem (hC _) (sum_mem fun x hx ↦ ?_))
      rw [mem_antidiagonal] at hx
      rcases Nat.eq_zero_or_pos x.2 with h0 | h0
      · simp [h0]
      refine mul_mem ?_ (mul_mem (hC _) (hp h0 (by omega)))
      exact Algebra.adjoin_mono (Set.image_mono (Set.Icc_subset_Icc_right (by omega)))
        (ih x.1 (by omega))
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have := Subalgebra.smul_mem A hrhs (algebraMap ℚ R (m : ℚ)⁻¹)
    rwa [algebraMap_smul, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hm'] at this

end PowerSum

/-! ### Small cases -/

section Small

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

/-- `q₁ = p₁`. -/
@[simp]
theorem ramPsum_one_right (Q : R) : ramPsum σ R Q 1 = MvPolynomial.psum σ R 1 := by
  simp [ramPsum, Finset.Nat.antidiagonal_succ, MvPolynomial.hsymm_one, MvPolynomial.psum_one]

/-- `q₂ = Q h₂ - e₂`, that is `Q s_(2) - s_(1,1)`. -/
theorem ramPsum_two (Q : R) :
    ramPsum σ R Q 2 = MvPolynomial.C Q * MvPolynomial.hsymm σ R 2 - MvPolynomial.esymm σ R 2 := by
  -- The `h`--`e` convolution in degree two: `e₂ - h₁ e₁ + h₂ = 0`.
  have hconv := sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R 2
  rw [ramPsum_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [sum_range_succ, sum_range_zero, zero_add] at hconv ⊢
  simp only [MvPolynomial.hsymm_zero, tsub_zero, even_two, Even.neg_pow, one_pow, one_mul,
    MvPolynomial.hsymm_one, Nat.add_one_sub_one, pow_one, MvPolynomial.esymm_one, neg_mul,
    mul_neg, tsub_self, pow_zero, MvPolynomial.esymm_zero, mul_one, OfNat.ofNat_ne_zero,
    ↓reduceIte, MvPolynomial.C_add, MvPolynomial.C_1, map_neg, range_zero, sum_empty,
    mul_zero, MvPolynomial.C_0, zero_mul, add_zero] at hconv ⊢
  linear_combination hconv

/-- `2 q₂ = (Q + 1) p₂ + (Q - 1) p₁²`, the case `m = 2` of the Newton-type recursion. -/
theorem two_mul_ramPsum_two (Q : R) :
    2 * ramPsum σ R Q 2 = MvPolynomial.C (Q + 1) * MvPolynomial.psum σ R 2 +
      MvPolynomial.C (Q - 1) * MvPolynomial.psum σ R 1 ^ 2 := by
  have h := natCast_mul_ramPsum (σ := σ) Q 2
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  simp only [Nat.cast_ofNat, pow_zero, pow_one, MvPolynomial.C_add, MvPolynomial.C_1, map_sub,
    ramPsum_zero_right, tsub_zero, zero_mul, ramPsum_one_right, MvPolynomial.psum_one,
    Nat.add_one_sub_one, one_mul, zero_add, tsub_self, range_zero, sum_empty,
    MvPolynomial.C_0, MvPolynomial.psum_zero, mul_zero, add_zero] at h
  simp only [map_add, map_sub, map_one, MvPolynomial.psum_one]
  linear_combination h

/-- **In one variable**, `q_m = Q ^ (m - 1) xᵐ` for `m ≠ 0`. -/
theorem ramPsum_of_unique [Unique σ] (Q : R) {m : ℕ} (hm : m ≠ 0) :
    ramPsum σ R Q m = MvPolynomial.C (Q ^ (m - 1)) * MvPolynomial.X default ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hh (b : ℕ) : MvPolynomial.hsymm σ R b = MvPolynomial.X default ^ b := by
    simpa [Fintype.prod_unique] using congrArg (coeff b) (mk_hsymm_eq_prod_mk_pow (σ := σ) R)
  have he (a : ℕ) (ha : 2 ≤ a) : MvPolynomial.esymm σ R a = 0 :=
    MvPolynomial.esymm_eq_zero_of_card_lt (by simp; omega)
  -- Only the terms with `a = 0` and `a = 1` survive, since `eₐ = 0` for `a ≥ 2`.
  rw [ramPsum_def, Finset.Nat.sum_antidiagonal_succ, sum_eq_single (0, k)
    (fun x hx hne ↦ by
      rw [he (x.1 + 1) (by grind [mem_antidiagonal]), zero_mul, mul_zero])
    (fun h ↦ absurd (mem_antidiagonal.mpr (zero_add k)) h)]
  simp only [pow_zero, sum_range_succ, one_mul, MvPolynomial.C_add, map_sum, MvPolynomial.C_pow,
    MvPolynomial.esymm_zero, hh, zero_add, pow_one, neg_mul, map_neg, MvPolynomial.esymm_one,
    univ_unique, sum_singleton, Nat.succ_eq_add_one, add_tsub_cancel_right]
  ring

end Small

end TauCeti
