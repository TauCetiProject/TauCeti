/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
import TauCeti.FieldTheory.RatFunc.NumDenom
import Mathlib.Algebra.BigOperators.Field
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Recurrence

/-!
# The generating series of weighted moments and its rational form

Let `β` be a finite family of elements of a commutative ring `R` (the *roots*) and `c` a family of
weights. The weighted moments are the sums `∑ i, c i * β i ^ n`. This file shows that their
generating series is the expansion of an explicit rational function: with

* `TauCeti.momentDenominator β = ∏ i, (1 - β i X)`,
* `TauCeti.momentNumerator β c = ∑ i, c i β i X ∏_{j ≠ i} (1 - β j X)`,
* `TauCeti.weightedMomentSeries β c`, the power series with constant coefficient `0` and `n`-th
  coefficient `∑ i, c i * β i ^ n` for `n > 0`,

the identity `D * G = B` holds in `R⟦X⟧` over every commutative ring, with no hypothesis on the
roots, the weights or the characteristic. Over a field this says that `G` is the Laurent expansion
of the rational function `B / D`. Since `D` has constant coefficient `1`, no division is needed in
`R⟦X⟧` to state it.

Over a field, for pairwise distinct roots, the poles of `B / D` are exactly the inverses of the
nonzero roots of nonzero weight: evaluating `B` at `(β k)⁻¹` leaves only the `k`-th summand, so the
simple zero of `D` at `(β k)⁻¹` cancels exactly when `c k = 0`. This is the cancellation analysis
behind reading the eigenvalues of Frobenius off the rational form of a zeta function: the
reciprocal roots that survive in lowest terms are the eigenvalues whose weights do not cancel.

## Main definitions

* `TauCeti.momentDenominator`, `TauCeti.momentNumerator`, `TauCeti.weightedMomentSeries`.

## Main results

* `TauCeti.momentDenominator_mul_weightedMomentSeries`: `D * G = B` in `R⟦X⟧`.
* `TauCeti.sum_coeff_momentDenominator_mul_sum_pow`: Newton's identities, with the zeroth power
  sum, for the roots `β`.
* `TauCeti.sum_coeff_momentDenominator_mul_sum_mul_pow_eq_zero`: every weighted moment sequence
  `∑ i, c i * β i ^ n`, the zeroth moment included, satisfies the linear recurrence whose
  coefficients are those of `D`, from `n = Fintype.card ι` on.
* `TauCeti.coe_weightedMomentSeries`: over a field, `G` is the Laurent expansion of `B / D`.
* `TauCeti.eval_momentNumerator_div_eval_momentDenominator`: `B (z) / D (z)` is the sum of the
  partial fractions `c i β i z / (1 - β i z)` when no denominator vanishes.
* `TauCeti.eval_inv_momentNumerator`: `B ((β k)⁻¹) = c k ∏_{j ≠ k} (1 - β j / β k)`.
* `TauCeti.isRoot_denom_momentNumerator_div_momentDenominator_iff`: for pairwise distinct roots,
  `B / D` has a pole at `(β k)⁻¹` exactly when `c k ≠ 0`, and
  `TauCeti.isRoot_denom_momentNumerator_div_momentDenominator_iff_exists`: these are all its poles.

## References

* J. S. Milne, *Lectures on étale cohomology*, Lemma 27.5 and its proof, pp. 155–156.
* Mircea Mustata, *Zeta functions in algebraic geometry*, proof of Lemma 3.8, equations
  (3.11)–(3.12), p. 21.
-/

public section

open Polynomial Finset
open scoped RatFunc

namespace TauCeti

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-! ### The denominator -/

/-- The common denominator `∏ i, (1 - β i X)` of the generating series of the weighted moments of
the roots `β`. Repeated roots contribute repeated factors and a zero root contributes `1`. -/
noncomputable def momentDenominator (β : ι → R) : R[X] :=
  ∏ i, (1 - C (β i) * X)

theorem momentDenominator_def (β : ι → R) : momentDenominator β = ∏ i, (1 - C (β i) * X) :=
  (rfl)

@[simp]
theorem eval_momentDenominator (β : ι → R) (z : R) :
    (momentDenominator β).eval z = ∏ i, (1 - β i * z) := by
  simp [momentDenominator, eval_prod]

@[simp]
theorem coeff_zero_momentDenominator (β : ι → R) : (momentDenominator β).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero, eval_momentDenominator]

theorem momentDenominator_ne_zero [Nontrivial R] (β : ι → R) : momentDenominator β ≠ 0 :=
  fun h ↦ by simpa [h] using coeff_zero_momentDenominator β

/-- Relabeling the roots does not change the denominator. -/
theorem momentDenominator_comp_equiv {κ : Type*} [Fintype κ] (β : ι → R) (e : κ ≃ ι) :
    momentDenominator (β ∘ e) = momentDenominator β :=
  e.prod_comp fun i ↦ 1 - C (β i) * X

/-- The denominator of a disjoint union of root families is the product of the denominators. -/
theorem momentDenominator_sumElim {κ : Type*} [Fintype κ] (β₁ : ι → R) (β₂ : κ → R) :
    momentDenominator (Sum.elim β₁ β₂) = momentDenominator β₁ * momentDenominator β₂ :=
  Fintype.prod_sum_type _

@[simp]
theorem map_momentDenominator {S : Type*} [CommRing S] (f : R →+* S) (β : ι → R) :
    (momentDenominator β).map f = momentDenominator (f ∘ β) := by
  simp [momentDenominator, Polynomial.map_prod]

/-! ### The numerator -/

variable [DecidableEq ι]

/-- The numerator `∑ i, c i β i X ∏_{j ≠ i} (1 - β j X)` of the generating series of the weighted
moments of the roots `β` with weights `c`, over the common denominator `momentDenominator β`. -/
noncomputable def momentNumerator (β c : ι → R) : R[X] :=
  ∑ i, C (c i * β i) * X * ∏ j ∈ univ.erase i, (1 - C (β j) * X)

theorem momentNumerator_def (β c : ι → R) :
    momentNumerator β c = ∑ i, C (c i * β i) * X * ∏ j ∈ univ.erase i, (1 - C (β j) * X) :=
  (rfl)

@[simp]
theorem eval_momentNumerator (β c : ι → R) (z : R) :
    (momentNumerator β c).eval z = ∑ i, c i * β i * z * ∏ j ∈ univ.erase i, (1 - β j * z) := by
  simp [momentNumerator, eval_finsetSum, eval_prod]

@[simp]
theorem coeff_zero_momentNumerator (β c : ι → R) : (momentNumerator β c).coeff 0 = 0 := by
  simp [coeff_zero_eq_eval_zero, eval_momentNumerator]

@[simp]
theorem momentNumerator_zero (β : ι → R) : momentNumerator β 0 = 0 := by
  simp [momentNumerator]

theorem momentNumerator_add (β c c' : ι → R) :
    momentNumerator β (c + c') = momentNumerator β c + momentNumerator β c' := by
  simp only [momentNumerator, ← sum_add_distrib, Pi.add_apply, add_mul, C_add]

theorem momentNumerator_smul (β c : ι → R) (a : R) :
    momentNumerator β (a • c) = C a * momentNumerator β c := by
  simp only [momentNumerator, mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, C_mul]

/-- Relabeling the roots and the weights together does not change the numerator. -/
theorem momentNumerator_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (β c : ι → R)
    (e : κ ≃ ι) : momentNumerator (β ∘ e) (c ∘ e) = momentNumerator β c := by
  unfold momentNumerator
  rw [← e.sum_comp fun i ↦ C (c i * β i) * X * ∏ j ∈ univ.erase i, (1 - C (β j) * X)]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  exact prod_nbij' e e.symm (by simp) (by simp [Equiv.symm_apply_eq]) (by simp) (by simp) (by simp)

/-- The numerator of a disjoint union of root families is `B₁ D₂ + B₂ D₁`. -/
theorem momentNumerator_sumElim {κ : Type*} [Fintype κ] [DecidableEq κ] (β₁ c₁ : ι → R)
    (β₂ c₂ : κ → R) :
    momentNumerator (Sum.elim β₁ β₂) (Sum.elim c₁ c₂) =
      momentNumerator β₁ c₁ * momentDenominator β₂ +
        momentNumerator β₂ c₂ * momentDenominator β₁ := by
  have hl (i : ι) : (univ : Finset (ι ⊕ κ)).erase (.inl i) = (univ.erase i).disjSum univ := by
    ext (j | j) <;> simp
  have hr (i : κ) : (univ : Finset (ι ⊕ κ)).erase (.inr i) = univ.disjSum (univ.erase i) := by
    ext (j | j) <;> simp
  simp only [momentNumerator, momentDenominator, Fintype.sum_sum_type, sum_mul, hl, hr,
    prod_disjSum, Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> refine sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem map_momentNumerator {S : Type*} [CommRing S] (f : R →+* S) (β c : ι → R) :
    (momentNumerator β c).map f = momentNumerator (f ∘ β) (f ∘ c) := by
  simp [momentNumerator, Polynomial.map_sum, Polynomial.map_prod]

omit [DecidableEq ι]

/-! ### The generating series -/

/-- The generating series of the weighted moments of the roots `β` with weights `c`: its `n`-th
coefficient is the moment `∑ i, c i * β i ^ n` for `n > 0`, and its constant coefficient is `0`
rather than the zeroth moment `∑ i, c i`. -/
noncomputable def weightedMomentSeries (β c : ι → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ i, c i * β i ^ n

@[simp]
theorem coeff_weightedMomentSeries (β c : ι → R) (n : ℕ) :
    PowerSeries.coeff n (weightedMomentSeries β c) = if n = 0 then 0 else ∑ i, c i * β i ^ n :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_weightedMomentSeries (β c : ι → R) :
    PowerSeries.constantCoeff (weightedMomentSeries β c) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_weightedMomentSeries]

theorem coeff_weightedMomentSeries_of_ne_zero (β c : ι → R) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (weightedMomentSeries β c) = ∑ i, c i * β i ^ n := by
  rw [coeff_weightedMomentSeries, ite_eq_right_iff.2 fun h ↦ absurd h hn]

/-- The generating series is the weighted sum of the geometric series `∑ (β i)ⁿ Xⁿ` with their
constant terms removed. -/
theorem weightedMomentSeries_eq_sum (β c : ι → R) :
    weightedMomentSeries β c =
      ∑ i, PowerSeries.C (c i) * (PowerSeries.mk (fun n ↦ β i ^ n) - 1) := by
  ext (_ | n)
  · simp
  · simp [map_sum, PowerSeries.coeff_one]

@[simp]
theorem weightedMomentSeries_zero (β : ι → R) : weightedMomentSeries β 0 = 0 := by
  simp [weightedMomentSeries_eq_sum]

theorem weightedMomentSeries_add (β c c' : ι → R) :
    weightedMomentSeries β (c + c') = weightedMomentSeries β c + weightedMomentSeries β c' := by
  simp only [weightedMomentSeries_eq_sum, ← sum_add_distrib, Pi.add_apply, map_add, add_mul]

theorem weightedMomentSeries_smul (β c : ι → R) (a : R) :
    weightedMomentSeries β (a • c) = PowerSeries.C a * weightedMomentSeries β c := by
  simp only [weightedMomentSeries_eq_sum, mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

/-- Relabeling the roots and the weights together does not change the generating series. -/
theorem weightedMomentSeries_comp_equiv {κ : Type*} [Fintype κ] (β c : ι → R) (e : κ ≃ ι) :
    weightedMomentSeries (β ∘ e) (c ∘ e) = weightedMomentSeries β c := by
  simp only [weightedMomentSeries_eq_sum, Function.comp_apply]
  exact e.sum_comp fun i ↦ PowerSeries.C (c i) * (PowerSeries.mk (fun n ↦ β i ^ n) - 1)

/-- The generating series of a disjoint union of root families is the sum of their series. -/
theorem weightedMomentSeries_sumElim {κ : Type*} [Fintype κ] (β₁ c₁ : ι → R) (β₂ c₂ : κ → R) :
    weightedMomentSeries (Sum.elim β₁ β₂) (Sum.elim c₁ c₂) =
      weightedMomentSeries β₁ c₁ + weightedMomentSeries β₂ c₂ := by
  simp only [weightedMomentSeries_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

@[simp]
theorem map_weightedMomentSeries {S : Type*} [CommRing S] (f : R →+* S) (β c : ι → R) :
    PowerSeries.map f (weightedMomentSeries β c) = weightedMomentSeries (f ∘ β) (f ∘ c) := by
  ext n
  simp [coeff_weightedMomentSeries, apply_ite f]

/-! ### The formal identity -/

/-- **The generating series of the weighted moments is rational**: `D * G = B` in `R⟦X⟧`, over
every commutative ring, for arbitrary roots and weights. -/
theorem momentDenominator_mul_weightedMomentSeries [DecidableEq ι] (β c : ι → R) :
    (momentDenominator β : PowerSeries R) * weightedMomentSeries β c = momentNumerator β c := by
  -- For a single root, `(1 - β X) (∑ βⁿ Xⁿ - 1) = β X`.
  have key (i : ι) : ((1 - C (β i) * X : R[X]) : PowerSeries R) *
      (PowerSeries.mk (fun n ↦ β i ^ n) - 1) = PowerSeries.C (β i) * PowerSeries.X := by
    have := powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (β i)
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
    linear_combination this
  rw [weightedMomentSeries_eq_sum, mul_sum, momentNumerator]
  refine (sum_congr rfl fun i _ ↦ ?_).trans (map_sum Polynomial.coeToPowerSeries.ringHom _ _).symm
  rw [momentDenominator, ← mul_prod_erase univ _ (mem_univ i)]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, map_mul] at key ⊢
  linear_combination (PowerSeries.C (c i) *
    ((∏ j ∈ univ.erase i, (1 - C (β j) * X) : R[X]) : PowerSeries R)) * key i

/-! ### The linear recurrence of the moments -/

/-- **Newton's identities with the zeroth power sum** for a finite family of roots `β`, repeated
and zero roots allowed: if `c k` are the coefficients of `momentDenominator β = ∏ᵢ (1 - βᵢ X)`, then
in every degree `m`, `∑ k ∈ range (m + 1), c k * ∑ᵢ βᵢ ^ (m - k) = (Fintype.card ι - m) * c m`. -/
theorem sum_coeff_momentDenominator_mul_sum_pow (β : ι → R) (m : ℕ) :
    ∑ k ∈ range (m + 1), (momentDenominator β).coeff k * ∑ i, β i ^ (m - k) =
      ((Fintype.card ι : R) - m) * (momentDenominator β).coeff m := by
  classical
  simpa only [Matrix.charpolyRev_diagonal, ← momentDenominator_def, Matrix.diagonal_pow,
    Matrix.trace_diagonal, Pi.pow_apply] using
    (Matrix.diagonal β).sum_coeff_charpolyRev_mul_trace_pow m

/-- **The linear recurrence of the weighted moments.** For a finite family of roots `β`, repeated
and zero roots allowed, and arbitrary weights `c`, the moments `∑ᵢ cᵢ βᵢ ^ j`, the zeroth moment
`∑ᵢ cᵢ` included, satisfy the linear recurrence whose coefficients are those of
`momentDenominator β = ∏ᵢ (1 - βᵢ X)`, from `m = Fintype.card ι` on. -/
theorem sum_coeff_momentDenominator_mul_sum_mul_pow_eq_zero (β c : ι → R) {m : ℕ}
    (hm : Fintype.card ι ≤ m) :
    ∑ k ∈ range (m + 1), (momentDenominator β).coeff k * ∑ i, c i * β i ^ (m - k) = 0 := by
  classical
  -- Read off the diagonal entries of the reversed Cayley–Hamilton theorem for `diagonal β`.
  have h (i : ι) : ∑ k ∈ range (m + 1), (momentDenominator β).coeff k * β i ^ (m - k) = 0 := by
    simpa only [Matrix.charpolyRev_diagonal, ← momentDenominator_def, Matrix.diagonal_pow,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Pi.pow_apply, smul_eq_mul,
      Matrix.zero_apply] using
      congrFun (congrFun ((Matrix.diagonal β).sum_coeff_charpolyRev_smul_pow_eq_zero hm) i) i
  simp_rw [mul_sum, mul_left_comm _ (c _)]
  rw [sum_comm]
  exact sum_eq_zero fun i _ ↦ by rw [← mul_sum, h, mul_zero]

/-! ### Comparison over a field -/

variable {K : Type*} [Field K]

/-- **The generating series is the Laurent expansion of `B / D`.** Over a field, the image of the
generating series of the weighted moments in `K⸨X⸩` is the image of the rational function
`momentNumerator β c / momentDenominator β`. -/
theorem coe_weightedMomentSeries [DecidableEq ι] (β c : ι → K) :
    (weightedMomentSeries β c : LaurentSeries K) =
      algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap K[X] (RatFunc K) (momentNumerator β c) /
          algebraMap K[X] (RatFunc K) (momentDenominator β)) := by
  have hD : ((momentDenominator β : PowerSeries K) : LaurentSeries K) ≠ 0 := by
    rw [ne_eq, ← map_zero (HahnSeries.ofPowerSeries ℤ K),
      HahnSeries.ofPowerSeries_injective.eq_iff, Polynomial.coe_eq_zero_iff]
    exact momentDenominator_ne_zero β
  rw [RatFunc.algebraMap_apply_div, Polynomial.algebraMap_hahnSeries_apply,
    Polynomial.algebraMap_hahnSeries_apply, eq_div_iff hD, ← map_mul,
    mul_comm (weightedMomentSeries β c),
    momentDenominator_mul_weightedMomentSeries]

/-- Over a field, when no factor `1 - β i z` vanishes, the value `B (z) / D (z)` is the sum of the
partial fractions `c i β i z / (1 - β i z)`. -/
theorem eval_momentNumerator_div_eval_momentDenominator [DecidableEq ι] (β c : ι → K) {z : K}
    (hz : ∀ i, 1 - β i * z ≠ 0) :
    (momentNumerator β c).eval z / (momentDenominator β).eval z =
      ∑ i, c i * β i * z / (1 - β i * z) := by
  rw [eval_momentNumerator, eval_momentDenominator, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_prod_erase univ _ (mem_univ i),
    mul_div_mul_right _ _ (prod_ne_zero_iff.2 fun j _ ↦ hz j)]

/-! ### Poles -/

/-- Evaluating the numerator at the inverse of a nonzero root `β k` leaves only the `k`-th
summand: `B ((β k)⁻¹) = c k ∏_{j ≠ k} (1 - β j / β k)`. -/
theorem eval_inv_momentNumerator [DecidableEq ι] (β c : ι → K) {k : ι} (hk : β k ≠ 0) :
    (momentNumerator β c).eval (β k)⁻¹ = c k * ∏ j ∈ univ.erase k, (1 - β j / β k) := by
  rw [eval_momentNumerator, sum_eq_single k]
  · simp [hk, div_eq_mul_inv]
  · intro i _ hik
    rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm hik, mem_univ k⟩) (by simp [hk]), mul_zero]
  · simp

/-- For pairwise distinct roots, the numerator vanishes at the inverse of a nonzero root `β k`
exactly when the weight `c k` is zero. -/
theorem eval_inv_momentNumerator_eq_zero_iff [DecidableEq ι] {β : ι → K}
    (hβ : Function.Injective β) (c : ι → K) {k : ι} (hk : β k ≠ 0) :
    (momentNumerator β c).eval (β k)⁻¹ = 0 ↔ c k = 0 := by
  rw [eval_inv_momentNumerator β c hk, mul_eq_zero, or_iff_left_iff_imp, prod_eq_zero_iff]
  rintro ⟨j, hj, h⟩
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hk] at h
  exact absurd (hβ h) (ne_of_mem_erase hj)

/-- The denominator vanishes at the inverse of every nonzero root. -/
theorem eval_inv_momentDenominator (β : ι → K) {k : ι} (hk : β k ≠ 0) :
    (momentDenominator β).eval (β k)⁻¹ = 0 := by
  rw [eval_momentDenominator]
  exact prod_eq_zero (mem_univ k) (by simp [hk])

/-- For pairwise distinct roots, the denominator has a simple zero at the inverse of a nonzero
root `β k`: it is `X - (β k)⁻¹` times a polynomial that does not vanish there. -/
private theorem momentDenominator_eq_X_sub_C_mul {β : ι → K}
    (hβ : Function.Injective β) {k : ι} (hk : β k ≠ 0) :
    ∃ u : K[X], momentDenominator β = (X - C (β k)⁻¹) * u ∧ ¬ u.IsRoot (β k)⁻¹ := by
  classical
  refine ⟨C (-β k) * ∏ j ∈ univ.erase k, (1 - C (β j) * X), ?_, ?_⟩
  · have h : C (β k)⁻¹ * C (β k) = 1 := by rw [← C_mul, inv_mul_cancel₀ hk, C_1]
    rw [momentDenominator, ← mul_prod_erase univ _ (mem_univ k), ← mul_assoc, C_neg]
    congr 1
    linear_combination -h
  · simp only [IsRoot, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X]
    refine mul_ne_zero (neg_ne_zero.2 hk) (prod_ne_zero_iff.2 fun j hj h ↦ ?_)
    rw [sub_eq_zero, eq_comm, mul_inv_eq_one₀ hk] at h
    exact ne_of_mem_erase hj (hβ h)

/-- **The pole-cancellation criterion.** For pairwise distinct roots `β` and a nonzero root
`β k`, the rational function `B / D` has a pole at `(β k)⁻¹`, that is its normalized denominator
vanishes there, exactly when the weight `c k` is nonzero. -/
theorem isRoot_denom_momentNumerator_div_momentDenominator_iff [DecidableEq ι] {β : ι → K}
    (hβ : Function.Injective β) (c : ι → K) {k : ι} (hk : β k ≠ 0) :
    (algebraMap K[X] (RatFunc K) (momentNumerator β c) /
        algebraMap K[X] (RatFunc K) (momentDenominator β)).denom.IsRoot (β k)⁻¹ ↔ c k ≠ 0 := by
  obtain ⟨u, hD, hu⟩ := momentDenominator_eq_X_sub_C_mul hβ hk
  rw [RatFunc.isRoot_denom_div_iff hD hu, IsRoot, eval_inv_momentNumerator_eq_zero_iff hβ c hk]

/-- **The poles of `B / D`.** For pairwise distinct roots `β`, the poles of the rational function
`B / D` are exactly the inverses of the nonzero roots of nonzero weight. -/
theorem isRoot_denom_momentNumerator_div_momentDenominator_iff_exists [DecidableEq ι]
    {β : ι → K} (hβ : Function.Injective β) (c : ι → K) (a : K) :
    (algebraMap K[X] (RatFunc K) (momentNumerator β c) /
        algebraMap K[X] (RatFunc K) (momentDenominator β)).denom.IsRoot a ↔
      ∃ k, β k ≠ 0 ∧ a = (β k)⁻¹ ∧ c k ≠ 0 := by
  constructor
  · intro ha
    have hD : (momentDenominator β).IsRoot a := by
      obtain ⟨q, hq⟩ := RatFunc.denom_div_dvd (momentNumerator β c) (momentDenominator β)
      rw [IsRoot, hq, eval_mul, ha.eq_zero, zero_mul]
    rw [IsRoot, eval_momentDenominator, prod_eq_zero_iff] at hD
    obtain ⟨k, -, hk⟩ := hD
    have hβk : β k ≠ 0 := by rintro h; simp [h] at hk
    have hak : a = (β k)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -hk)
    subst hak
    exact ⟨k, hβk, rfl, (isRoot_denom_momentNumerator_div_momentDenominator_iff hβ c hβk).1 ha⟩
  · rintro ⟨k, hk, rfl, hc⟩
    exact (isRoot_denom_momentNumerator_div_momentDenominator_iff hβ c hk).2 hc

end TauCeti
