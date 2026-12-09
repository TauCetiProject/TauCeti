/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Prime
public import TauCeti.RingTheory.MvPolynomial.WeightFiltration
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The first divided difference of a bivariate polynomial

`MvPolynomial.firstDividedDifference` sends `Q(u,v)` to the polynomial
`D_Q(u,u',v) = (Q(u',v) - Q(u,v))/(u' - u)`. It is defined monomial by monomial, without
inverting a variable difference or assuming a domain. The exact-quotient identity remains
valid after arbitrary specialization, including at `u = u'`. With weights `a,b` on the
source variables and `a,a,b` on the target variables, it lowers weighted degree by `a`, and
likewise lowers a weight bound by `a`.

This is the polynomial appearing in the braid defect for quiver Hecke algebras, with the
conventions of R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
-/

public section

namespace MvPolynomial

open scoped BigOperators

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The first divided difference of a bivariate polynomial, with target variables `u,u',v`
indexed by `0,1,2`. The image of `u^p v^q` is
`v^q * ∑ a < p, u'^a * u^(p-1-a)`. -/
noncomputable def firstDividedDifference :
    MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 3) R :=
  (Finsupp.linearCombination R fun m : Fin 2 →₀ ℕ =>
    X 2 ^ m 1 * ∑ a ∈ Finset.range (m 0), X 1 ^ a * X 0 ^ (m 0 - 1 - a)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The monomial formula, valid over every commutative semiring. -/
@[simp]
theorem firstDividedDifference_monomial (m : Fin 2 →₀ ℕ) (c : R) :
    firstDividedDifference (monomial m c) =
      C c * X 2 ^ m 1 * ∑ a ∈ Finset.range (m 0), X 1 ^ a * X 0 ^ (m 0 - 1 - a) := by
  simp [firstDividedDifference, Finsupp.linearCombination_apply,
    monomial, AddMonoidAlgebra.lsingle_apply, Algebra.smul_def, mul_assoc]

@[simp]
theorem firstDividedDifference_C (c : R) : firstDividedDifference (C c : MvPolynomial (Fin 2) R) =
    0 := by
  rw [C_apply, firstDividedDifference_monomial]
  simp

/-- Scalar multiplication commutes with the divided difference. -/
@[simp]
theorem firstDividedDifference_C_mul (c : R) (Q : MvPolynomial (Fin 2) R) :
    firstDividedDifference (C c * Q) = C c * firstDividedDifference Q := by
  simpa only [smul_eq_C_mul] using firstDividedDifference.map_smul c Q

/-- The divided difference of a pure power in the first variable. -/
@[simp]
theorem firstDividedDifference_X_zero_pow (n : ℕ) :
    firstDividedDifference (X 0 ^ n : MvPolynomial (Fin 2) R) =
      ∑ a ∈ Finset.range n, X 1 ^ a * X 0 ^ (n - 1 - a) := by
  rw [X_pow_eq_monomial, firstDividedDifference_monomial]
  simp

/-- Pure powers of the second variable have zero first divided difference. -/
@[simp]
theorem firstDividedDifference_X_one_pow (n : ℕ) :
    firstDividedDifference (X 1 ^ n : MvPolynomial (Fin 2) R) = 0 := by
  rw [X_pow_eq_monomial, firstDividedDifference_monomial]
  simp

/-- The divided difference of the first variable is one. -/
@[simp]
theorem firstDividedDifference_X_zero :
    firstDividedDifference (X 0 : MvPolynomial (Fin 2) R) = 1 := by
  simpa using firstDividedDifference_X_zero_pow (R := R) 1

/-- The divided difference of the second variable is zero. -/
@[simp]
theorem firstDividedDifference_X_one :
    firstDividedDifference (X 1 : MvPolynomial (Fin 2) R) = 0 := by
  simpa using firstDividedDifference_X_one_pow (R := R) 1

/-- Divided differences commute with arbitrary homomorphisms of coefficient rings. -/
@[simp]
theorem firstDividedDifference_map (f : R →+* S) (Q : MvPolynomial (Fin 2) R) :
    firstDividedDifference (map f Q) = map f (firstDividedDifference Q) := by
  induction Q using induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m c => simp [firstDividedDifference_monomial]

/-- The product rule for divided differences in the first variable. -/
theorem firstDividedDifference_mul (Q T : MvPolynomial (Fin 2) R) :
    firstDividedDifference (Q * T) =
      firstDividedDifference Q * rename ![1, 2] T +
        rename ![0, 2] Q * firstDividedDifference T := by
  have hsum (m n : ℕ) :
      (∑ a ∈ Finset.range (m + n), (X 1 : MvPolynomial (Fin 3) R) ^ a *
        X 0 ^ (m + n - 1 - a)) =
      (∑ a ∈ Finset.range m, X 1 ^ a * X 0 ^ (m - 1 - a)) * X 1 ^ n +
        X 0 ^ m * ∑ a ∈ Finset.range n, X 1 ^ a * X 0 ^ (n - 1 - a) := by
    rw [Nat.add_comm m n, Finset.sum_range_add, Finset.sum_mul, Finset.mul_sum, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      have he : n + m - 1 - (n + a) = m - 1 - a := by omega
      rw [he, pow_add]
      ring
    · apply Finset.sum_congr rfl
      intro a ha
      have he : n + m - 1 - a = m + (n - 1 - a) := by
        have := Finset.mem_range.mp ha
        omega
      rw [he, pow_add]
      ring
  induction Q using induction_on' with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
  | monomial m c =>
    induction T using induction_on' with
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
    | monomial n d =>
      simp [monomial_mul_monomial, firstDividedDifference_monomial, rename_eq_aeval,
        aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, hsum, pow_add]
      ring

/-- The first divided difference lowers weighted degree by the weight of the first variable.
The two copies of that variable have the same target weight. -/
theorem IsWeightedHomogeneous.firstDividedDifference {Q : MvPolynomial (Fin 2) R}
    {a b n : ℕ} (hQ : Q.IsWeightedHomogeneous ![a, b] (n + a)) :
    (firstDividedDifference Q).IsWeightedHomogeneous ![a, a, b] n := by
  induction hQ using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isWeightedHomogeneous_zero R ![a, a, b] n
  | add p q _ _ hp hq => simpa using hp.add hq
  | monomial d c hd =>
    rw [firstDividedDifference_monomial, Finset.mul_sum]
    apply IsWeightedHomogeneous.sum
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hpow : d 0 - 1 - r + r + 1 = d 0 := by omega
    have hm := (((isWeightedHomogeneous_X R (![a, a, b]) 2).pow (d 1)).C_mul c).mul
      (((isWeightedHomogeneous_X R (![a, a, b]) 1).pow r).mul
        ((isWeightedHomogeneous_X R (![a, a, b]) 0).pow (d 0 - 1 - r)))
    simp only [Finsupp.weight_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      nsmul_eq_mul, Nat.cast_id] at hd hm
    convert hm using 1
    apply Nat.add_right_cancel (m := a)
    calc
      n + a = d 0 * a + d 1 * b := hd.symm
      _ = (d 0 - 1 - r + r + 1) * a + d 1 * b := by rw [hpow]
      _ = _ := by ring

/-- The first divided difference commutes with taking weighted homogeneous components, up to
the shift by the weight of the first variable: the component of weight `n` of the divided
difference comes from the component of weight `n + a`. -/
theorem firstDividedDifference_weightedHomogeneousComponent {a b n : ℕ}
    (Q : MvPolynomial (Fin 2) R) :
    firstDividedDifference (weightedHomogeneousComponent ![a, b] (n + a) Q) =
      weightedHomogeneousComponent ![a, a, b] n (firstDividedDifference Q) := by
  induction Q using induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial m c =>
    set W := Finsupp.weight ![a, b] m
    have hm : (monomial m c).IsWeightedHomogeneous ![a, b] W :=
      isWeightedHomogeneous_monomial _ _ _ rfl
    by_cases hm0 : m 0 = 0
    · -- Without the first variable the divided difference vanishes.
      have hz : firstDividedDifference (monomial m c) = 0 := by
        simp [firstDividedDifference_monomial, hm0]
      rw [hz, map_zero]
      by_cases hW : n + a = W
      · rw [hW, hm.weightedHomogeneousComponent_same, hz]
      · rw [hm.weightedHomogeneousComponent_ne _ hW, map_zero]
    · have ha : a ≤ W := by
        simpa using Finsupp.le_weight_of_ne_zero' ![a, b] (s := 0) hm0
      have hd := IsWeightedHomogeneous.firstDividedDifference
        (n := W - a) (show (monomial m c).IsWeightedHomogeneous ![a, b] (W - a + a) by
          rwa [Nat.sub_add_cancel ha])
      by_cases hW : n + a = W
      · rw [hW, hm.weightedHomogeneousComponent_same, show n = W - a by omega,
          hd.weightedHomogeneousComponent_same]
      · rw [hm.weightedHomogeneousComponent_ne _ hW, map_zero,
          hd.weightedHomogeneousComponent_ne _ (by omega)]

/-- Dividing a first-variable difference lowers its weight bound by the weight of that
variable. The two copies of the first variable have the same weight; zero weights and
arbitrary commutative coefficient semirings are allowed. -/
theorem firstDividedDifference_mem_weightFiltration {u v n : ℕ}
    {Q : MvPolynomial (Fin 2) R}
    (hQ : Q ∈ TauCeti.MvPolynomial.weightFiltration R ![u, v] (n + u)) :
    firstDividedDifference Q ∈ TauCeti.MvPolynomial.weightFiltration R ![u, u, v] n := by
  classical
  rw [Q.as_sum, map_sum]
  apply Submodule.sum_mem
  intro m hm
  have hm' : m 0 * u + m 1 * v ≤ n + u := by
    simpa [Finsupp.weight_eq_sum, Fin.sum_univ_two] using
      TauCeti.MvPolynomial.mem_weightFiltration_iff.mp hQ m hm
  rw [firstDividedDifference_monomial, Finset.mul_sum]
  apply Submodule.sum_mem
  intro a ha
  rw [← mul_assoc, C_mul_X_pow_eq_monomial, ← monomial_add_single,
    ← monomial_add_single]
  simp only [TauCeti.MvPolynomial.monomial_mem_weightFiltration_iff, map_add,
    Finsupp.weight_single, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  have ha' := Finset.mem_range.mp ha
  have he : m 0 - 1 - a + a + 1 = m 0 := by omega
  exact Or.inl (by nlinarith)

/-- The first divided difference is symmetric in its first two variables `u,u'`. -/
@[simp]
theorem rename_swap_firstDividedDifference (Q : MvPolynomial (Fin 2) R) :
    rename (Equiv.swap (0 : Fin 3) 1) (firstDividedDifference Q) = firstDividedDifference Q := by
  induction Q using induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial m c =>
    rw [firstDividedDifference_monomial]
    simp only [map_mul, map_sum, map_pow, rename_C, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    have hreflect : m 0 - 1 - (m 0 - 1 - a) = a := by omega
    rw [mul_comm, hreflect]

/-- Rescaling the first variable multiplies its divided difference by the same scalar.
Both copies of the first variable in the target must be rescaled together. -/
theorem firstDividedDifference_rescale (a b : R) (Q : MvPolynomial (Fin 2) R) :
    firstDividedDifference (rescale ![a, b] Q) =
      C a * rescale ![a, a, b] (firstDividedDifference Q) := by
  induction Q using induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial m c =>
    rw [rescale_monomial, firstDividedDifference_monomial,
      firstDividedDifference_monomial]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finsupp.prod_pow, Fin.prod_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_mul, algHom_C, algebraMap_eq, map_pow, rescale_X,
      Matrix.cons_val, map_sum]
    simp only [mul_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have he : m 0 = 1 + r + (m 0 - 1 - r) := by
      have := Finset.mem_range.mp hr
      omega
    have hpow : (C a : MvPolynomial (Fin 3) R) ^ m 0 =
        C a * C a ^ r * C a ^ (m 0 - 1 - r) := by
      calc
        _ = C a ^ (1 + r + (m 0 - 1 - r)) := by rw [← he]
        _ = _ := by rw [pow_add, pow_add, pow_one]
    rw [hpow]
    ring

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The first divided difference is an exact polynomial quotient. -/
theorem sub_mul_firstDividedDifference (Q : MvPolynomial (Fin 2) R) :
    (X 1 - X 0) * firstDividedDifference Q =
      rename ![1, 2] Q - rename ![0, 2] Q := by
  induction Q using induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]; ring
  | monomial m c =>
    rw [firstDividedDifference_monomial]
    have h := (Commute.all (X 1 : MvPolynomial (Fin 3) R) (X 0)).mul_geom_sum₂ (m 0)
    rw [mul_left_comm, h]
    simp [rename_eq_aeval, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
    ring

/-- The divided difference is the unique polynomial with the exact-quotient identity. -/
theorem firstDividedDifference_eq_iff {Q : MvPolynomial (Fin 2) R}
    {D : MvPolynomial (Fin 3) R} :
    firstDividedDifference Q = D ↔
      (X 1 - X 0) * D = rename ![1, 2] Q - rename ![0, 2] Q := by
  refine ⟨fun h => h ▸ sub_mul_firstDividedDifference Q, fun h => ?_⟩
  apply (TauCeti.isRegular_X_sub_X (R := R) (by decide : (1 : Fin 3) ≠ 0)).left
  exact (sub_mul_firstDividedDifference Q).trans h.symm

/-- Exactness survives arbitrary specialization of all three variables. -/
theorem sub_mul_eval₂_firstDividedDifference (Q : MvPolynomial (Fin 2) R)
    (f : R →+* S) (u u' v : S) :
    (u' - u) * eval₂ f ![u, u', v] (firstDividedDifference Q) =
      eval₂ f ![u', v] Q - eval₂ f ![u, v] Q := by
  have h := congrArg (eval₂Hom f ![u, u', v]) (sub_mul_firstDividedDifference Q)
  have h₁ : ![u, u', v] ∘ (![1, 2] : Fin 2 → Fin 3) = ![u', v] := by
    ext i
    fin_cases i <;> rfl
  have h₀ : ![u, u', v] ∘ (![0, 2] : Fin 2 → Fin 3) = ![u, v] := by
    ext i
    fin_cases i <;> rfl
  simpa [coe_eval₂Hom, eval₂_sub, eval₂_mul, eval₂_rename, h₁, h₀] using h

end CommRing

end MvPolynomial
