/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Linear differential systems with polynomial coefficients

Let `R` be a commutative ring, `T ∈ R[X]` a polynomial and `M` a square matrix over `R[X]`. A
vector `F` of formal power series *solves the system* `T F' = M F`
(`TauCeti.SolvesSystem T M F`) if `T Fᵢ' = ∑ⱼ Mᵢⱼ Fⱼ` for every `i`. When `T ≠ 0` this is the
differential system `F' = G F` with the rational matrix `G = M / T`; the polynomial form avoids
rational functions and is the form in which Siegel's E- and G-functions are assumed to satisfy a
system in the Siegel–Shidlovskii and Galochkin–Chudnovsky theorems.

Over a `ℚ`-algebra the higher derivatives of a solution are again given by polynomial matrices.
Writing `F⁽ᵐ⁾ / m! = Bₘ F` with rational matrices `Bₘ`, the polynomial matrices `Pₘ = Tᵐ Bₘ`
satisfy `P₀ = 1` and

  `(m + 1) Pₘ₊₁ = T Pₘ' + Pₘ M - m T' Pₘ`,

with entrywise derivatives. This recursion defines `TauCeti.scaledDividedSystemIterates T M m`
for every `T` and `M`, and for every solution `F` it gives `Tᵐ F⁽ᵐ⁾ = m! Pₘ F`
(`TauCeti.SolvesSystem.pow_mul_iterate_derivative`), with no hypothesis on `T`. Galochkin's
condition on the growth of the denominators of the `Pₘ` is the arithmetic input of the
Galochkin–Chudnovsky theorem. The analytic reading of the system on a disc of convergence is in
`TauCeti.RingTheory.PowerSeries.DifferentialSystem.Analytic`.

## Main definitions

* `TauCeti.SolvesSystem T M F`: the vector `F` solves `T F' = M F`.
* `TauCeti.scaledDividedSystemIterates T M m`: the polynomial matrices `Pₘ`.

## Main results

* `TauCeti.solvesSystem_iff_mulVec`: the system in matrix form.
* `TauCeti.SolvesSystem.add`, `TauCeti.SolvesSystem.smul`, `TauCeti.SolvesSystem.sum`: solutions
  of one system are closed under constant linear combinations.
* `TauCeti.SolvesSystem.mul_left`, `TauCeti.solvesSystem_mul_left_iff`: multiplying `T` and `M`
  by a common polynomial keeps the solutions, and by a nonzero one over a domain gives the same
  solutions.
* `TauCeti.succ_nsmul_scaledDividedSystemIterates_succ`: the recursion of the `Pₘ`.
* `TauCeti.SolvesSystem.pow_mul_iterate_derivative`: `Tᵐ F⁽ᵐ⁾ = m! Pₘ F` for every solution.
* `TauCeti.scaledDividedSystemIterates_one_sub_X_one`,
  `TauCeti.scaledDividedSystemIterates_one_one` and
  `TauCeti.scaledDividedSystemIterates_one_zero_succ`: for `y' = y / (1 - z)` every `Pₘ` is the
  identity, for `y' = y` it is `1 / m!`, and for `y' = 0` it vanishes for `m ≥ 1`.

## References

* F. Beukers, *E-functions and G-functions*, lecture notes, Southwestern Center for Arithmetic
  Geometry, 2008, §2.2, §4.4 and §5.2, Lemma 5.2.1.
-/

public section

open Polynomial
open scoped Nat PowerSeries

namespace TauCeti

/-! ### Solutions of a system -/

section Semiring

variable {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]

/-- The vector `F` of power series solves the linear differential system `T F' = M F` with
polynomial `T` and polynomial matrix `M`: `T Fᵢ' = ∑ⱼ Mᵢⱼ Fⱼ` for every `i`. For `T ≠ 0` this is
the system `F' = (M / T) F`; for `T = 0` and `M = 0` every vector is a solution. -/
def SolvesSystem (T : R[X]) (M : Matrix ι ι R[X]) (F : ι → R⟦X⟧) : Prop :=
  ∀ i, (T : R⟦X⟧) * d⁄dX (F i) = ∑ j, (M i j : R⟦X⟧) * F j

variable {T : R[X]} {M : Matrix ι ι R[X]} {F G : ι → R⟦X⟧}

/-- Unfolding `SolvesSystem`: the component equations `T Fᵢ' = ∑ⱼ Mᵢⱼ Fⱼ`. -/
theorem solvesSystem_def :
    SolvesSystem T M F ↔ ∀ i, (T : R⟦X⟧) * d⁄dX (F i) = ∑ j, (M i j : R⟦X⟧) * F j :=
  Iff.rfl

/-- The system `T F' = M F` in matrix form, with `M` read as a matrix of power series. -/
theorem solvesSystem_iff_mulVec :
    SolvesSystem T M F ↔ (fun i ↦ (T : R⟦X⟧) * d⁄dX (F i)) = Matrix.mulVec (M.map (↑)) F := by
  simp [solvesSystem_def, funext_iff, Matrix.mulVec, dotProduct]

/-- The zero vector solves every system. -/
theorem solvesSystem_zero : SolvesSystem T M 0 := by
  simp [solvesSystem_def]

/-- The sum of two solutions of a system is a solution. -/
theorem SolvesSystem.add (hF : SolvesSystem T M F) (hG : SolvesSystem T M G) :
    SolvesSystem T M (F + G) := by
  intro i
  simp [hF i, hG i, mul_add, Finset.sum_add_distrib]

/-- A constant multiple of a solution of a system is a solution. -/
theorem SolvesSystem.smul (c : R) (hF : SolvesSystem T M F) : SolvesSystem T M (c • F) := by
  intro i
  simp only [Pi.smul_apply, Derivation.map_smul, mul_smul_comm, hF i, Finset.smul_sum]

/-- Solutions of one system are closed under constant linear combinations. -/
theorem SolvesSystem.sum {κ : Type*} (s : Finset κ) (c : κ → R) {F : κ → ι → R⟦X⟧}
    (hF : ∀ k ∈ s, SolvesSystem T M (F k)) : SolvesSystem T M (∑ k ∈ s, c k • F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using solvesSystem_zero
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact ((hF k (s.mem_insert_self k)).smul (c k)).add
      (ih fun l hl ↦ hF l (Finset.mem_insert_of_mem hl))

/-- Multiplying `T` and `M` by a common polynomial keeps every solution. -/
theorem SolvesSystem.mul_left (P : R[X]) (hF : SolvesSystem T M F) :
    SolvesSystem (P * T) (P • M) F := by
  intro i
  simp [mul_assoc, hF i, Finset.mul_sum]

end Semiring

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {T : R[X]} {M : Matrix ι ι R[X]}
  {F : ι → R⟦X⟧}

/-- Over a domain, multiplying `T` and `M` by a common nonzero polynomial does not change the
solutions. -/
theorem solvesSystem_mul_left_iff [IsDomain R] {P : R[X]} (hP : P ≠ 0) :
    SolvesSystem (P * T) (P • M) F ↔ SolvesSystem T M F := by
  refine ⟨fun h i ↦ ?_, SolvesSystem.mul_left P⟩
  have hP' : (P : R⟦X⟧) ≠ 0 := by rwa [Ne, Polynomial.coe_eq_zero_iff]
  refine mul_left_cancel₀ hP' ?_
  simpa [mul_assoc, Finset.mul_sum] using h i

/-- The exponential series solves the scalar system `y' = y`, that is `T = 1` and `M = 1`. -/
theorem solvesSystem_exp [Algebra ℚ R] :
    SolvesSystem (1 : R[X]) (1 : Matrix (Fin 1) (Fin 1) R[X]) fun _ ↦ PowerSeries.exp R := by
  simp [solvesSystem_def, PowerSeries.derivative_exp]

/-! ### The scaled divided iterates -/

section Iterates

variable [DecidableEq ι] [Algebra ℚ R]

/-- The polynomial matrices `Pₘ = Tᵐ Bₘ` of the system `T F' = M F`, where `F⁽ᵐ⁾ / m! = Bₘ F`:
`P₀ = 1` and `Pₘ₊₁ = (T Pₘ' + Pₘ M - m T' Pₘ) / (m + 1)`, with entrywise derivatives. -/
noncomputable def scaledDividedSystemIterates (T : R[X]) (M : Matrix ι ι R[X]) :
    ℕ → Matrix ι ι R[X]
  | 0 => 1
  | m + 1 => ((m + 1 : ℚ)⁻¹) • (T • (scaledDividedSystemIterates T M m).map derivative +
      scaledDividedSystemIterates T M m * M -
        ((m : R[X]) * derivative T) • scaledDividedSystemIterates T M m)

/-- The zeroth scaled divided iterate is the identity matrix. -/
@[simp]
theorem scaledDividedSystemIterates_zero (T : R[X]) (M : Matrix ι ι R[X]) :
    scaledDividedSystemIterates T M 0 = 1 := by
  rw [scaledDividedSystemIterates]

/-- The defining recursion of the scaled divided iterates. -/
theorem scaledDividedSystemIterates_succ (T : R[X]) (M : Matrix ι ι R[X]) (m : ℕ) :
    scaledDividedSystemIterates T M (m + 1) =
      ((m + 1 : ℚ)⁻¹) • (T • (scaledDividedSystemIterates T M m).map derivative +
        scaledDividedSystemIterates T M m * M -
          ((m : R[X]) * derivative T) • scaledDividedSystemIterates T M m) := by
  rw [scaledDividedSystemIterates]

/-- The recursion of the scaled divided iterates without division:
`(m + 1) Pₘ₊₁ = T Pₘ' + Pₘ M - m T' Pₘ`. -/
theorem succ_nsmul_scaledDividedSystemIterates_succ (T : R[X]) (M : Matrix ι ι R[X]) (m : ℕ) :
    (m + 1) • scaledDividedSystemIterates T M (m + 1) =
      T • (scaledDividedSystemIterates T M m).map derivative +
        scaledDividedSystemIterates T M m * M -
          ((m : R[X]) * derivative T) • scaledDividedSystemIterates T M m := by
  rw [scaledDividedSystemIterates_succ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have : ((m + 1 : ℕ) : ℚ) * (m + 1 : ℚ)⁻¹ = 1 := by
    rw [Nat.cast_succ, mul_inv_cancel₀ (by positivity)]
  rw [this, one_smul]

/-- For the scalar system `y' = y / (1 - z)`, every scaled divided iterate is the identity. -/
@[simp]
theorem scaledDividedSystemIterates_one_sub_X_one (m : ℕ) :
    scaledDividedSystemIterates (1 - Polynomial.X : R[X]) (1 : Matrix ι ι R[X]) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scaledDividedSystemIterates_succ, ih]
    have h1 : (1 : Matrix ι ι R[X]).map derivative = 0 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have h2 : (1 : Matrix ι ι R[X]) * 1 -
        ((m : R[X]) * derivative (1 - Polynomial.X : R[X])) • (1 : Matrix ι ι R[X]) =
          ((m + 1 : ℕ) : ℚ) • (1 : Matrix ι ι R[X]) := by
      rw [Nat.cast_smul_eq_nsmul]
      ext i j
      by_cases hij : i = j <;> simp [hij]
      ring
    rw [h1, smul_zero, zero_add, h2, smul_smul, Nat.cast_succ, inv_mul_cancel₀ (by positivity),
      one_smul]

/-- For the scalar system `y' = y`, the scaled divided iterates are `1 / m!`. -/
@[simp]
theorem scaledDividedSystemIterates_one_one (m : ℕ) :
    scaledDividedSystemIterates (1 : R[X]) (1 : Matrix ι ι R[X]) m = ((m ! : ℚ)⁻¹) • 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [scaledDividedSystemIterates_succ, ih]
    have h1 : (((m ! : ℚ)⁻¹) • (1 : Matrix ι ι R[X])).map derivative = 0 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [h1, smul_zero, zero_add, mul_one, derivative_one, mul_zero, zero_smul, sub_zero, smul_smul,
      Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_succ]

/-- For the system `y' = 0`, that is `T = 1` and `M = 0`, every scaled divided iterate after the
first vanishes. -/
@[simp]
theorem scaledDividedSystemIterates_one_zero_succ (m : ℕ) :
    scaledDividedSystemIterates (1 : R[X]) (0 : Matrix ι ι R[X]) (m + 1) = 0 := by
  induction m with
  | zero =>
    have h1 : (1 : Matrix ι ι R[X]).map derivative = 0 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    simp [scaledDividedSystemIterates_succ, h1]
  | succ m ih =>
    rw [scaledDividedSystemIterates_succ, ih]
    simp

/-! ### Higher derivatives of a solution -/

/-- The vector `∑ⱼ Aᵢⱼ Fⱼ` of power series. -/
private noncomputable def polyMulVec (A : Matrix ι ι R[X]) (F : ι → R⟦X⟧) (i : ι) : R⟦X⟧ :=
  ∑ j, (A i j : R⟦X⟧) * F j

omit [Algebra ℚ R] in
private theorem polyMulVec_one (F : ι → R⟦X⟧) (i : ι) : polyMulVec 1 F i = F i := by
  simp [polyMulVec, Matrix.one_apply, apply_ite (fun p : R[X] ↦ (p : R⟦X⟧))]

omit [DecidableEq ι] [Algebra ℚ R] in
private theorem polyMulVec_sub (A B : Matrix ι ι R[X]) (F : ι → R⟦X⟧) (i : ι) :
    polyMulVec (A - B) F i = polyMulVec A F i - polyMulVec B F i := by
  simp [polyMulVec, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq ι] [Algebra ℚ R] in
private theorem polyMulVec_nsmul (n : ℕ) (A : Matrix ι ι R[X]) (F : ι → R⟦X⟧) (i : ι) :
    polyMulVec (n • A) F i = n • polyMulVec A F i := by
  simp [polyMulVec, Finset.smul_sum, ← coeToPowerSeries.ringHom_apply, mul_assoc]

omit [DecidableEq ι] [Algebra ℚ R] in
private theorem polyMulVec_smul (p : R[X]) (A : Matrix ι ι R[X]) (F : ι → R⟦X⟧) (i : ι) :
    polyMulVec (p • A) F i = (p : R⟦X⟧) * polyMulVec A F i := by
  simp [polyMulVec, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] [Algebra ℚ R] in
/-- Differentiating `A F` for a solution `F` of `T F' = M F` and multiplying by `T` gives
`(T A' + A M) F`. -/
private theorem SolvesSystem.mul_derivative_polyMulVec (hF : SolvesSystem T M F)
    (A : Matrix ι ι R[X]) (i : ι) :
    (T : R⟦X⟧) * d⁄dX (polyMulVec A F i) = polyMulVec (T • A.map derivative + A * M) F i := by
  have hAM : polyMulVec (A * M) F i = ∑ k, (A i k : R⟦X⟧) * ((T : R⟦X⟧) * d⁄dX (F k)) := by
    simp_rw [hF _]
    simp only [polyMulVec, Matrix.mul_apply, ← coeToPowerSeries.ringHom_apply, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hadd : polyMulVec (T • A.map derivative + A * M) F i =
      polyMulVec (T • A.map derivative) F i + polyMulVec (A * M) F i := by
    simp [polyMulVec, add_mul, Finset.sum_add_distrib]
  rw [hadd, hAM, polyMulVec_smul, polyMulVec, polyMulVec, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Derivation.leibniz, smul_eq_mul, Matrix.map_apply, PowerSeries.derivative_coe]
  ring

/-- For a solution `F` of `T F' = M F` over a `ℚ`-algebra, the higher derivatives are given by
the scaled divided iterates: `Tᵐ Fᵢ⁽ᵐ⁾ = m! ∑ⱼ (Pₘ)ᵢⱼ Fⱼ`. No hypothesis on `T` is needed; when
`T ≠ 0` this says `F⁽ᵐ⁾ / m! = (Pₘ / Tᵐ) F`. -/
theorem SolvesSystem.pow_mul_iterate_derivative (hF : SolvesSystem T M F) (m : ℕ) (i : ι) :
    (T : R⟦X⟧) ^ m * (d⁄dX)^[m] (F i) =
      m ! • ∑ j, (scaledDividedSystemIterates T M m i j : R⟦X⟧) * F j := by
  change _ = m ! • polyMulVec _ F i
  induction m generalizing i with
  | zero => simp [polyMulVec_one]
  | succ m ih =>
    -- `T (Tᵐ)' = m T' Tᵐ`.
    have hpow : (T : R⟦X⟧) * d⁄dX ((T : R⟦X⟧) ^ m) =
        (((m : R[X]) * derivative T : R[X]) : R⟦X⟧) * (T : R⟦X⟧) ^ m := by
      rcases m with _ | m
      · simp
      · rw [Derivation.leibniz_pow]
        simp only [PowerSeries.derivative_coe, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul,
          Polynomial.coe_mul, Nat.cast_succ]
        simp only [← coeToPowerSeries.ringHom_apply, map_add, map_natCast, map_one]
        ring
    -- The recursion of the iterates, applied to `F`.
    have key := congrArg (fun A ↦ polyMulVec A F i)
      (succ_nsmul_scaledDividedSystemIterates_succ T M m)
    simp only [polyMulVec_nsmul, polyMulVec_sub, polyMulVec_smul,
      ← hF.mul_derivative_polyMulVec] at key
    rw [Nat.factorial_succ, mul_comm (m + 1), mul_smul, key, smul_sub, ← mul_smul_comm,
      ← mul_smul_comm, ← map_nsmul, ← ih, Function.iterate_succ_apply', Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, mul_add]
    linear_combination -(d⁄dX)^[m] (F i) * hpow

end Iterates

end TauCeti
