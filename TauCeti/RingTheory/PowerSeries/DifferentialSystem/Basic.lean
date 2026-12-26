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
public import TauCeti.RingTheory.Derivation.LinearSystem
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Linear differential systems with polynomial coefficients

Let `R` be a commutative ring, `T ∈ R[X]` a polynomial and `M` a square matrix over `R[X]`. A
vector `F` of formal power series *solves the system* `T F' = M F`
(`TauCeti.SolvesSystem T M F`) if `T Fᵢ' = ∑ⱼ Mᵢⱼ Fⱼ` for every `i`. When `R` is a domain and
`T ≠ 0` this is the differential system `F' = G F` with the rational matrix `G = M / T`; the
polynomial form avoids rational functions and is the form in which Siegel's E- and G-functions
are assumed to satisfy a system in the Siegel–Shidlovskii and Galochkin–Chudnovsky theorems.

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
* `TauCeti.solvesSystem_iff_isSystemSolution`: the relation to `Derivation.IsSystemSolution`, which
  treats matrices of solutions in any differential ring.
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
polynomial `T` and polynomial matrix `M`: `T Fᵢ' = ∑ⱼ Mᵢⱼ Fⱼ` for every `i`. Over a domain and
for `T ≠ 0` this is the system `F' = (M / T) F`; for `T = 0` and `M = 0` every vector is a
solution. -/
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

/-- Solving a system in power series is the case of one column, the derivation `d⁄dX` and the
inclusion of polynomials in power series of `Derivation.IsSystemSolution`. -/
theorem solvesSystem_iff_isSystemSolution : SolvesSystem T M F ↔
    Derivation.IsSystemSolution d⁄dX coeToPowerSeries.ringHom T M (Matrix.replicateCol Unit F) := by
  simp [solvesSystem_def, Derivation.isSystemSolution_iff]

/-- The zero vector solves every system. -/
theorem solvesSystem_zero : SolvesSystem T M 0 :=
  solvesSystem_iff_isSystemSolution.2 (by simp)

/-- The sum of two solutions of a system is a solution. -/
theorem SolvesSystem.add (hF : SolvesSystem T M F) (hG : SolvesSystem T M G) :
    SolvesSystem T M (F + G) := by
  rw [solvesSystem_iff_isSystemSolution] at hF hG ⊢
  rw [Matrix.replicateCol_add]
  exact hF.add hG

/-- A constant multiple of a solution of a system is a solution. -/
theorem SolvesSystem.smul (c : R) (hF : SolvesSystem T M F) : SolvesSystem T M (c • F) := by
  rw [solvesSystem_iff_isSystemSolution] at hF ⊢
  convert hF.mul_map_algebraMap (Matrix.diagonal fun _ ↦ c) using 1
  ext i t : 2
  simp [Matrix.diagonal_map, Matrix.mul_diagonal, mul_comm (F i), Algebra.smul_def]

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
    SolvesSystem (P * T) (P • M) F :=
  solvesSystem_iff_isSystemSolution.2 ((solvesSystem_iff_isSystemSolution.1 hF).mul_left P)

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
  | zero => simp
  | succ m ih =>
    have h2 : (1 : Matrix ι ι R[X]) * 1 -
        ((m : R[X]) * derivative (1 - Polynomial.X : R[X])) • (1 : Matrix ι ι R[X]) =
          ((m + 1 : ℕ) : ℚ) • (1 : Matrix ι ι R[X]) := by
      rw [Nat.cast_smul_eq_nsmul]
      ext i j
      by_cases hij : i = j
      · simp [hij]
        ring
      · simp [hij]
    rw [scaledDividedSystemIterates_succ, ih, Matrix.map_derivative_one, smul_zero, zero_add,
      h2, smul_smul]
    simp [inv_mul_cancel₀ (Nat.cast_add_one_ne_zero (R := ℚ) m)]

/-- For the scalar system `y' = y`, the scaled divided iterates are `1 / m!`. -/
@[simp]
theorem scaledDividedSystemIterates_one_one (m : ℕ) :
    scaledDividedSystemIterates (1 : R[X]) (1 : Matrix ι ι R[X]) m = ((m ! : ℚ)⁻¹) • 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [scaledDividedSystemIterates_succ, ih, Matrix.map_smul _ _ (derivative_smul _),
      smul_smul, Nat.factorial_succ, mul_comm]

/-- For the system `y' = 0`, that is `T = 1` and `M = 0`, every scaled divided iterate after the
first vanishes. -/
@[simp]
theorem scaledDividedSystemIterates_one_zero_succ (m : ℕ) :
    scaledDividedSystemIterates (1 : R[X]) (0 : Matrix ι ι R[X]) (m + 1) = 0 := by
  induction m with
  | zero => simp [scaledDividedSystemIterates_succ]
  | succ m ih =>
    rw [scaledDividedSystemIterates_succ, ih]
    simp

/-! ### Higher derivatives of a solution -/

omit [DecidableEq ι] [Algebra ℚ R] in
/-- For a solution `F` of `T F' = M F`, the polynomial matrix `T A' + A M - c A` acts on `F` as
`T (A F)' - c (A F)`. -/
private theorem SolvesSystem.mulVec_smul_derivative_add_mul_sub (hF : SolvesSystem T M F)
    (A : Matrix ι ι R[X]) (c : R[X]) :
    Matrix.mulVec ((T • A.map derivative + A * M - c • A).map (↑)) F =
      (fun i ↦ (T : R⟦X⟧) * d⁄dX (Matrix.mulVec (A.map (↑)) F i)) -
        (c : R⟦X⟧) • Matrix.mulVec (A.map (↑)) F := by
  have hmul : (A * M).map ((↑) : R[X] → R⟦X⟧) = A.map (↑) * M.map (↑) :=
    Matrix.map_mul (f := coeToPowerSeries.ringHom)
  simp only [Matrix.map_sub _ coe_sub, Matrix.map_add _ coe_add, Matrix.map_smul' _ _ _ coe_mul,
    hmul, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← solvesSystem_iff_mulVec.1 hF]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, PowerSeries.derivative_coe, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For a solution `F` of `T F' = M F` over a `ℚ`-algebra, the higher derivatives are given by
the scaled divided iterates: `Tᵐ Fᵢ⁽ᵐ⁾ = m! ∑ⱼ (Pₘ)ᵢⱼ Fⱼ`. No hypothesis on `T` is needed; when
`R` is a domain and `T ≠ 0` this says `F⁽ᵐ⁾ / m! = (Pₘ / Tᵐ) F`. -/
theorem SolvesSystem.pow_mul_iterate_derivative (hF : SolvesSystem T M F) (m : ℕ) (i : ι) :
    (T : R⟦X⟧) ^ m * (d⁄dX)^[m] (F i) =
      m ! • ∑ j, (scaledDividedSystemIterates T M m i j : R⟦X⟧) * F j := by
  suffices h : (fun i ↦ (T : R⟦X⟧) ^ m * (d⁄dX)^[m] (F i)) =
      m ! • Matrix.mulVec ((scaledDividedSystemIterates T M m).map (↑)) F by
    simpa [Matrix.mulVec, dotProduct] using congrFun h i
  induction m with
  | zero => simp [Matrix.map_one _ coe_zero coe_one]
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
    have key := hF.mulVec_smul_derivative_add_mul_sub (scaledDividedSystemIterates T M m)
      ((m : R[X]) * derivative T)
    rw [← succ_nsmul_scaledDividedSystemIterates_succ, ← Nat.cast_smul_eq_nsmul R[X],
      Matrix.map_smul' _ _ _ coe_mul, Matrix.smul_mulVec] at key
    funext i
    have hi := congrFun ih i
    have hd := congrArg (fun f ↦ (T : R⟦X⟧) * d⁄dX f) hi
    have hk := congrFun key i
    simp only [Pi.smul_apply, Pi.sub_apply, Derivation.leibniz, Derivation.map_natCast,
      smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero] at hi hd hk ⊢
    rw [Function.iterate_succ_apply', Nat.factorial_succ]
    have hm : ((m : R[X]) : R⟦X⟧) = m := map_natCast coeToPowerSeries.ringHom m
    push_cast [hm] at hpow hk ⊢
    linear_combination -(m ! : R⟦X⟧) * hk + hd - m * (derivative T : R⟦X⟧) * hi -
      (d⁄dX)^[m] (F i) * hpow

end Iterates

end TauCeti
