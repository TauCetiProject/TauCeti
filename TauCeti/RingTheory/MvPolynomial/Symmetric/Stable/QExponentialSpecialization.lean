/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PrincipalSpecialization
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import TauCeti.RingTheory.PowerSeries.QInteger

/-!
# The q-exponential specialization

Over every commutative ring `R`, the **q-exponential specialization** is the algebra homomorphism
`ex_q : Λ_R →ₐ[R] R⟦q⟧⟦t⟧` given on a symmetric function `f` of degree `n` by
`ex_q(f) = (1 - q)ⁿ ps_q(f) tⁿ`, where `ps_q(f) = f(1, q, q², …)` is the stable principal
specialization `TauCeti.SymmetricFunction.stablePrincipalSpecialization`. In other words, it
substitutes `(1 - q) qⁱ t` for the variable `xᵢ`.

The factor `(1 - q)ⁿ` turns the denominators `∏_(i=1)^n (1 - q^i)` of `ps_q` into `q`-factorials.
With `[m]_q = 1 + q + ⋯ + q^(m-1)` and `[n]_q! = [1]_q ⋯ [n]_q`, the values are

* `ex_q(h_n) · [n]_q! = tⁿ`,
* `ex_q(e_n) · [n]_q! = q^(n(n-1)/2) tⁿ`, where `n(n-1)/2` is written `n.choose 2`,
* `ex_q(p_n) · [n]_q = (1 - q)^(n-1) tⁿ` for `n ≥ 1`, so that `ex_q(p_1) = t`,
* `ex_q(s_λ) · ∏_(u ∈ λ) [h(u)]_q = q^(n(λ)) t^|λ|` for every Young diagram `λ`, where `h(u)` is
  the hook length of the cell `u` and `n(λ) = ∑_((i, j) ∈ λ) i`.

They are `q`-analogues of the values of the exponential specialization
`TauCeti.SymmetricFunction.exponentialSpecialization`, which needs a `ℚ`-algebra: here no
denominators have to be inverted in `R`, because each `[n]_q!` is already a unit of `R⟦q⟧`
(`TauCeti.isUnit_qFactorial_X`). For the same reason the values on the `h_n`, which generate `Λ_R`,
characterize `ex_q`.

In Lean both variables are `PowerSeries.X`: `q` is the variable of the coefficient ring `R⟦q⟧`,
embedded in `R⟦q⟧⟦t⟧` by `PowerSeries.C`, and `t` is the outer variable.

## Main definitions

* `TauCeti.SymmetricFunction.qExponentialSpecialization R`: the q-exponential specialization
  `ex_q : Λ_R →ₐ[R] R⟦q⟧⟦t⟧`.

## Main results

* `TauCeti.SymmetricFunction.qExponentialSpecialization_of`,
  `TauCeti.SymmetricFunction.coeff_qExponentialSpecialization`:
  `ex_q(f) = (1 - q)ⁿ ps_q(f) tⁿ` for `f` of degree `n`, and the coefficients of `ex_q(x)` for
  every symmetric function `x`.
* `TauCeti.SymmetricFunction.qExponentialSpecialization_of_stableHsymm_mul_qFactorial`,
  `TauCeti.SymmetricFunction.qExponentialSpecialization_of_stableEsymm_mul_qFactorial`,
  `TauCeti.SymmetricFunction.qExponentialSpecialization_of_stablePsum_mul_qInteger`,
  `TauCeti.SymmetricFunction.qExponentialSpecialization_of_stableSchur_mul_prod_qInteger`: the
  values on `h_n`, `e_n`, `p_n` and `s_λ`.
* `TauCeti.SymmetricFunction.eq_qExponentialSpecialization_iff`: `ex_q` is the unique algebra
  homomorphism with `φ(h_n) · [n]_q! = tⁿ` for every `n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.8: the definition of `ex_q` by its
  values on the `h_n`, the substitution `xᵢ = (1 - q) qⁱ t` in equation (7.28), and the relation to
  the principal specialization in equation (7.29); Corollary 7.21.3 for the principal
  specialization of `s_λ`.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/SymmetricFunction/Specialization/QExponential.lean`: the statements
  `EnumerativeCombinatorics.coeff_geomSubst`,
  `EnumerativeCombinatorics.qExpSpecialization_eq_principalSpecialization_of_mem` and
  `EnumerativeCombinatorics.qExpSpecialization_hsymmFun` over `ℚ`, and the derivation of the
  last from the one before it.
-/

public section

namespace TauCeti

namespace SymmetricFunction

open scoped PowerSeries

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- **The q-exponential specialization** `ex_q : Λ_R →ₐ[R] R⟦q⟧⟦t⟧`, the algebra homomorphism with
`ex_q(f) = (1 - q)ⁿ ps_q(f) tⁿ` for every symmetric function `f` of degree `n`
(`TauCeti.SymmetricFunction.qExponentialSpecialization_of`). It is prescribed by this formula on the
elementary symmetric functions, which generate `Λ_R` freely. -/
noncomputable def qExponentialSpecialization : SymmetricFunction R →ₐ[R] R⟦X⟧⟦X⟧ :=
  liftEsymm R fun r => PowerSeries.C ((1 - PowerSeries.X) ^ (r + 1) *
    stablePrincipalSpecialization R (DirectSum.of _ (r + 1) (stableEsymm R (r + 1)))) *
      PowerSeries.X ^ (r + 1)

/-- **The q-exponential specialization of a homogeneous symmetric function**: `f` of degree `n`
goes to `(1 - q)ⁿ ps_q(f) tⁿ`. -/
theorem qExponentialSpecialization_of (f : stableSymmetricSubmodule R n) :
    qExponentialSpecialization R (DirectSum.of _ n f) =
      PowerSeries.C ((1 - PowerSeries.X) ^ n *
        stablePrincipalSpecialization R (DirectSum.of _ n f)) * PowerSeries.X ^ n := by
  -- `ex_q` scales the constant series `ps_q` by the powers of `(1 - q) t`.
  let constHom : R⟦X⟧ →ₐ[R] R⟦X⟧⟦X⟧ :=
    { PowerSeries.C with commutes' _ := PowerSeries.algebraMap_apply.symm }
  -- `constHom` is `PowerSeries.C` by definition. The algebra map from `R⟦q⟧` is not used here:
  -- instance search finds for it Mathlib's coefficientwise map, which sends `q` to `t`.
  have hconst (a : R⟦X⟧) : constHom a = PowerSeries.C a := rfl
  have h := apply_eq_pow_mul_apply_of_stableEsymm (φ := qExponentialSpecialization R)
    (ψ := constHom.comp (stablePrincipalSpecialization R))
    (c := PowerSeries.C (1 - PowerSeries.X) * PowerSeries.X)
    (by
      intros
      simp only [qExponentialSpecialization, liftEsymm_apply_of_stableEsymm, AlgHom.comp_apply,
        hconst, map_mul, map_pow]
      ring) f
  simp only [h, AlgHom.comp_apply, hconst, map_mul, map_pow]
  ring

/-- **The coefficients of the q-exponential specialization**: the coefficient of `tⁿ` in `ex_q(x)`
is `(1 - q)ⁿ ps_q(xₙ)`, where `xₙ` is the homogeneous component of `x` of degree `n`. -/
@[simp]
theorem coeff_qExponentialSpecialization (n : ℕ) (x : SymmetricFunction R) :
    PowerSeries.coeff n (qExponentialSpecialization R x) =
      (1 - PowerSeries.X) ^ n * stablePrincipalSpecialization R (DirectSum.of _ n (x n)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [qExponentialSpecialization_of, PowerSeries.coeff_C_mul_X_pow]
    obtain rfl | h := eq_or_ne n m
    · rw [ite_eq_left rfl, DirectSum.of_eq_same]
    · rw [ite_eq_right h, DirectSum.of_eq_of_ne _ _ _ h, map_zero, map_zero, mul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, DirectSum.add_apply, mul_add]

/-- A value of `ps_q` whose denominator is `(1 - q)ⁿ a` gives a value of `ex_q` with
denominator `a`. -/
private theorem qExponentialSpecialization_of_mul_C {f : stableSymmetricSubmodule R n} {a b : R⟦X⟧}
    (h : stablePrincipalSpecialization R (DirectSum.of _ n f) * ((1 - PowerSeries.X) ^ n * a) = b) :
    qExponentialSpecialization R (DirectSum.of _ n f) * PowerSeries.C a =
      PowerSeries.C b * PowerSeries.X ^ n := by
  rw [qExponentialSpecialization_of, ← h]
  simp only [map_mul]
  ring

/-- **The q-exponential specialization of a complete homogeneous symmetric function**:
`ex_q(h_n) · [n]_q! = tⁿ`. -/
theorem qExponentialSpecialization_of_stableHsymm_mul_qFactorial (n : ℕ) :
    qExponentialSpecialization R (DirectSum.of _ n (stableHsymm R n)) *
      PowerSeries.C (qFactorial PowerSeries.X n) = PowerSeries.X ^ n := by
  rw [qExponentialSpecialization_of_mul_C (b := 1), map_one, one_mul]
  rw [one_sub_pow_mul_qFactorial, qPochhammer_self,
    stablePrincipalSpecialization_of_stableHsymm_mul_prod]

/-- **The q-exponential specialization of an elementary symmetric function**:
`ex_q(e_n) · [n]_q! = q^(n(n-1)/2) tⁿ`, with `n(n-1)/2 = n.choose 2`. -/
theorem qExponentialSpecialization_of_stableEsymm_mul_qFactorial (n : ℕ) :
    qExponentialSpecialization R (DirectSum.of _ n (stableEsymm R n)) *
      PowerSeries.C (qFactorial PowerSeries.X n) =
        PowerSeries.C (PowerSeries.X ^ n.choose 2) * PowerSeries.X ^ n :=
  qExponentialSpecialization_of_mul_C <| by
    rw [one_sub_pow_mul_qFactorial, qPochhammer_self,
      stablePrincipalSpecialization_of_stableEsymm_mul_prod]

/-- **The q-exponential specialization of a power sum**: `ex_q(p_n) · [n]_q = (1 - q)^(n-1) tⁿ` for
`n ≥ 1`. -/
theorem qExponentialSpecialization_of_stablePsum_mul_qInteger (hn : n ≠ 0) :
    qExponentialSpecialization R (DirectSum.of _ n (stablePsum R hn)) *
      PowerSeries.C (QCrys.qInteger PowerSeries.X n) =
        PowerSeries.C ((1 - PowerSeries.X) ^ (n - 1)) * PowerSeries.X ^ n :=
  qExponentialSpecialization_of_mul_C <| by
    rw [← pow_sub_one_mul hn, mul_assoc, QCrys.qInteger_eq_sum, mul_neg_geom_sum, mul_left_comm,
      stablePrincipalSpecialization_of_stablePsum_mul, mul_one]

/-- **The q-exponential specialization of `p_1`** is the variable: `ex_q(p_1) = t`. -/
@[simp]
theorem qExponentialSpecialization_of_stablePsum_one :
    qExponentialSpecialization R (DirectSum.of _ 1 (stablePsum R one_ne_zero)) =
      PowerSeries.X := by
  simpa [QCrys.qInteger_eq_sum] using
    qExponentialSpecialization_of_stablePsum_mul_qInteger (R := R) one_ne_zero

/-- **The q-exponential specialization of a Schur function**: for a Young diagram `λ`,
`ex_q(s_λ) · ∏_(u ∈ λ) [h(u)]_q = q^(n(λ)) t^|λ|`, where `h(u)` is the hook length of the cell `u`
and `n(λ) = ∑_((i, j) ∈ λ) i`. -/
theorem qExponentialSpecialization_of_stableSchur_mul_prod_qInteger (μ : YoungDiagram) :
    qExponentialSpecialization R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) *
      PowerSeries.C (∏ c ∈ μ.cells, QCrys.qInteger PowerSeries.X (μ.hookLength c)) =
        PowerSeries.C (PowerSeries.X ^ (∑ c ∈ μ.cells, c.1)) * PowerSeries.X ^ μ.card :=
  qExponentialSpecialization_of_mul_C <| by
    -- One factor `1 - q` for each cell: `(1 - q) [h(u)]_q = 1 - q^(h(u))`.
    rw [← stablePrincipalSpecialization_of_stableSchur_mul_prod, Finset.pow_card_mul_prod]
    simp only [QCrys.qInteger_eq_sum, mul_neg_geom_sum]

/-- **`ex_q` is determined by its values on the `h_n`**: an algebra homomorphism `φ` from the
symmetric functions to `R⟦q⟧⟦t⟧` is the q-exponential specialization exactly when
`φ(h_n) · [n]_q! = tⁿ` for every `n`. -/
theorem eq_qExponentialSpecialization_iff (φ : SymmetricFunction R →ₐ[R] R⟦X⟧⟦X⟧) :
    φ = qExponentialSpecialization R ↔ ∀ n, φ (DirectSum.of _ n (stableHsymm R n)) *
      PowerSeries.C (qFactorial PowerSeries.X n) = PowerSeries.X ^ n := by
  refine ⟨fun h n => h ▸ qExponentialSpecialization_of_stableHsymm_mul_qFactorial n, fun h =>
    algHom_ext_of_stableHsymm fun n => ?_⟩
  exact ((isUnit_qFactorial_X (n + 1)).map PowerSeries.C).mul_right_cancel <|
    (h (n + 1)).trans (qExponentialSpecialization_of_stableHsymm_mul_qFactorial (n + 1)).symm

end SymmetricFunction

end TauCeti
