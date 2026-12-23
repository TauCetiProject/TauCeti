/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PolynomialExtension
public import TauCeti.RingTheory.Robba.LaurentOn

/-!
# Logarithmic primitives on an annulus

On an open annulus over a complete ultrametric field `K` of characteristic zero, the differential
`dt / t` has no analytic primitive: its residue is `1`. Adjoin a formal logarithm `L` of the
coordinate, that is, a polynomial variable with `dL = dt / t`. This file shows that this single
variable removes every obstruction: on the ring `O(A)[L]` of polynomials in `L` over the ring
`O(A) = LaurentOn K I` of analytic functions, every differential has a primitive, unique up to a
constant of `K`. An analytic differential `w dt` has the primitives `f + Res(w dt) L` with `f`
analytic, so the functions with analytic differential are exactly the `f + a L` with `a ∈ K`.

The logarithm here is a formal symbol, and no branch of the logarithm is chosen; no hypothesis on
the radii of the annulus or on the value group of `K` is needed, only that the set `I` of radii is
open.

The derivation commutes with restriction to a smaller annulus and with isometric extension of the
coefficients. For a change of coordinate `φ` on Laurent series, the logarithm is sent to a chosen
`Λ` which is a logarithm of `φ(t)`, in the sense that `φ(t) dΛ = dφ(t)`; every such choice gives a
chain rule. For `t ↦ c t` one can take `Λ = L + δ` with `δ` any constant, to be thought of as a
logarithm of `c`.

## Main definitions

* `TauCeti.LaurentOn.derivativeAdjoinLog`: the derivation of `(LaurentOn R I)[X]` extending
  `d / dt`, with `X ↦ t⁻¹`.

## Main results

* `TauCeti.LaurentOn.derivativeAdjoinLog_map_restrict`,
  `TauCeti.LaurentOn.derivativeAdjoinLog_map_map`: compatibility with restriction and with
  extension of coefficients.
* `TauCeti.LaurentOn.derivativeAdjoinLog_eval₂`: the chain rule for a change of coordinate.
* `TauCeti.LaurentOn.derivativeAdjoinLog_eq_zero_iff`: the kernel is `K`.
* `TauCeti.LaurentOn.derivativeAdjoinLog_surjective`,
  `TauCeti.LaurentOn.existsUnique_derivativeAdjoinLog_eq`: every element has a primitive, unique
  once its constant term is fixed.
* `TauCeti.LaurentOn.derivativeAdjoinLog_eq_C_iff`: the primitives of an analytic differential.

## References

* H. Furusho, *p-adic multiple zeta values I*, Invent. Math. 155 (2004), §2.1.
* A. Besser and R. de Jeu, *The syntomic regulator for K₄ of curves*, Pacific J. Math. 260
  (2012), §7.
* A. Besser, *p-adic heights and Vologodsky integration*, arXiv:1711.06957, Definition 3.1.
-/

public section

open Polynomial

namespace TauCeti

namespace LaurentOn

open IsConvolutionRing (monomial)

section Ring

variable {R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  {I J : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] [Fact (J ∩ Set.Ioi 0).Nonempty]

variable (R I) in
/-- **The derivation `d / dt` on polynomials in a logarithm** `L` of the coordinate `t`, with
coefficients the Laurent series converging on `I`: it extends `d / dt` on Laurent series, and
sends the variable `L = X` to `t⁻¹`. -/
noncomputable def derivativeAdjoinLog : Derivation R (LaurentOn R I)[X] (LaurentOn R I)[X] :=
  (derivative R I).extendPolynomial (C (monomial (-1) 1))

/-- On Laurent series `derivativeAdjoinLog` is `d / dt`. -/
@[simp]
theorem derivativeAdjoinLog_C (f : LaurentOn R I) :
    derivativeAdjoinLog R I (C f) = C (derivative R I f) := by
  simp [derivativeAdjoinLog]

/-- **`dL = dt / t`.** -/
@[simp]
theorem derivativeAdjoinLog_X : derivativeAdjoinLog R I X = C (monomial (-1) 1) := by
  simp [derivativeAdjoinLog]

/-- `d(Lⁿ) = n Lⁿ⁻¹ dt / t`. -/
theorem derivativeAdjoinLog_X_pow (n : ℕ) :
    derivativeAdjoinLog R I (X ^ n) =
      (n : (LaurentOn R I)[X]) * X ^ (n - 1) * C (monomial (-1) 1) := by
  simp [Derivation.leibniz_pow, mul_assoc]

/-- The coefficient of `Lᵏ` in the derivative of `F` is `Fₖ' + (k + 1) Fₖ₊₁ t⁻¹`. -/
@[simp]
theorem coeff_derivativeAdjoinLog (F : (LaurentOn R I)[X]) (k : ℕ) :
    (derivativeAdjoinLog R I F).coeff k =
      derivative R I (F.coeff k) +
        ((k : LaurentOn R I) + 1) * F.coeff (k + 1) * monomial (-1) 1 := by
  simp [derivativeAdjoinLog]

/-- **Uniqueness**: a derivation of `(LaurentOn R I)[X]` extending `d / dt` and sending the
logarithm `X` to `t⁻¹` is `derivativeAdjoinLog`. -/
theorem eq_derivativeAdjoinLog {E : Derivation R (LaurentOn R I)[X] (LaurentOn R I)[X]}
    (hC : ∀ f, E (C f) = C (derivative R I f)) (hX : E X = C (monomial (-1) 1)) :
    E = derivativeAdjoinLog R I :=
  Derivation.eq_extendPolynomial hC hX

/-- `derivativeAdjoinLog` commutes with restriction to a smaller set of radii. -/
theorem derivativeAdjoinLog_map_restrict (h : J ⊆ I) (F : (LaurentOn R I)[X]) :
    derivativeAdjoinLog R J (F.map (restrict (R := R) h : LaurentOn R I →+* LaurentOn R J)) =
      (derivativeAdjoinLog R I F).map (restrict (R := R) h : LaurentOn R I →+* LaurentOn R J) := by
  simpa [derivativeAdjoinLog] using Derivation.extendPolynomial_map (D := derivative R I)
    (v := C (monomial (-1) 1)) (E := derivative R J)
    (φ := (restrict (R := R) h : LaurentOn R I →+* LaurentOn R J))
    (fun f ↦ (restrict_derivative h f).symm) F

/-- `derivativeAdjoinLog` commutes with isometric extension of coefficients. -/
theorem derivativeAdjoinLog_map_map {σ : R →+* S} (hσ : Isometry σ) (F : (LaurentOn R I)[X]) :
    derivativeAdjoinLog S I (F.map (map σ hσ)) = (derivativeAdjoinLog R I F).map (map σ hσ) := by
  simpa [derivativeAdjoinLog] using Derivation.extendPolynomial_map (D := derivative R I)
    (v := C (monomial (-1) 1)) (E := derivative S I) (φ := map σ hσ)
    (fun f ↦ (map_derivative hσ f).symm) F

/-- **The chain rule for polynomials in the logarithm.** Let `φ` be a change of coordinate on
Laurent series, satisfying the chain rule `(φ f)' = φ (f') (φ t)'`, and let `Λ` be a logarithm of
`φ t`, that is `φ(t) dΛ = dφ(t)`. Then the substitution `f ↦ φ f`, `L ↦ Λ` satisfies the chain
rule as well. -/
theorem derivativeAdjoinLog_eval₂ {φ : LaurentOn R I →+* LaurentOn S J}
    (hφ : ∀ f, derivative S J (φ f) = φ (derivative R I f) * derivative S J (φ (monomial 1 1)))
    {Λ : (LaurentOn S J)[X]}
    (hΛ : C (φ (monomial 1 1)) * derivativeAdjoinLog S J Λ = C (derivative S J (φ (monomial 1 1))))
    (F : (LaurentOn R I)[X]) :
    derivativeAdjoinLog S J (F.eval₂ (C.comp φ) Λ) =
      (derivativeAdjoinLog R I F).eval₂ (C.comp φ) Λ * C (derivative S J (φ (monomial 1 1))) := by
  refine Derivation.apply_eval₂_eq_mul (fun f ↦ by simp [hφ f]) ?_ F
  -- Multiply `hΛ` by `φ(t⁻¹)`, the inverse of `φ(t)`.
  have hinv : φ (monomial (-1) 1) * φ (monomial 1 1) = 1 := by simp [← map_mul]
  rw [eval₂_C, RingHom.comp_apply, ← hΛ, ← mul_assoc, ← C_mul, hinv, C_1, one_mul]

end Ring

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {I J : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] [Fact (J ∩ Set.Ioi 0).Nonempty]

/-- **The change of coordinate `t ↦ c t`** on polynomials in the logarithm, sending `L` to `L + δ`
for a chosen constant `δ`, satisfies the chain rule `d(F(c t)) = F'(c t) c dt`. -/
theorem derivativeAdjoinLog_eval₂_rescale (c : Kˣ) (δ : K) (h : ∀ ρ ∈ J, ‖(c : K)‖ * ρ ∈ I)
    (F : (LaurentOn K I)[X]) :
    derivativeAdjoinLog K J (F.eval₂ (C.comp (rescale c h : LaurentOn K I →+* LaurentOn K J))
        (X + C (algebraMap K _ δ))) =
      (c : K) • (derivativeAdjoinLog K I F).eval₂
        (C.comp (rescale c h : LaurentOn K I →+* LaurentOn K J)) (X + C (algebraMap K _ δ)) := by
  have ht : derivative K J (rescale c h (monomial 1 1)) = algebraMap K _ (c : K) := by
    rw [rescale_monomial, IsConvolutionRing.derivative_monomial]
    simp
  have key := derivativeAdjoinLog_eval₂ (φ := (rescale c h : LaurentOn K I →+* LaurentOn K J))
    (Λ := X + C (algebraMap K _ δ)) (fun f ↦ ?_) ?_ F
  · rw [key, RingHom.coe_coe, ht, Algebra.smul_def, Polynomial.algebraMap_apply, mul_comm]
  · rw [RingHom.coe_coe, ht, derivative_rescale, mul_comm]
    exact Algebra.smul_def (c : K) (rescale c h (derivative K I f))
  · rw [RingHom.coe_coe, ht, map_add, derivativeAdjoinLog_X, derivativeAdjoinLog_C,
      Derivation.map_algebraMap, C_0, add_zero, ← C_mul, rescale_monomial]
    simp

/-! ### Primitives -/

variable [CharZero K]

/-- The constants are the only Laurent series with derivative zero. -/
private theorem mem_range_algebraMap_of_derivative_eq_zero (f : LaurentOn K I)
    (hf : derivative K I f = 0) : f ∈ (algebraMap K (LaurentOn K I)).range :=
  ⟨_, ((IsConvolutionRing.derivative_eq_zero_iff _).1 hf).symm⟩

/-- The differential `dt / t` has no Laurent primitive, since its residue is `1`. -/
private theorem derivative_ne_monomial_neg_one (f : LaurentOn K I) :
    derivative K I f ≠ monomial (-1) 1 := fun h ↦ by
  simpa using congrArg (residue K I) h

/-- **The constants of the logarithmic ring**: over a complete ultrametric field of characteristic
zero, the polynomials in the logarithm with derivative zero are the constants of `K`. -/
theorem derivativeAdjoinLog_eq_zero_iff {F : (LaurentOn K I)[X]} :
    derivativeAdjoinLog K I F = 0 ↔ ∃ c : K, F = algebraMap K _ c :=
  Derivation.extendPolynomial_C_eq_zero_iff mem_range_algebraMap_of_derivative_eq_zero
    derivative_ne_monomial_neg_one

/-- Two polynomials in the logarithm have the same derivative exactly when they differ by a
constant of `K`. -/
theorem derivativeAdjoinLog_eq_derivativeAdjoinLog_iff {F G : (LaurentOn K I)[X]} :
    derivativeAdjoinLog K I F = derivativeAdjoinLog K I G ↔ ∃ c : K, F = G + algebraMap K _ c := by
  rw [← sub_eq_zero, ← map_sub, derivativeAdjoinLog_eq_zero_iff]
  simp only [sub_eq_iff_eq_add']

/-- **The primitives of an analytic differential.** The polynomials in the logarithm `L` with
derivative the Laurent series `w` are the `f + Res(w dt) L`, for `f` a Laurent series with
`f' = w - Res(w dt) t⁻¹`. In particular their logarithmic coefficient is the residue. -/
theorem derivativeAdjoinLog_eq_C_iff {F : (LaurentOn K I)[X]} {w : LaurentOn K I} :
    derivativeAdjoinLog K I F = C w ↔
      ∃ f, derivative K I f = w - residue K I w • monomial (-1) 1 ∧
        F = C f + residue K I w • X := by
  constructor
  · intro h
    have hdeg : F.natDegree ≤ 1 :=
      Derivation.natDegree_le_of_degree_extendPolynomial_C_lt
        mem_range_algebraMap_of_derivative_eq_zero derivative_ne_monomial_neg_one
        (h ▸ degree_C_le.trans_lt (by simp))
    -- The coefficient of `L` has derivative zero, so it is a constant `a`.
    have h₁ := congrArg (fun P ↦ P.coeff 1) h
    simp only [coeff_derivativeAdjoinLog, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg),
      coeff_C_succ, mul_zero, zero_mul, add_zero] at h₁
    obtain ⟨a, ha⟩ := mem_range_algebraMap_of_derivative_eq_zero _ h₁
    have h₀ := congrArg (fun P ↦ P.coeff 0) h
    simp only [coeff_derivativeAdjoinLog, coeff_C_zero, Nat.cast_zero, zero_add, one_mul, ← ha,
      ← Algebra.smul_def] at h₀
    -- Taking residues identifies `a`.
    obtain rfl : a = residue K I w := by
      simpa using congrArg (residue K I) h₀
    refine ⟨F.coeff 0, eq_sub_of_add_eq h₀, ?_⟩
    rw [eq_X_add_C_of_natDegree_le_one hdeg, ← ha, add_comm]
    simp [Algebra.smul_def, Polynomial.algebraMap_apply]
  · rintro ⟨f, hf, rfl⟩
    rw [map_add, Derivation.map_smul, derivativeAdjoinLog_C, derivativeAdjoinLog_X, hf,
      smul_C, ← C_add, sub_add_cancel]

/-- **Every logarithmic differential on an annulus has a logarithmic primitive**: on an open set of
radii over a complete ultrametric field of characteristic zero, `d / dt` is surjective on
polynomials in the logarithm. -/
theorem derivativeAdjoinLog_surjective (hI : IsOpen I) :
    Function.Surjective (derivativeAdjoinLog K I) :=
  Derivation.extendPolynomial_C_surjective fun f ↦
    ⟨residue K I f, exists_eq_residue_smul_add_derivative hI f⟩

/-- **Every analytic differential on an annulus has a primitive with one logarithmic term**: on an
open set of radii, `w dt` is the differential of `f + Res(w dt) L` for some Laurent series `f`. -/
theorem exists_derivativeAdjoinLog_C_add_smul_X_eq (hI : IsOpen I) (w : LaurentOn K I) :
    ∃ f, derivativeAdjoinLog K I (C f + residue K I w • X) = C w := by
  obtain ⟨F, hF⟩ := derivativeAdjoinLog_surjective hI (C w)
  obtain ⟨f, -, rfl⟩ := derivativeAdjoinLog_eq_C_iff.1 hF
  exact ⟨f, hF⟩

/-- **Existence and uniqueness of logarithmic primitives**: on an open set of radii, every
polynomial in the logarithm has exactly one primitive whose constant term, the coefficient of
`L⁰ t⁰`, is a prescribed `c`. -/
theorem existsUnique_derivativeAdjoinLog_eq (hI : IsOpen I) (F : (LaurentOn K I)[X]) (c : K) :
    ∃! G : (LaurentOn K I)[X], derivativeAdjoinLog K I G = F ∧ (G.coeff 0 : ℤ → K) 0 = c := by
  obtain ⟨G, rfl⟩ := derivativeAdjoinLog_surjective hI F
  refine ⟨G + algebraMap K _ (c - (G.coeff 0 : ℤ → K) 0),
    ⟨derivativeAdjoinLog_eq_derivativeAdjoinLog_iff.2 ⟨_, rfl⟩, ?_⟩, ?_⟩
  · simp [Polynomial.algebraMap_apply]
  · rintro G' ⟨hG', rfl⟩
    obtain ⟨a, rfl⟩ := derivativeAdjoinLog_eq_derivativeAdjoinLog_iff.1 hG'
    simp [Polynomial.algebraMap_apply]

end Field

end LaurentOn

end TauCeti
