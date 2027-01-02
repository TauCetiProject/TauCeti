/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Degree.LinearCoeffs
public import TauCeti.RingTheory.Derivation.MapCoeffs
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

The logarithm here is a formal symbol, and no branch of the logarithm is chosen; nothing is assumed
about the value group of `K`. The set `I` of radii must contain a positive radius, so that the
Laurent series converging on `I` form a ring, and it must also be open for primitives to exist.
Their uniqueness, and the description of the primitives of an analytic differential, hold on any
such `I` and over any complete ultrametric normed commutative ring without additive torsion, for
instance `ℤ_p`.

The derivation is the extension `Derivation.implicitDeriv` of `d / dt` to polynomials, and its
kernel and the existence of primitives are instances of the general results on such extensions. The
formal counterpart, over the Laurent series `R⸨X⸩`, is `TauCeti.logLaurentDerivation`.

The derivation commutes with restriction to a smaller annulus and with isometric extension of the
coefficients. For a change of coordinate `φ` on Laurent series, the logarithm is sent to a chosen
`Λ` which is a logarithm of `φ(t)`, in the sense that `φ(t) dΛ = dφ(t)`; every such choice gives a
chain rule. For `t ↦ c t` one can take `Λ = L + δ` with `δ` any constant, to be thought of as a
logarithm of `c`.

The degree-one embedding `TauCeti.LaurentOn.logToPolynomial` follows the formal model
`TauCeti.logLaurentToPolynomial` in `TauCeti.RingTheory.LaurentSeries.LogarithmicPolynomial`.
Both use `LinearMap.toLinearPolynomial` and its coefficient and range lemmas.

## Main definitions

* `TauCeti.LaurentOn.logLaurentDerivative`: the differential of a pair `(f, a)`.
* `TauCeti.LaurentOn.logToPolynomial`: the polynomial `f + a L` representing a pair.
* `TauCeti.LaurentOn.logPullback`: substitution on pairs with a chosen image of `L`.
* `TauCeti.LaurentOn.derivativeAdjoinLog`: the derivation of `(LaurentOn R I)[X]` extending
  `d / dt`, with `X ↦ t⁻¹`.

## Main results

* `TauCeti.LaurentOn.residue_logLaurentDerivative`: the residue of `d(f + a L)` is `a`.
* `TauCeti.LaurentOn.logLaurentDerivative_eq_zero_iff`: without additive torsion, only
  constants have zero differential.
* `TauCeti.LaurentOn.mem_range_logToPolynomial_iff`: without additive torsion, the image of
  the pair embedding consists exactly of the polynomials with analytic differential.
* `TauCeti.LaurentOn.logLaurentDerivative_surjective`: on an open annulus in characteristic
  zero, every analytic differential has a primitive of the form `f + a L`.
* `TauCeti.LaurentOn.logLaurentDerivative_logPullback`: the chain rule extends to pairs when
  the chosen logarithm has differential equal to the pullback of `dt / t`.
* `TauCeti.LaurentOn.logLaurentDerivative_rescale`, `TauCeti.LaurentOn.logLaurentDerivative_invert`:
  the chain rules for `t ↦ c t` and `t ↦ t⁻¹`.
* `TauCeti.LaurentOn.derivativeAdjoinLog_map_restrict`,
  `TauCeti.LaurentOn.derivativeAdjoinLog_map_map`: compatibility with restriction and with
  extension of coefficients.
* `TauCeti.LaurentOn.derivativeAdjoinLog_eval₂`: the chain rule for a change of coordinate.
* `TauCeti.LaurentOn.derivativeAdjoinLog_eq_zero_iff`: the kernel is the ring of constants.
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
  (derivative R I).implicitDeriv (C (monomial (-1) 1))

/-- `derivativeAdjoinLog` is the extension of `d / dt` to polynomials with `X ↦ t⁻¹`, so the general
results on `Derivation.implicitDeriv` apply to it. -/
theorem derivativeAdjoinLog_eq_implicitDeriv :
    derivativeAdjoinLog R I = (derivative R I).implicitDeriv (C (monomial (-1) 1)) :=
  (rfl)

/-- On Laurent series `derivativeAdjoinLog` is `d / dt`. -/
@[simp]
theorem derivativeAdjoinLog_C (f : LaurentOn R I) :
    derivativeAdjoinLog R I (C f) = C (derivative R I f) := by
  simp [derivativeAdjoinLog]

/-- **`dL = dt / t`.** -/
@[simp]
theorem derivativeAdjoinLog_X : derivativeAdjoinLog R I X = C (monomial (-1) 1) := by
  simp [derivativeAdjoinLog]

/-- The coefficient of `Lᵏ` in the derivative of `F` is `Fₖ' + (k + 1) Fₖ₊₁ t⁻¹`. -/
@[simp]
theorem coeff_derivativeAdjoinLog (F : (LaurentOn R I)[X]) (k : ℕ) :
    (derivativeAdjoinLog R I F).coeff k =
      derivative R I (F.coeff k) +
        ((k : LaurentOn R I) + 1) * F.coeff (k + 1) * monomial (-1) 1 := by
  rw [derivativeAdjoinLog_eq_implicitDeriv, Derivation.coeff_implicitDeriv]
  ring

/-- `derivativeAdjoinLog` commutes with restriction to a smaller set of radii. -/
theorem derivativeAdjoinLog_map_restrict (h : J ⊆ I) (F : (LaurentOn R I)[X]) :
    derivativeAdjoinLog R J (F.map (restrict (R := R) h : LaurentOn R I →+* LaurentOn R J)) =
      (derivativeAdjoinLog R I F).map (restrict (R := R) h : LaurentOn R I →+* LaurentOn R J) := by
  simpa [derivativeAdjoinLog] using Derivation.implicitDeriv_map (D := derivative R I)
    (v := C (monomial (-1) 1)) (E := derivative R J)
    (φ := (restrict (R := R) h : LaurentOn R I →+* LaurentOn R J))
    (fun f ↦ (restrict_derivative h f).symm) F

/-- `derivativeAdjoinLog` commutes with isometric extension of coefficients. -/
theorem derivativeAdjoinLog_map_map {σ : R →+* S} (hσ : Isometry σ) (F : (LaurentOn R I)[X]) :
    derivativeAdjoinLog S I (F.map (map σ hσ)) = (derivativeAdjoinLog R I F).map (map σ hσ) := by
  simpa [derivativeAdjoinLog] using Derivation.implicitDeriv_map (D := derivative R I)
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

/-! ### The constants and the primitives of an analytic differential -/

section TorsionFree

variable [IsAddTorsionFree R]

/-- **The residue obstruction.** If `b' = 0` and `f' + b t⁻¹ = 0`, then `b = 0`: the series `b` is a
constant `c`, and `-c dt / t` is exact only for `c = 0`. -/
private theorem eq_zero_of_derivative_add_mul_monomial_neg_one (f b : LaurentOn R I)
    (hb : derivative R I b = 0) (h : derivative R I f + b * monomial (-1) 1 = 0) : b = 0 := by
  rw [(IsConvolutionRing.derivative_eq_zero_iff _).1 hb] at h ⊢
  by_contra hc
  exact derivative_ne_monomial_neg_one (neg_ne_zero.2 (ne_zero_of_map hc)) f
    (by simpa using eq_neg_of_add_eq_zero_left h)

/-- Two polynomials in the logarithm have the same derivative exactly when they differ by a
constant of `R`. -/
theorem derivativeAdjoinLog_eq_derivativeAdjoinLog_iff {F G : (LaurentOn R I)[X]} :
    derivativeAdjoinLog R I F = derivativeAdjoinLog R I G ↔ ∃ c : R, F = G + algebraMap R _ c := by
  rw [derivativeAdjoinLog_eq_implicitDeriv, Derivation.implicitDeriv_eq_implicitDeriv_iff
    eq_zero_of_derivative_add_mul_monomial_neg_one]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(b : ℤ → R) 0, by
      rw [Polynomial.algebraMap_apply, ← (IsConvolutionRing.derivative_eq_zero_iff _).1 hb]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨algebraMap R _ c, by simp, by rw [Polynomial.algebraMap_apply]⟩

/-- **The constants of the logarithmic ring**: over a complete ultrametric ring `R` without
additive torsion, the polynomials in the logarithm with derivative zero are the constants of
`R`. -/
theorem derivativeAdjoinLog_eq_zero_iff {F : (LaurentOn R I)[X]} :
    derivativeAdjoinLog R I F = 0 ↔ ∃ c : R, F = algebraMap R _ c := by
  simpa using derivativeAdjoinLog_eq_derivativeAdjoinLog_iff (F := F) (G := 0)

/-- **The primitives of an analytic differential.** The polynomials in the logarithm `L` with
derivative the Laurent series `w` are the `f + Res(w dt) L`, for `f` a Laurent series with
`f' = w - Res(w dt) t⁻¹`. In particular their logarithmic coefficient is the residue. -/
theorem derivativeAdjoinLog_eq_C_iff {F : (LaurentOn R I)[X]} {w : LaurentOn R I} :
    derivativeAdjoinLog R I F = C w ↔
      ∃ f, derivative R I f = w - residue R I w • monomial (-1) 1 ∧
        F = C f + residue R I w • X := by
  constructor
  · rw [derivativeAdjoinLog_eq_implicitDeriv, Derivation.implicitDeriv_eq_C_iff
      eq_zero_of_derivative_add_mul_monomial_neg_one]
    rintro ⟨f, b, hb, rfl, rfl⟩
    -- The coefficient `b` of `L` is a constant `c`, which is the residue of `f' + b t⁻¹`.
    obtain ⟨c, rfl⟩ : ∃ c, algebraMap R _ c = b :=
      ⟨_, ((IsConvolutionRing.derivative_eq_zero_iff _).1 hb).symm⟩
    have hc : residue R I (derivative R I f + algebraMap R _ c * monomial (-1) 1) = c := by simp
    rw [hc]
    exact ⟨f, by simp, by rw [Algebra.smul_def, Polynomial.algebraMap_apply]⟩
  · rintro ⟨f, hf, rfl⟩
    rw [map_add, Derivation.map_smul, derivativeAdjoinLog_C, derivativeAdjoinLog_X, hf,
      smul_C, ← C_add, sub_add_cancel]

end TorsionFree

/-! ### Primitives with one logarithmic term -/

variable (R I) in
/-- The inclusion `(f, a) ↦ f + a L` into the polynomial ring in the logarithm. -/
noncomputable abbrev logToPolynomial : LaurentOn R I × R →ₗ[R] Polynomial (LaurentOn R I) :=
  LinearMap.toLinearPolynomial (Algebra.linearMap R (LaurentOn R I))

theorem logToPolynomial_apply (F : LaurentOn R I × R) :
    logToPolynomial R I F = C F.1 + F.2 • X := by
  simp [logToPolynomial, LinearMap.toLinearPolynomial_apply, Algebra.smul_def,
    Polynomial.algebraMap_apply]

/-- The two coefficients of a primitive are uniquely determined. -/
theorem logToPolynomial_injective : Function.Injective (logToPolynomial R I) := by
  apply LinearMap.toLinearPolynomial_injective
  intro a b hab
  simpa using congrArg (fun f : LaurentOn R I ↦ (f : ℤ → R) 0) hab

variable (R I) in
/-- The differential of an analytic function `f + a L` with one logarithmic term on an annulus,
where `dL = dt / t`. The pair `(f, a)` goes to `f' + a t⁻¹`, the coefficient of `dt`. -/
noncomputable def logLaurentDerivative : LaurentOn R I × R →ₗ[R] LaurentOn R I :=
  (derivative R I).toLinearMap.coprod (LinearMap.toSpanSingleton R _ (monomial (-1) 1))

theorem logLaurentDerivative_apply (F : LaurentOn R I × R) :
    logLaurentDerivative R I F = derivative R I F.1 + monomial (-1) F.2 := by
  simp [logLaurentDerivative]

@[simp]
theorem logLaurentDerivative_mk_zero (f : LaurentOn R I) :
    logLaurentDerivative R I (f, 0) = derivative R I f := by
  simp [logLaurentDerivative_apply]

@[simp]
theorem logLaurentDerivative_zero_mk (a : R) :
    logLaurentDerivative R I (0, a) = monomial (-1) a := by
  simp [logLaurentDerivative_apply]

/-- **The residue of `dF` is the logarithmic coefficient**: `Res(d(f + a L)) = a`. -/
@[simp]
theorem residue_logLaurentDerivative (F : LaurentOn R I × R) :
    residue R I (logLaurentDerivative R I F) = F.2 := by
  simp [logLaurentDerivative_apply]

/-- **The kernel of the differential.** Without additive torsion, for instance over a field of
characteristic zero, the functions `f + a L` with zero differential are exactly the constants. -/
theorem logLaurentDerivative_eq_zero_iff [IsAddTorsionFree R] {F : LaurentOn R I × R} :
    logLaurentDerivative R I F = 0 ↔ ∃ c : R, F = (algebraMap R _ c, 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h₂ : F.2 = 0 := by simpa using congrArg (residue R I) h
    have h₁ : derivative R I F.1 = 0 := by simpa [logLaurentDerivative_apply, h₂] using h
    exact ⟨_, Prod.ext ((IsConvolutionRing.derivative_eq_zero_iff _).1 h₁) h₂⟩
  · rintro ⟨c, rfl⟩
    simp

/-- Differentiating the polynomial representing a pair gives its analytic differential. -/
@[simp]
theorem derivativeAdjoinLog_logToPolynomial (F : LaurentOn R I × R) :
    derivativeAdjoinLog R I (logToPolynomial R I F) = C (logLaurentDerivative R I F) := by
  simp [logToPolynomial_apply, logLaurentDerivative_apply]

/-- Without additive torsion the image consists precisely of the polynomials
whose differential contains no logarithm. -/
theorem mem_range_logToPolynomial_iff [IsAddTorsionFree R] {p : Polynomial (LaurentOn R I)} :
    p ∈ LinearMap.range (logToPolynomial R I) ↔ derivativeAdjoinLog R I p ∈ Set.range C := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨_, (derivativeAdjoinLog_logToPolynomial F).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨f, -, hf⟩ := derivativeAdjoinLog_eq_C_iff.mp hw.symm
    exact ⟨(f, residue R I w), by rw [logToPolynomial_apply, hf]⟩

@[simp]
theorem logToPolynomial_restrict (h : J ⊆ I) (f : LaurentOn R I) (a : R) :
    logToPolynomial R J (restrict h f, a) =
      (logToPolynomial R I (f, a)).map (restrict h).toRingHom := by
  symm
  simpa using LinearMap.map_toLinearPolynomial (ι := Algebra.linearMap R (LaurentOn R I))
    (κ := Algebra.linearMap R (LaurentOn R J)) (restrict h).toRingHom id (by simp) (f, a)

@[simp]
theorem logLaurentDerivative_restrict (h : J ⊆ I) (f : LaurentOn R I) (a : R) :
    logLaurentDerivative R J (restrict h f, a) = restrict h (logLaurentDerivative R I (f, a)) := by
  simp [logLaurentDerivative_apply, restrict_derivative]

variable {σ : R →+* S} (hσ : Isometry σ)

@[simp]
theorem logToPolynomial_map (f : LaurentOn R I) (a : R) :
    logToPolynomial S I (map σ hσ f, σ a) = (logToPolynomial R I (f, a)).map (map σ hσ) := by
  symm
  simpa using LinearMap.map_toLinearPolynomial (ι := Algebra.linearMap R (LaurentOn R I))
    (κ := Algebra.linearMap S (LaurentOn S I)) (map σ hσ) σ (by simp) (f, a)

@[simp]
theorem logLaurentDerivative_map (f : LaurentOn R I) (a : R) :
    logLaurentDerivative S I (map σ hσ f, σ a) = map σ hσ (logLaurentDerivative R I (f, a)) := by
  simp [logLaurentDerivative_apply, map_derivative]

/-! ### Transport with a chosen logarithm -/

/-- Substitution on primitives, sending the analytic part through `φ` and the
logarithm to `Λ`. The two coordinates are the analytic and logarithmic parts. -/
noncomputable def logPullback (φ : LaurentOn R I →ₐ[R] LaurentOn R J) (Λ : LaurentOn R J × R) :
    LaurentOn R I × R →ₗ[R] LaurentOn R J × R :=
  ((LinearMap.inl R _ _).comp φ.toLinearMap).coprod (LinearMap.toSpanSingleton R _ Λ)

variable (φ : LaurentOn R I →ₐ[R] LaurentOn R J) (Λ : LaurentOn R J × R)

theorem logPullback_apply (F : LaurentOn R I × R) :
    logPullback φ Λ F = (φ F.1, 0) + F.2 • Λ := by
  simp [logPullback]

@[simp]
theorem fst_logPullback (F : LaurentOn R I × R) :
    (logPullback φ Λ F).1 = φ F.1 + F.2 • Λ.1 := by
  simp [logPullback_apply]

@[simp]
theorem snd_logPullback (F : LaurentOn R I × R) :
    (logPullback φ Λ F).2 = F.2 * Λ.2 := by
  simp [logPullback_apply]

@[simp]
theorem logPullback_mk_zero (f : LaurentOn R I) : logPullback φ Λ (f, 0) = (φ f, 0) := by
  simp [logPullback_apply]

@[simp]
theorem logPullback_zero_one : logPullback φ Λ (0, 1) = Λ := by
  simp [logPullback_apply]

@[simp]
theorem logPullback_id :
    logPullback (AlgHom.id R (LaurentOn R I)) (0, 1) = LinearMap.id := by
  apply LinearMap.ext
  intro F
  exact Prod.ext (by simp) (by simp)

/-- Successive substitutions compose by pulling back the chosen image of the logarithm. -/
theorem logPullback_comp {U : Set ℝ} [Fact (U ∩ Set.Ioi 0).Nonempty]
    (ψ : LaurentOn R J →ₐ[R] LaurentOn R U) (M : LaurentOn R U × R) (F : LaurentOn R I × R) :
    logPullback ψ M (logPullback φ Λ F) = logPullback (ψ.comp φ) (logPullback ψ M Λ) F := by
  rw [logPullback_apply φ, map_add, logPullback_mk_zero, map_smul, logPullback_apply (ψ.comp φ)]
  simp

@[simp]
theorem logPullback_restrict (h : J ⊆ I) (F : LaurentOn R I × R) :
    logPullback (restrict h) (0, 1) F = (restrict h F.1, F.2) := by
  exact Prod.ext (by simp) (by simp)

/-- Pullback of pairs agrees with polynomial substitution on the logarithmic ring. -/
theorem logToPolynomial_logPullback (F : LaurentOn R I × R) :
    logToPolynomial R J (logPullback φ Λ F) =
      (logToPolynomial R I F).eval₂ (C.comp φ.toRingHom) (logToPolynomial R J Λ) := by
  rw [logPullback_apply, logToPolynomial_apply F]
  simp [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.eval₂_mul]

variable {φ Λ} {D : LaurentOn R J}

/-- The chain rule for primitives when `φ` satisfies the chain rule with Jacobian
`D` and the chosen logarithm has differential `φ(t⁻¹) D dt`. -/
theorem logLaurentDerivative_logPullback
    (hφ : ∀ f, derivative R J (φ f) = φ (derivative R I f) * D)
    (hΛ : logLaurentDerivative R J Λ = φ (monomial (-1) 1) * D) (F : LaurentOn R I × R) :
    logLaurentDerivative R J (logPullback φ Λ F) = φ (logLaurentDerivative R I F) * D := by
  apply Polynomial.C_injective
  rw [← derivativeAdjoinLog_logToPolynomial, logToPolynomial_logPullback]
  have hchain := Derivation.apply_eval₂_eq_mul (D := derivative R I) (v := C (monomial (-1) 1))
    (E := derivativeAdjoinLog R J) (ψ := C.comp φ.toRingHom) (J := C D)
    (x := logToPolynomial R J Λ) (fun f ↦ by simp [hφ f]) (by simp [hΛ])
    (logToPolynomial R I F)
  rw [← derivativeAdjoinLog_eq_implicitDeriv, derivativeAdjoinLog_logToPolynomial] at hchain
  simpa using hchain

variable (h : ∀ ρ ∈ J, 0 < ρ → ρ⁻¹ ∈ I)

/-- Inversion with the logarithm `δ - L` adds the constant `a δ` and negates `a`. -/
@[simp]
theorem logPullback_invert (δ : R) (F : LaurentOn R I × R) :
    logPullback (invert h) (algebraMap R _ δ, -1) F =
      (invert h F.1 + algebraMap R _ F.2 * algebraMap R _ δ, -F.2) := by
  apply Prod.ext
  · simp [Algebra.smul_def F.2 (algebraMap R (LaurentOn R J) δ)]
  · simp

/-- **The chain rule for `t ↦ t⁻¹`**: the substitution `f + a L ↦ f(t⁻¹) - a L`, under which
`L = log t` goes to `log t⁻¹ = -L`, sends the differential `w dt` to `w(t⁻¹) d(t⁻¹)`. -/
theorem logLaurentDerivative_invert (f : LaurentOn R I) (a : R) :
    logLaurentDerivative R J (invert h f, -a) =
      monomial (-2) (-1) * invert h (logLaurentDerivative R I (f, a)) := by
  simp only [logLaurentDerivative_apply, derivative_invert, map_add, invert_monomial, mul_add,
    IsConvolutionRing.monomial_mul_monomial]
  norm_num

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
  · rw [RingHom.coe_coe, ht]
    simp [← C_mul]

variable (c : Kˣ) (δ : K) (h : ∀ ρ ∈ J, ‖(c : K)‖ * ρ ∈ I)

/-- Rescaling with the logarithm `L + δ` adds the constant `a δ` to the analytic part. -/
@[simp]
theorem logPullback_rescale (F : LaurentOn K I × K) :
    logPullback (rescale c h) (algebraMap K _ δ, 1) F =
      (rescale c h F.1 + algebraMap K _ F.2 * algebraMap K _ δ, F.2) := by
  apply Prod.ext
  · simp [Algebra.smul_def F.2 (algebraMap K (LaurentOn K J) δ)]
  · simp

/-- **The chain rule for `t ↦ c t`**: for every constant `δ`, to be thought of as a logarithm of
`c`, the substitution `f + a L ↦ f(c t) + a (L + δ)` sends the differential `w dt` to
`w(c t) c dt`. -/
theorem logLaurentDerivative_rescale (f : LaurentOn K I) (a : K) :
    logLaurentDerivative K J (rescale c h f + algebraMap K _ a * algebraMap K _ δ, a) =
      (c : K) • rescale c h (logLaurentDerivative K I (f, a)) := by
  rw [← map_mul]
  simp only [logLaurentDerivative_apply, map_add, Derivation.map_algebraMap, add_zero,
    derivative_rescale, rescale_monomial, smul_add, IsConvolutionRing.smul_monomial, zpow_neg_one,
    mul_inv_cancel_left₀ c.ne_zero]

/-! ### Existence of primitives -/

variable [CharZero K]

/-- **Every logarithmic differential on an annulus has a logarithmic primitive**: on an open set of
radii over a complete ultrametric field of characteristic zero, `d / dt` is surjective on
polynomials in the logarithm. -/
theorem derivativeAdjoinLog_surjective (hI : IsOpen I) :
    Function.Surjective (derivativeAdjoinLog K I) := by
  rw [derivativeAdjoinLog_eq_implicitDeriv]
  refine Derivation.implicitDeriv_surjective fun w ↦ ?_
  obtain ⟨f, hf⟩ := exists_eq_residue_smul_add_derivative hI w
  exact ⟨f, algebraMap K _ (residue K I w), by simp, by rwa [← Algebra.smul_def, add_comm]⟩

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

/-- Over a characteristic-zero field, every analytic differential on an open set of
radii `I` admits a primitive with one logarithmic term. -/
theorem logLaurentDerivative_surjective (hI : IsOpen I) :
    Function.Surjective (logLaurentDerivative K I) := by
  intro w
  obtain ⟨f, hf⟩ := exists_eq_residue_smul_add_derivative hI w
  refine ⟨(f, residue K I w), ?_⟩
  simpa [logLaurentDerivative_apply, add_comm] using hf.symm

end Field

end LaurentOn

end TauCeti
