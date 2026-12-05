/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.MvPolynomial.AffineMap
public import TauCeti.Algebra.SkewMonoidAlgebra.Action
import TauCeti.LinearAlgebra.AffineSpace.AffineMap

/-!
# Difference operators with rational coefficients

Let `K` be a domain and `σ` a finite type. A *difference operator with rational coefficients* on
`σ → K` is a finite sum `∑ q_e e` of affine substitutions `e` of `σ → K` with rational function
coefficients `q_e`, acting on a function `f` by `∑ q_e (f ∘ e⁻¹)`. Composing operators follows the
multiplication of the skew group algebra
`SkewMonoidAlgebra (FractionRing (MvPolynomial σ K)) ((σ → K) ≃ᵃ[K] (σ → K))`, for the action of the
affine group on rational functions extending its action on polynomials
(`MvPolynomial.instMulSemiringActionAffineEquivFractionRing`). Translations by a lattice and a
finite reflection group acting on the dual of a Cartan subalgebra give the difference operators of
Beuzart-Plessis, Liu, Zhang and Zhu; with the convention used there a translation `t` acts by
`f ↦ f (· - t)` (`MvPolynomial.eval_constVAdd_smul`).

The operators mapping polynomials to polynomials form the subring
`MvPolynomial.polynomialPreservingOperators σ K`. It contains each operator `single e p` with a
polynomial coefficient `p`, more generally every operator whose coefficients are polynomials
(`MvPolynomial.mem_polynomialPreservingOperators_of_forall_coeff_mem`), and the divided
difference `(1 - s) / ℓ` of an affine reflection `s` with equation `ℓ`
(`MvPolynomial.dividedDifference_mem_polynomialPreservingOperators`): the reflection fixes the
zero set of `ℓ` pointwise, so `ℓ` divides `p - p ∘ s` for every polynomial `p`. In one variable
with `s z = -z` and `ℓ z = z` this is the operator `f ↦ (f (z) - f (-z)) / z`, which sends `z`
to `2` and constants to `0`, whereas division by `z` alone does not preserve polynomials.

## Main definitions

* `MvPolynomial.instMulSemiringActionAffineEquivFractionRing`: the affine group of `σ → K` acts on
  `FractionRing (MvPolynomial σ K)`.
* `MvPolynomial.polynomialPreservingOperators σ K`: the difference operators with rational
  coefficients that map polynomials to polynomials.

## Main results

* `MvPolynomial.single_algebraMap_mem_polynomialPreservingOperators`: an operator `single e p`
  with a polynomial coefficient `p` preserves polynomials.
* `MvPolynomial.mem_polynomialPreservingOperators_of_forall_coeff_mem`: an operator whose
  coefficients are all polynomials preserves polynomials.
* `MvPolynomial.dividedDifference_mem_polynomialPreservingOperators`: the divided difference of an
  affine reflection preserves polynomials.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.4, the notation
  before Lemma 2.20 and Lemma 2.23.
-/

public section

open SkewMonoidAlgebra

namespace MvPolynomial

variable {σ K : Type*} [CommRing K] [IsDomain K] [Fintype σ] [DecidableEq σ]

/-- The affine group of `σ → K` acts on rational functions in `σ` by extending its action on
polynomials, `e • p = p ∘ e⁻¹`. -/
noncomputable instance instMulSemiringActionAffineEquivFractionRing :
    MulSemiringAction ((σ → K) ≃ᵃ[K] (σ → K)) (FractionRing (MvPolynomial σ K)) :=
  IsFractionRing.mulSemiringAction _ (MvPolynomial σ K) _

/-- The action of the affine group on rational functions extends its action on polynomials. -/
@[simp]
theorem affineEquiv_smul_algebraMap (e : (σ → K) ≃ᵃ[K] (σ → K)) (p : MvPolynomial σ K) :
    e • algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (e • p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

variable (σ K) in
/-- The difference operators with rational coefficients that map polynomials to polynomials:
the elements of the skew group algebra of the affine group of `σ → K` over the rational functions
whose action preserves the polynomials. -/
noncomputable def polynomialPreservingOperators :
    Subring (SkewMonoidAlgebra (FractionRing (MvPolynomial σ K)) ((σ → K) ≃ᵃ[K] (σ → K))) :=
  preservingSubring (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).range

variable (σ K) in
/-- The polynomial-preserving operators are the elements of the skew group algebra whose action
preserves the subring of polynomials. -/
theorem polynomialPreservingOperators_def :
    polynomialPreservingOperators σ K =
      preservingSubring (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).range :=
  (rfl)

/-- An operator preserves polynomials if it sends every polynomial to a polynomial. -/
theorem mem_polynomialPreservingOperators
    {D : SkewMonoidAlgebra (FractionRing (MvPolynomial σ K)) ((σ → K) ≃ᵃ[K] (σ → K))} :
    D ∈ polynomialPreservingOperators σ K ↔ ∀ p : MvPolynomial σ K, ∃ q : MvPolynomial σ K,
      toAddMonoidEnd (FractionRing (MvPolynomial σ K)) D (algebraMap _ _ p) =
        algebraMap _ _ q := by
  simp only [polynomialPreservingOperators, mem_preservingSubring, RingHom.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]
  exact forall_congr' fun p ↦ exists_congr fun q ↦ eq_comm

/-- The affine group maps polynomials, viewed as rational functions, to polynomials. -/
theorem affineEquiv_smul_mem_range_algebraMap (e : (σ → K) ≃ᵃ[K] (σ → K))
    {x : FractionRing (MvPolynomial σ K)}
    (hx : x ∈ (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).range) :
    e • x ∈ (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).range := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨e • q, (affineEquiv_smul_algebraMap e q).symm⟩

/-- An operator whose coefficients are all polynomials preserves polynomials. -/
theorem mem_polynomialPreservingOperators_of_forall_coeff_mem
    {D : SkewMonoidAlgebra (FractionRing (MvPolynomial σ K)) ((σ → K) ≃ᵃ[K] (σ → K))}
    (hD : ∀ e, D.coeff e ∈
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).range) :
    D ∈ polynomialPreservingOperators σ K :=
  mem_preservingSubring_of_forall_coeff_mem (fun e _ ↦ affineEquiv_smul_mem_range_algebraMap e) hD

/-- An operator `single e (p : K(σ))` with a polynomial coefficient preserves polynomials. -/
theorem single_algebraMap_mem_polynomialPreservingOperators (e : (σ → K) ≃ᵃ[K] (σ → K))
    (p : MvPolynomial σ K) :
    single e (algebraMap _ (FractionRing (MvPolynomial σ K)) p) ∈
      polynomialPreservingOperators σ K := by
  classical
  refine mem_polynomialPreservingOperators_of_forall_coeff_mem fun g ↦ ?_
  rw [coeff_single_apply]
  split_ifs
  exacts [⟨p, rfl⟩, zero_mem _]

/-- If `s⁻¹` moves each point `x` by `-ℓ x • v`, the divided difference `(1 - s) / ℓ` preserves
polynomials. -/
theorem dividedDifference_mem_polynomialPreservingOperators_of_symm_apply
    (ℓ : (σ → K) →ᵃ[K] K) (v : σ → K) {s : (σ → K) ≃ᵃ[K] (σ → K)}
    (hs : ∀ x, s.symm x = x - ℓ x • v) :
    dividedDifference s (algebraMap _ (FractionRing (MvPolynomial σ K)) ℓ.toMvPolynomial) ∈
      polynomialPreservingOperators σ K := by
  refine dividedDifference_mem_preservingSubring ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := AffineMap.toMvPolynomial_dvd_sub_compMvPolynomial ℓ v
    (g := s.symm.toAffineMap) hs p
  refine ⟨algebraMap _ _ q, ⟨q, rfl⟩, ?_⟩
  rw [affineEquiv_smul_algebraMap, ← map_sub, ← map_mul, affineEquiv_smul_def, hq]

/-- **Divided differences of affine reflections preserve polynomials.** If `s` is the affine
reflection `x ↦ x - ℓ x • v` with `ℓ.linear v = 2`, then `(1 - s) / ℓ` maps polynomials to
polynomials. -/
theorem dividedDifference_mem_polynomialPreservingOperators (ℓ : (σ → K) →ᵃ[K] K) (v : σ → K)
    (hv : ℓ.linear v = 2) {s : (σ → K) ≃ᵃ[K] (σ → K)} (hs : ∀ x, s x = x - ℓ x • v) :
    dividedDifference s (algebraMap _ (FractionRing (MvPolynomial σ K)) ℓ.toMvPolynomial) ∈
      polynomialPreservingOperators σ K := by
  refine dividedDifference_mem_polynomialPreservingOperators_of_symm_apply ℓ v fun x ↦ ?_
  rw [← hs, s.symm_apply_eq]
  exact (AffineMap.apply_apply_eq_self_of_apply_eq_sub_smul (g := s.toAffineMap) hv hs x).symm

end MvPolynomial

/-! ### Examples in one variable -/

section Examples

open MvPolynomial

/-- The reflection `z ↦ -z` of the line, with equation `ℓ z = z` and `v = 2`. -/
private noncomputable abbrev negLine : (Unit → ℚ) ≃ᵃ[ℚ] (Unit → ℚ) :=
  (LinearEquiv.neg ℚ).toAffineEquiv

private theorem negLine_apply' (x : Unit → ℚ) : negLine x = -x := by
  simp [negLine, LinearEquiv.coe_neg]

private theorem negLine_apply (x : Unit → ℚ) :
    negLine x = x - (AffineMap.proj () : (Unit → ℚ) →ᵃ[ℚ] ℚ) x • fun _ ↦ 2 := by
  ext u
  rw [negLine_apply']
  simp only [Pi.neg_apply, Pi.sub_apply, AffineMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem negLine_symm_apply (x : Unit → ℚ) : negLine.symm x = -x := by
  rw [AffineEquiv.symm_apply_eq, negLine_apply', neg_neg]

private theorem negLine_smul_X : negLine • (X () : MvPolynomial Unit ℚ) = -X () := by
  have h : (AffineMap.proj () : (Unit → ℚ) →ᵃ[ℚ] ℚ).comp negLine.symm.toAffineMap =
      -AffineMap.proj () := by
    ext x
    simp [negLine_symm_apply]
  simp [h]

private theorem algebraMap_X_ne_zero :
    algebraMap _ (FractionRing (MvPolynomial Unit ℚ)) (X () : MvPolynomial Unit ℚ) ≠ 0 :=
  (IsFractionRing.injective _ _).ne_iff' (map_zero _) |>.mpr (X_ne_zero ())

/-- The divided difference `(f (z) - f (-z)) / z` sends `z` to `2`. -/
example : toAddMonoidEnd (FractionRing (MvPolynomial Unit ℚ)) (dividedDifference negLine
    (algebraMap (MvPolynomial Unit ℚ) (FractionRing (MvPolynomial Unit ℚ)) (X ())))
    (algebraMap (MvPolynomial Unit ℚ) (FractionRing (MvPolynomial Unit ℚ)) (X ())) = 2 := by
  rw [toAddMonoidEnd_dividedDifference, affineEquiv_smul_algebraMap, negLine_smul_X, map_neg,
    sub_neg_eq_add, ← two_mul, mul_left_comm, inv_mul_cancel₀ algebraMap_X_ne_zero, mul_one]

/-- The divided difference `(f (z) - f (-z)) / z` sends `1` to `0`. -/
example : toAddMonoidEnd (FractionRing (MvPolynomial Unit ℚ)) (dividedDifference negLine
    (algebraMap (MvPolynomial Unit ℚ) (FractionRing (MvPolynomial Unit ℚ)) (X ()))) 1 = 0 := by
  simp

/-- The divided difference `(f (z) - f (-z)) / z` preserves polynomials. -/
example : dividedDifference negLine
    (algebraMap (MvPolynomial Unit ℚ) (FractionRing (MvPolynomial Unit ℚ)) (X ())) ∈
      polynomialPreservingOperators Unit ℚ := by
  simpa using dividedDifference_mem_polynomialPreservingOperators
    (AffineMap.proj () : (Unit → ℚ) →ᵃ[ℚ] ℚ) (fun _ ↦ 2) (by simp) negLine_apply

/-- Division by `z` does not preserve polynomials: it sends `1` to `1 / z`. -/
example : single 1 (algebraMap (MvPolynomial Unit ℚ) (FractionRing (MvPolynomial Unit ℚ)) (X ()))⁻¹
    ∉ polynomialPreservingOperators Unit ℚ := by
  rw [mem_polynomialPreservingOperators]
  intro h
  obtain ⟨q, hq⟩ := h 1
  rw [map_one, toAddMonoidEnd_single, one_smul, smul_eq_mul, mul_one] at hq
  have hXq : (X () * q : MvPolynomial Unit ℚ) = 1 := by
    refine IsFractionRing.injective (MvPolynomial Unit ℚ) (FractionRing (MvPolynomial Unit ℚ)) ?_
    rw [map_mul, ← hq, mul_inv_cancel₀ algebraMap_X_ne_zero, map_one]
  simpa using congrArg (eval 0) hXq

/-- The translation `t₁` sends `z` to `z - 1`. -/
example : AffineEquiv.constVAdd ℚ (Unit → ℚ) 1 • (X () : MvPolynomial Unit ℚ) = X () - 1 := by
  simp

end Examples
