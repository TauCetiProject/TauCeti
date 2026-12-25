/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Polynomial
public import TauCeti.RingTheory.ExponentialMap.Examples.Polynomial
import Mathlib.Data.ZMod.Basic

/-!
# Exponential maps of polynomial rings: examples and counterexamples

Examples for the classification in `TauCeti.RingTheory.ExponentialMap.Polynomial` of the exponential
maps on `R[x]` over `R` as the substitutions `x ↦ x + f(t)` with `f` additive.

* `TauCeti.ExponentialMap.apply_X_ne_C_X_add_Y_add_Y_sq`: `x ↦ x + t + t²` is not an exponential
  map on `R[x]` if `2 ≠ 0` in `R`, for instance on `ℚ[x]`, although its value at `t = 0` is the
  identity.
* `TauCeti.ExponentialMap.ofXAddCMulXPow`: if the prime `p` is zero in `R`, the exponential map
  `y ↦ y + t + c t^p` on `R[y]`.
* `TauCeti.ExponentialMap.derivation_ofXAddCMulXPow`: the maps `y ↦ y + t + c t^p` all have the
  same derivation `D₁ = d/dy`, so the derivation does not determine the exponential map.
* `TauCeti.ExponentialMap.not_monic_ofXAddCMulXPow`: over a ring without zero divisors, for `c ≠ 0`
  not a unit, the map `y ↦ y + t + c t^p` has no slice, that is, no `g` which is not fixed and
  whose image is monic in `t`.
* `TauCeti.ExponentialMap.ofSqEqZero`: for `e ^ 2 = 0`, the exponential map `x ↦ x + e x t`. If
  `e ≠ 0` it is not of the form `x ↦ x + f(t)`, as for `e = 2` in `ℤ/4`, so the classification
  fails over every ring that is not reduced.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12.
* P. M. S. Sai Krishna, *An algebraic characterization of the affine three space in arbitrary
  characteristic*, arXiv:2308.05424, Remark 2.11(2), for the map without a slice.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti

namespace ExponentialMap

/-- The translation `x ↦ x + t` is the exponential map of the additive polynomial `t`. -/
theorem ofAdditive_X_eq_translate {R : Type*} [CommRing R] :
    ofAdditive (X : R[X]) (by simp) = translate R :=
  ext_X (by simp)

/-- **The second axiom of an exponential map cannot be dropped**: over a ring in which `2 ≠ 0`, such
as `ℚ`, the substitution `x ↦ x + t + t²`, whose value at `t = 0` is the identity, is not an
exponential map. -/
theorem apply_X_ne_C_X_add_Y_add_Y_sq {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0)
    (φ : ExponentialMap R R[X]) : φ X ≠ C X + Y + Y ^ 2 := by
  intro h
  -- Here `D₁ x = D₂ x = 1`, so the iterative rule `D₁ (D₁ x) = 2 D₂ x` reads `0 = 2`.
  have h₁ : φ.coeff 1 X = 1 := by simp [coeff_apply, h, coeff_X, coeff_X_pow]
  have h₂ : φ.coeff 2 X = 1 := by simp [coeff_apply, h, coeff_X]
  have h₃ := φ.coeff_coeff 1 1 X
  rw [h₁, coeff_one, ite_eq_right one_ne_zero, one_add_one_eq_two, h₂] at h₃
  exact h2 (by simpa using (congrArg (fun q : R[X] ↦ q.coeff 0) h₃).symm)

section Prime

variable {R : Type*} [CommRing R]

/-- If the prime `p` is zero in `R`, then `t + c t^p` is additive for every `c`, and
`ofXAddCMulXPow p hp c` is its exponential map `y ↦ y + t + c t^p` on `R[y]`. -/
noncomputable def ofXAddCMulXPow (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (c : R) :
    ExponentialMap R R[X] :=
  ofAdditive (X + C c * X ^ p) <| (aeval_C_X_add_Y_eq_iff_mem_span p hp).2 <|
    add_mem (Submodule.subset_span ⟨0, by simp⟩) <| by
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)

@[simp]
theorem ofXAddCMulXPow_X (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (c : R) :
    ofXAddCMulXPow p hp c X = C X + Y + C (C c) * Y ^ p := by
  simp [ofXAddCMulXPow, add_assoc]

/-- **In characteristic `p` an exponential map is not determined by its derivation `D₁`**: the
maps `y ↦ y + t + c t^p` on `R[y]` all have `D₁ = d/dy`. -/
theorem derivation_ofXAddCMulXPow (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (c : R) :
    (ofXAddCMulXPow p hp c).derivation = (translate R).derivation := by
  refine Polynomial.derivation_ext ?_
  have := (Fact.out : p.Prime).ne_one
  simp [ofXAddCMulXPow, coeff_X_pow, this.symm]

/-- The exponential maps `y ↦ y + t + c t^p` on `R[y]` are distinct for distinct `c`. -/
@[simp]
theorem ofXAddCMulXPow_inj (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) {c d : R} :
    ofXAddCMulXPow p hp c = ofXAddCMulXPow p hp d ↔ c = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using congrArg (fun q : R[X] ↦ q.coeff p) ((ofAdditive_inj _ _).1 h)

/-- **A nontrivial exponential map need not have a slice**: if `R` has no zero divisors and `c ≠ 0`
is not a unit, for instance `c = x ^ 2` in `R = 𝔽_p[x]`, then `φ : y ↦ y + t + c t^p` sends no `g`
with `φ g ≠ g` to a polynomial monic in `t`. -/
theorem not_monic_ofXAddCMulXPow [NoZeroDivisors R] (p : ℕ) [Fact p.Prime]
    (hp : (p : R) = 0) {c : R} (hc0 : c ≠ 0) (hc : ¬IsUnit c) {g : R[X]}
    (hg : ofXAddCMulXPow p hp c g ≠ C g) : ¬(ofXAddCMulXPow p hp c g).Monic := by
  refine not_monic_ofAdditive _ ?_ hg
  have hdeg : (X : R[X]).degree < (C c * X ^ p).degree := by
    rw [degree_C_mul_X_pow p hc0]
    exact degree_X_le.trans_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rwa [leadingCoeff_add_of_degree_lt hdeg, leadingCoeff_C_mul_X_pow]

end Prime

/-! ### A polynomial ring over a ring that is not reduced -/

/-- The substitution `x ↦ x + e x t` on `R[x]`, for `e` with `e ^ 2 = 0`, is an exponential map:
`φ_s (φ_t x) = x + e x s + e x t + e ^ 2 x s t`. -/
noncomputable def ofSqEqZero {R : Type*} [CommRing R] (e : R) (he : e ^ 2 = 0) :
    ExponentialMap R R[X] :=
  ofApplyX (C X + C (C e * X) * Y) (by simp) <| by
    have he' : (C (C (C e)) : R[X][X][Y]) ^ 2 = 0 := by simp [← C_pow, he]
    simp
    linear_combination (C (C X) * C X * Y : R[X][X][Y]) * he'

@[simp]
theorem ofSqEqZero_X {R : Type*} [CommRing R] (e : R) (he : e ^ 2 = 0) :
    ofSqEqZero e he X = C X + C (C e * X) * Y :=
  ofApplyX_X _ _ _

/-- **The classification needs a reduced ring**: if `e ^ 2 = 0` and `e ≠ 0`, then the exponential
map `x ↦ x + e x t` on `R[x]` is not of the form `x ↦ x + f(t)`. -/
theorem ofSqEqZero_ne_ofAdditive {R : Type*} [CommRing R] {e : R} (he : e ^ 2 = 0) (he0 : e ≠ 0)
    (f : R[X]) (hf) : ofSqEqZero e he ≠ ofAdditive f hf := by
  intro h
  -- Compare the coefficients of `x t`.
  exact he0 <| by
    simpa [coeff_C] using congrArg (fun φ : ExponentialMap R R[X] ↦ ((φ X).coeff 1).coeff 1) h

/-- For instance `x ↦ x + 2 x t` is an exponential map on `(ℤ/4)[x]` that is not of the form
`x ↦ x + f(t)`. -/
theorem exists_forall_ne_ofAdditive_zmod_four :
    ∃ φ : ExponentialMap (ZMod 4) (ZMod 4)[X], φ X = C X + C (C 2 * X) * Y ∧
      ∀ f hf, φ ≠ ofAdditive f hf :=
  ⟨ofSqEqZero 2 (by decide), ofSqEqZero_X _ _, ofSqEqZero_ne_ofAdditive _ (by decide)⟩

end ExponentialMap

end TauCeti
