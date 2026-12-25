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
  map on `ℚ[x]`, although its value at `t = 0` is the identity.
* `TauCeti.ExponentialMap.derivation_ofAdditive_X_add_C_mul_X_pow`: in characteristic `p` the
  exponential maps `y ↦ y + t + c t^p` all have the same derivation `D₁ = d/dy`, so the
  derivation does not determine the exponential map.
* `TauCeti.ExponentialMap.not_monic_ofAdditive_X_add_C_mul_X_pow`: for `c ≠ 0` not a unit, the
  map `y ↦ y + t + c t^p` has no slice, that is, no `g` which is not fixed and whose image is
  monic in `t`.
* `TauCeti.ExponentialMap.ofSqEqZero`: for `e ^ 2 = 0`, the exponential map `x ↦ x + e x t`. If
  `e ≠ 0` it is not of the form `x ↦ x + f(t)`, as for `e = 2` in `ℤ/4`, so the classification
  fails over rings with zero divisors.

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

section Domain

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- **The second axiom of an exponential map cannot be dropped**: over a nonzero ring without zero
divisors and without additive torsion, such as `ℚ`, the substitution `x ↦ x + t + t²`, whose value
at `t = 0` is the identity, is not an exponential map. -/
theorem apply_X_ne_C_X_add_Y_add_Y_sq [Nontrivial R] [HasUniqueDiv R] (φ : ExponentialMap R R[X]) :
    φ X ≠ C X + Y + Y ^ 2 := by
  obtain ⟨c, hc⟩ := φ.exists_apply_X_eq_of_hasUniqueDiv
  intro h
  simpa [coeff_X, coeff_C] using congrArg (fun q : R[X][Y] ↦ q.coeff 2) (hc.symm.trans h)

end Domain

section Prime

variable {R : Type*} [CommRing R]

/-- If the prime `p` is zero in `R`, then `t + c t^p` is additive for every `c`. -/
theorem aeval_X_add_C_mul_X_pow (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (c : R) :
    aeval (C X + Y : R[X][Y]) (X + C c * X ^ p : R[X]) =
      C (X + C c * X ^ p) + (X + C c * X ^ p : R[X]).map C := by
  refine (aeval_C_X_add_Y_eq_iff_mem_span p hp).2 (add_mem ?_ ?_)
  · exact Submodule.subset_span ⟨0, by simp⟩
  · rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)

/-- **In characteristic `p` an exponential map is not determined by its derivation `D₁`**: the
maps `y ↦ y + t + c t^p` on `R[y]` all have `D₁ = d/dy`. -/
theorem derivation_ofAdditive_X_add_C_mul_X_pow (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (c : R) :
    (ofAdditive _ (aeval_X_add_C_mul_X_pow p hp c)).derivation = (translate R).derivation := by
  refine Polynomial.derivation_ext ?_
  have := (Fact.out : p.Prime).ne_one
  simp [coeff_X_pow, this.symm]

/-- The exponential maps `y ↦ y + t + c t^p` on `R[y]` are distinct for distinct `c`. -/
theorem ofAdditive_X_add_C_mul_X_pow_inj (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) {c d : R} :
    ofAdditive _ (aeval_X_add_C_mul_X_pow p hp c) = ofAdditive _ (aeval_X_add_C_mul_X_pow p hp d) ↔
      c = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  simpa using congrArg (fun q : R[X] ↦ q.coeff p) ((ofAdditive_inj _ _).1 h)

/-- **A nontrivial exponential map need not have a slice**: if `R` has no zero divisors and `c ≠ 0`
is not a unit, for instance `c = x ^ 2` in `R = 𝔽_p[x]`, then `φ : y ↦ y + t + c t^p` sends no `g`
with `φ g ≠ g` to a polynomial monic in `t`. -/
theorem not_monic_ofAdditive_X_add_C_mul_X_pow [NoZeroDivisors R] (p : ℕ) [Fact p.Prime]
    (hp : (p : R) = 0) {c : R} (hc0 : c ≠ 0) (hc : ¬IsUnit c) {g : R[X]}
    (hg : ofAdditive _ (aeval_X_add_C_mul_X_pow p hp c) g ≠ C g) :
    ¬(ofAdditive _ (aeval_X_add_C_mul_X_pow p hp c) g).Monic := by
  refine not_monic_ofAdditive _ ?_ hg
  have hdeg : (X : R[X]).degree < (C c * X ^ p).degree := by
    rw [degree_C_mul_X_pow p hc0]
    exact degree_X_le.trans_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rwa [leadingCoeff_add_of_degree_lt hdeg, leadingCoeff_C_mul_X_pow]

end Prime

/-! ### A polynomial ring over a ring with zero divisors -/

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

/-- **The classification needs a ring without zero divisors**: if `e ^ 2 = 0` and `e ≠ 0`, then the
exponential map `x ↦ x + e x t` on `R[x]` is not of the form `x ↦ x + f(t)`. -/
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
