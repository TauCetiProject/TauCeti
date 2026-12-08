/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Partial derivatives of homogeneous components

Partial differentiation lowers homogeneous components by one degree. With Euler's identity this
gives an induction principle over polynomials killed by prescribed second derivatives.

Let `K` be a commutative `ℚ`-algebra and `r` a relation on the variables `σ`. Call a polynomial
`P ∈ K[X_σ]` *`r`-harmonic* if `∂_i ∂_j P = 0` whenever `r i j`. A submodule `S` of `K[X_σ]`
contains every `r`-harmonic polynomial as soon as `1 ∈ S` and `X_j P ∈ S` for every `P ∈ S` with
`∂_i P = 0` whenever `r i j`. For finitely many variables, the proof inducts on the degree of a
homogeneous component and writes `(n + 1) P_{n+1} = ∑ j, X_j (∂_j P)_n` by Euler's identity; the
first derivatives of an `r`-harmonic polynomial are again `r`-harmonic. An arbitrary `σ` reduces
to the finitely many variables of `P`.

## Main results

* `MvPolynomial.homogeneousComponent_pderiv`: partial differentiation lowers homogeneous
  components by one degree.
* `MvPolynomial.pderiv_pderiv_pderiv_eq_zero`: a vanishing second derivative still vanishes after
  any further partial derivative.
* `MvPolynomial.pderiv_pderiv_eq_zero_induction_on`: the induction principle.

## Provenance

The induction principle is adapted from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file `src/Lib/Weil/Fock/OscillatorPair.lean`
(`New.Fock.harmonic_induction`), which works over `ℂ` in finitely many variables.
-/

public section

namespace MvPolynomial

variable {σ K : Type*} [CommSemiring K]

/-- The degree-`d` homogeneous component of a partial derivative is the partial derivative of the
degree-`d + 1` homogeneous component. -/
theorem homogeneousComponent_pderiv (d : ℕ) (i : σ) (φ : MvPolynomial σ K) :
    homogeneousComponent d (pderiv i φ) = pderiv i (homogeneousComponent (d + 1) φ) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_pderiv, map_add, Finsupp.degree_single,
    Nat.add_right_cancel_iff, ite_mul, zero_mul]

/-- If `∂_i ∂_j P = 0`, then also `∂_i ∂_j (∂_k P) = 0`: partial derivatives commute. -/
theorem pderiv_pderiv_pderiv_eq_zero {P : MvPolynomial σ K} {i j : σ}
    (h : pderiv i (pderiv j P) = 0) (k : σ) : pderiv i (pderiv j (pderiv k P)) = 0 := by
  rw [pderiv_comm j k, pderiv_comm i k, h, map_zero]

variable [Algebra ℚ K]

/-- The case of finitely many variables of `MvPolynomial.pderiv_pderiv_eq_zero_induction_on`. -/
private theorem pderiv_pderiv_eq_zero_induction_on_of_finite [Finite σ] {r : σ → σ → Prop}
    (P : MvPolynomial σ K) (hP : ∀ i j, r i j → pderiv i (pderiv j P) = 0)
    (S : Submodule K (MvPolynomial σ K)) (h_one : 1 ∈ S)
    (h_mul : ∀ j, ∀ P ∈ S, (∀ i, r i j → pderiv i P = 0) → X j * P ∈ S) : P ∈ S := by
  have := Fintype.ofFinite σ
  -- Every homogeneous component lies in `S`, by induction on its degree.
  have h_comp (n : ℕ) : ∀ P : MvPolynomial σ K, (∀ i j, r i j → pderiv i (pderiv j P) = 0) →
      homogeneousComponent n P ∈ S := by
    induction n with
    | zero =>
      intro P _
      rw [homogeneousComponent_zero, C_eq_smul_one]
      exact S.smul_mem _ h_one
    | succ n ih =>
      intro P hP
      -- Euler's identity for the component of degree `n + 1`, whose degree is a unit of `K`.
      have h_euler : ((n + 1 : ℕ) : K) • homogeneousComponent (n + 1) P =
          ∑ j, X j * homogeneousComponent n (pderiv j P) := by
        simp only [homogeneousComponent_pderiv,
          (homogeneousComponent_mem (n + 1) P).sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]
      have h_unit : IsUnit ((n + 1 : ℕ) : K) := by
        simpa using (IsUnit.mk0 ((n + 1 : ℕ) : ℚ) (by positivity)).map (algebraMap ℚ K)
      rw [← S.smul_mem_iff_of_isUnit h_unit, h_euler]
      refine Submodule.sum_mem _ fun j _ ↦ h_mul j _
        (ih _ fun i k hik ↦ pderiv_pderiv_pderiv_eq_zero (hP i k hik) j) fun i hij ↦ ?_
      cases n with
      | zero => simp [homogeneousComponent_zero]
      | succ m => rw [← homogeneousComponent_pderiv, hP i j hij, map_zero]
  rw [← P.sum_homogeneousComponent]
  exact Submodule.sum_mem _ fun n _ ↦ h_comp n P hP

/-- **Induction over `r`-harmonic polynomials.** Let `r` be a relation on the variables and `S` a
submodule of `K[X_σ]`, over a commutative `ℚ`-algebra `K`, containing `1` and containing `X_j Q`
whenever `Q ∈ S` and `∂_i Q = 0` for every `i` with `r i j`. Then `S` contains every polynomial
`P` with `∂_i ∂_j P = 0` whenever `r i j`. -/
theorem pderiv_pderiv_eq_zero_induction_on {r : σ → σ → Prop} (P : MvPolynomial σ K)
    (hP : ∀ i j, r i j → pderiv i (pderiv j P) = 0) (S : Submodule K (MvPolynomial σ K))
    (h_one : 1 ∈ S) (h_mul : ∀ j, ∀ Q ∈ S, (∀ i, r i j → pderiv i Q = 0) → X j * Q ∈ S) :
    P ∈ S := by
  classical
  -- Apply the finite case to the variables of `P`, pulling `S` back along the inclusion.
  let f : P.vars → σ := Subtype.val
  obtain ⟨Q, hQ⟩ := P.exists_rename_eq_of_vars_subset_range f Subtype.val_injective
    fun i hi ↦ ⟨⟨i, hi⟩, rfl⟩
  have h_pderiv (i : P.vars) (R : MvPolynomial P.vars K) :
      pderiv (f i) (rename f R) = rename f (pderiv i R) := pderiv_rename Subtype.val_injective _ _
  rw [← hQ]
  refine pderiv_pderiv_eq_zero_induction_on_of_finite (r := fun i j ↦ r (f i) (f j)) Q
    (fun i j hij ↦ rename_injective f Subtype.val_injective ?_)
    (S.comap (rename f).toLinearMap) (by simpa using h_one) fun j R hR hR_deriv ↦ ?_
  · rw [map_zero, ← h_pderiv, ← h_pderiv, hQ, hP _ _ hij]
  · -- `X_j R` pushes forward to `X_{f j} (rename f R)`; variables outside the range of `f` do not
    -- occur in `rename f R`.
    simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul, rename_X] at hR ⊢
    refine h_mul (f j) _ hR fun i hij ↦ ?_
    by_cases hi : i ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hi
      rw [h_pderiv, hR_deriv i hij, map_zero]
    · refine pderiv_eq_zero_of_notMem_vars fun h ↦ hi ?_
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 (vars_rename f R h)
      exact ⟨i', rfl⟩

end MvPolynomial
