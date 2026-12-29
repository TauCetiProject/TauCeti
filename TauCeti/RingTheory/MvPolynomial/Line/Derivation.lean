/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Flow
public import TauCeti.RingTheory.MvPolynomial.OrderAt
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Derivation.LocallyNilpotent
import TauCeti.RingTheory.MvPolynomial.Derivation
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv

/-!
# Line derivations of multivariate polynomials

For a direction `u : σ → R`, the line derivation (directional derivative)
`MvPolynomial.lineDerivation u = ∑ᵢ uᵢ ∂/∂Xᵢ` is the derivation of `MvPolynomial σ R` sending
each variable `Xᵢ` to the constant `uᵢ`. It is locally nilpotent, and over a `ℚ`-algebra its
polynomial flow at `t` is the Taylor shift `p ↦ p(X + t u)` along the line through `u`.

## Main definitions

* `MvPolynomial.lineDerivation u`: the derivative `∑ᵢ uᵢ ∂/∂Xᵢ` in the direction `u`.
* `MvPolynomial.lineDerivationₗ`: the map `u ↦ ∂_u`, bundled as a linear map.

## Main results

* `MvPolynomial.map_lineDerivation`, `MvPolynomial.lineDerivation_rename`,
  `MvPolynomial.lineDerivation_comm`: directional derivatives commute with coefficient maps, with
  renaming of variables and with each other.
* `MvPolynomial.homogeneousComponent_lineDerivation`,
  `MvPolynomial.IsHomogeneous.eval_lineDerivation_self`: directional derivatives lower
  homogeneous components by one degree, and Euler's identity `(∂_u p)(u) = n p(u)` for `p`
  homogeneous of degree `n`.
* `MvPolynomial.lineDerivation_mem_totalDegreeLE`, `MvPolynomial.totalDegree_lineDerivation_le`:
  directional derivatives lower the bound on the total degree by one.
* `MvPolynomial.exists_iterate_lineDerivation_eq_zero`: directional derivatives are locally
  nilpotent.
* `MvPolynomial.taylorExpAt_lineDerivation`: the polynomial flow of `∂_u` at `t` is the Taylor
  shift `MvPolynomial.taylor (t • u)`.
-/

public section

namespace MvPolynomial

open Finset

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The directional derivative `∂_u = ∑ᵢ uᵢ ∂/∂Xᵢ` in the direction `u`: the derivation sending
each variable `Xᵢ` to the constant `uᵢ`. -/
noncomputable def lineDerivation (u : σ → R) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkDerivation R fun i ↦ C (u i)

/-- The directional derivative sends each variable `Xᵢ` to the constant `uᵢ`. -/
@[simp]
theorem lineDerivation_X (u : σ → R) (i : σ) :
    lineDerivation u (X i : MvPolynomial σ R) = C (u i) :=
  mkDerivation_X R _ i

/-- For finitely many variables, `∂_u` is the sum `∑ᵢ uᵢ ∂/∂Xᵢ` of partial derivatives. -/
theorem lineDerivation_apply [Fintype σ] (u : σ → R) (p : MvPolynomial σ R) :
    lineDerivation u p = ∑ i, u i • pderiv i p := by
  classical
  have h : lineDerivation u = ∑ i, u i • pderiv i :=
    derivation_ext fun j ↦ by simp [pderiv_X, Pi.single_apply, smul_eq_C_mul]
  simp [h]

/-- The derivative in the zero direction vanishes. -/
@[simp]
theorem lineDerivation_zero : lineDerivation (0 : σ → R) = 0 :=
  derivation_ext fun i ↦ by simp

/-- The directional derivative `u ↦ ∂_u`, bundled as a linear map in the direction `u`. -/
noncomputable def lineDerivationₗ :
    (σ → R) →ₗ[R] Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  (mkDerivationEquiv R).toLinearMap ∘ₗ (Algebra.linearMap R (MvPolynomial σ R)).compLeft σ

@[simp]
theorem lineDerivationₗ_apply (u : σ → R) : lineDerivationₗ u = lineDerivation u :=
  derivation_ext fun i ↦ by simp [lineDerivationₗ, mkDerivationEquiv_apply]

@[simp]
theorem lineDerivation_add (u v : σ → R) :
    lineDerivation (u + v) = lineDerivation u + lineDerivation v :=
  map_add lineDerivationₗ u v

@[simp]
theorem lineDerivation_smul (c : R) (u : σ → R) :
    lineDerivation (c • u) = c • lineDerivation u :=
  map_smul lineDerivationₗ c u

/-- The derivative in the direction of a basis vector is the partial derivative. -/
@[simp]
theorem lineDerivation_single [DecidableEq σ] (i : σ) :
    lineDerivation (Pi.single i 1) = pderiv (R := R) i :=
  derivation_ext fun j ↦ by simp [pderiv_X, Pi.single_apply, apply_ite C]

/-- In arbitrarily many variables, `∂_u p` is the sum `∑ᵢ uᵢ ∂p/∂Xᵢ` over any finite set of indices
containing the variables of `p`. -/
theorem lineDerivation_apply_of_vars_subset (u : σ → R) {p : MvPolynomial σ R} {s : Finset σ}
    (hs : p.vars ⊆ s) : lineDerivation u p = ∑ i ∈ s, u i • pderiv i p := by
  simpa [aeval_X_left_apply, smul_eq_C_mul, mul_comm] using
    (lineDerivation u).map_aeval_eq_sum_of_vars_subset X hs

/-- Coefficient maps commute with directional derivatives. -/
theorem map_lineDerivation {S : Type*} [CommSemiring S] (g : R →+* S) (u : σ → R)
    (p : MvPolynomial σ R) :
    map g (lineDerivation u p) = lineDerivation (fun i ↦ g (u i)) (map g p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The derivative in the direction `u` of a renamed polynomial is the renaming of its derivative in
the direction `u ∘ e`. -/
theorem lineDerivation_rename {τ : Type*} (e : σ → τ) (u : τ → R) (p : MvPolynomial σ R) :
    lineDerivation u (rename e p) = rename e (lineDerivation (u ∘ e) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Directional derivatives commute. -/
theorem lineDerivation_comm (u v : σ → R) (p : MvPolynomial σ R) :
    lineDerivation u (lineDerivation v p) = lineDerivation v (lineDerivation u p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, lineDerivation_X, smul_eq_mul, map_add, derivation_C, hp]
    ring

/-- The degree-`n` homogeneous component of a directional derivative is the directional derivative
of the degree-`n + 1` homogeneous component. -/
theorem homogeneousComponent_lineDerivation (n : ℕ) (u : σ → R) (p : MvPolynomial σ R) :
    homogeneousComponent n (lineDerivation u p) =
      lineDerivation u (homogeneousComponent (n + 1) p) := by
  classical
  rw [lineDerivation_apply_of_vars_subset u (subset_union_left (s₂ :=
      (homogeneousComponent (n + 1) p).vars)),
    lineDerivation_apply_of_vars_subset u (subset_union_right (s₁ := p.vars))]
  simp only [map_sum, map_smul, homogeneousComponent_pderiv]

/-- Directional derivatives lower the degree of a homogeneous polynomial by one. -/
theorem IsHomogeneous.lineDerivation {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous (n + 1))
    (u : σ → R) : (MvPolynomial.lineDerivation u p).IsHomogeneous n := by
  rw [← homogeneousComponent_eq_self hp, ← homogeneousComponent_lineDerivation]
  exact homogeneousComponent_isHomogeneous _ _

/-- A directional derivative lowers the bound on the total degree by one. -/
theorem lineDerivation_mem_totalDegreeLE {j : ℤ} {p : MvPolynomial σ R}
    (hp : p ∈ totalDegreeLE R j) (u : σ → R) : lineDerivation u p ∈ totalDegreeLE R (j - 1) := by
  rw [lineDerivation_apply_of_vars_subset u subset_rfl]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (pderiv_mem_totalDegreeLE hp i)

/-- The total degree of `∂_u p` is at most `p.totalDegree - 1`. The subtraction is truncated, so for
`p` of total degree `0` the bound says that `∂_u p` has total degree `0`. -/
theorem totalDegree_lineDerivation_le (u : σ → R) (p : MvPolynomial σ R) :
    (lineDerivation u p).totalDegree ≤ p.totalDegree - 1 := by
  have h := lineDerivation_mem_totalDegreeLE (mem_totalDegreeLE_natCast.2 (le_refl p.totalDegree)) u
  rw [mem_totalDegreeLE] at h
  rw [← mem_totalDegreeLE_natCast, mem_totalDegreeLE]
  intro d hd
  have := h d hd
  omega

/-- **Euler's identity** for the directional derivative: if `p` is homogeneous of degree `n`, then
`(∂_u p)(u) = n p(u)`. -/
theorem IsHomogeneous.eval_lineDerivation_self {n : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous n) (u : σ → R) :
    eval u (MvPolynomial.lineDerivation u p) = n * eval u p := by
  obtain ⟨s, q, rfl⟩ := exists_finset_rename p
  rw [IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective] at hp
  rw [lineDerivation_rename, eval_rename, eval_rename, lineDerivation_apply]
  simpa [nsmul_eq_mul, smul_eval] using congrArg (eval (u ∘ Subtype.val)) hp.sum_X_mul_pderiv

/-- Directional derivatives are locally nilpotent. -/
theorem exists_iterate_lineDerivation_eq_zero (u : σ → R) (p : MvPolynomial σ R) :
    ∃ k, (lineDerivation u)^[k] p = 0 := by
  refine (lineDerivation u).exists_iterate_eq_zero_of_adjoin_eq_top (adjoin_range_X (R := R))
    ?_ p
  rintro _ ⟨i, rfl⟩
  exact ⟨2, by simp⟩

end CommSemiring

/-- **The flow of a directional derivative.** Over a `ℚ`-algebra, the polynomial flow at `t` of
the directional derivative `∂_u` is the Taylor shift `p ↦ p(X + t u)`. -/
theorem taylorExpAt_lineDerivation [CommRing R] [Algebra ℚ R] (u : σ → R) (t : R) :
    (lineDerivation u).taylorExpAt (exists_iterate_lineDerivation_eq_zero u) t =
      taylor (t • u) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [Derivation.taylorExpAt_apply_eq_sum _ _ t (n := 2)
    (by rw [Function.iterate_succ_apply, Function.iterate_one, lineDerivation_X,
      derivation_C])]
  simp [sum_range_succ, smul_eq_C_mul]

end MvPolynomial
