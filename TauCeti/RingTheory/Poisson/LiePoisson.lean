/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.RingTheory.Poisson.MvPolynomial
import Mathlib.Tactic.LinearCombination

/-!
# The Lie–Poisson bracket of a Lie algebra with a 2-cocycle

Let `L` be a Lie algebra over a commutative ring `R` with a basis `b` indexed by `σ`. The
polynomial algebra `R[X_s : s ∈ σ]` is the algebra of polynomial functions on the dual of `L`, with
`X_s` the function `b s ∈ L`, and `b.constr R X : L → R[X_s]` sends `u ∈ L` to the corresponding
linear function `ℓ_u`. An alternating form `ω` on `L` with

`ω(u, [v, w]) = ω([u, v], w) + ω(v, [u, w])`,

that is, a 2-cocycle with trivial coefficients, gives the Poisson bracket with

`{ℓ_u, ℓ_v} = ℓ_[u, v] + ω(u, v)`

(`TauCeti.PoissonBracket.liePoisson`). For `ω = 0` it is the Lie–Poisson bracket of `L`. In general
it is the restriction of the Lie–Poisson bracket of the central extension `L ⊕ R K` defined by `ω`
to the hyperplane `K = 1` in the dual of the extension; that description is not proved here.

## Main definitions

* `TauCeti.PoissonBracket.liePoisson b ω hω hcocycle`: the bracket.

## Main results

* `TauCeti.PoissonBracket.liePoisson_constr_constr`: its values on linear functions.
* `TauCeti.PoissonBracket.eq_liePoisson_iff`: these values determine it.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §8.3.2, for the affine case.
-/

public section

open MvPolynomial Module

namespace TauCeti.PoissonBracket

variable {R L σ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (b : Basis σ R L)
  (ω : LinearMap.BilinForm R L)

/-- The derivation of the polynomial algebra with `X_s ↦ ℓ_[u, b s] + ω(u, b s)` has the values
`ℓ_[u, v] + ω(u, v)` on all linear functions `ℓ_v`. -/
private theorem mkDerivation_constr (u v : L) :
    mkDerivation R (fun s ↦ b.constr R (X (R := R)) ⁅u, b s⁆ + C (ω u (b s)))
        (b.constr R X v) = b.constr R X ⁅u, v⁆ + C (ω u v) := by
  have h : (mkDerivation R fun s ↦ b.constr R (X (R := R)) ⁅u, b s⁆ + C (ω u (b s))).toLinearMap ∘ₗ
      b.constr R X = b.constr R X ∘ₗ LieModule.toEnd R L L u + Algebra.linearMap R _ ∘ₗ ω u :=
    b.ext fun s ↦ by simp [Basis.constr_basis, algebraMap_eq]
  simpa [algebraMap_eq] using LinearMap.congr_fun h v

variable (hω : ω.IsAlt) (hcocycle : ∀ u v w, ω u ⁅v, w⁆ = ω ⁅u, v⁆ w + ω v ⁅u, w⁆)

/-- The **Lie–Poisson bracket** of a Lie algebra `L` with basis `b` and a 2-cocycle `ω`: the
Poisson bracket on the polynomial algebra on the basis with `{ℓ_u, ℓ_v} = ℓ_[u, v] + ω(u, v)` for
the linear functions `ℓ_u = b.constr R X u`. -/
noncomputable def liePoisson : PoissonBracket R (MvPolynomial σ R) :=
  mvPolynomial (fun s t ↦ b.constr R X ⁅b s, b t⁆ + C (ω (b s) (b t))) (fun s ↦ by simp [hω _])
    (fun s t ↦ by
      rw [← lie_skew, ← hω.neg_eq (b t) (b s), map_neg, map_neg]
      ring)
    fun r s t ↦ by
      simp only [map_add, derivation_C, add_zero, mkDerivation_constr]
      have h₁ := congrArg (b.constr R (X (R := R))) (lie_jacobi (b r) (b s) (b t))
      have h₂ := congrArg (C (σ := σ)) (hcocycle (b r) (b s) (b t))
      rw [← hω.neg_eq (b t) ⁅b r, b s⁆, ← lie_skew (b r) (b t), map_neg] at h₂
      simp only [map_add, map_zero, map_neg] at h₁ h₂
      linear_combination h₁ + h₂

/-- The bracket of a variable and a linear function. -/
@[simp]
theorem liePoisson_X_constr (s : σ) (v : L) :
    liePoisson b ω hω hcocycle (X s) (b.constr R X v) = b.constr R X ⁅b s, v⁆ + C (ω (b s) v) := by
  rw [liePoisson, mvPolynomial_X, mkDerivation_constr]

/-- The bracket of two linear functions. -/
@[simp]
theorem liePoisson_constr_constr (u v : L) :
    liePoisson b ω hω hcocycle (b.constr R X u) (b.constr R X v) =
      b.constr R X ⁅u, v⁆ + C (ω u v) := by
  -- For a basis vector `u` this is `liePoisson_X_constr`; exchanging the arguments extends it to
  -- all `u`.
  have h : (liePoisson b ω hω hcocycle (b.constr R X v)).toLinearMap ∘ₗ b.constr R X =
      b.constr R X ∘ₗ LieModule.toEnd R L L v + Algebra.linearMap R _ ∘ₗ ω v :=
    b.ext fun s ↦ by
      simp only [LinearMap.comp_apply, Derivation.coeFn_coe, Basis.constr_basis,
        LinearMap.add_apply, LieModule.toEnd_apply_apply, Algebra.linearMap_apply, algebraMap_eq]
      rw [← apply_skew, liePoisson_X_constr, ← lie_skew, ← hω.neg_eq v, map_neg, map_neg]
      ring
  have h' := LinearMap.congr_fun h u
  simp only [LinearMap.comp_apply, Derivation.coeFn_coe, LinearMap.add_apply,
    LieModule.toEnd_apply_apply, Algebra.linearMap_apply, algebraMap_eq] at h'
  rw [← apply_skew, h', ← lie_skew, ← hω.neg_eq u, map_neg, map_neg]
  ring

/-- The bracket of a linear function and a variable. -/
@[simp]
theorem liePoisson_constr_X (u : L) (t : σ) :
    liePoisson b ω hω hcocycle (b.constr R X u) (X t) = b.constr R X ⁅u, b t⁆ + C (ω u (b t)) := by
  simpa only [Basis.constr_basis] using liePoisson_constr_constr b ω hω hcocycle u (b t)

/-- The bracket of two variables. -/
@[simp]
theorem liePoisson_X_X (s t : σ) :
    liePoisson b ω hω hcocycle (X s) (X t) = b.constr R X ⁅b s, b t⁆ + C (ω (b s) (b t)) := by
  simpa only [Basis.constr_basis] using liePoisson_X_constr b ω hω hcocycle s (b t)

/-- The Lie–Poisson bracket is determined by its values on linear functions. -/
theorem eq_liePoisson_iff {π : PoissonBracket R (MvPolynomial σ R)} :
    π = liePoisson b ω hω hcocycle ↔ ∀ u v,
      π (b.constr R X u) (b.constr R X v) = b.constr R X ⁅u, v⁆ + C (ω u v) := by
  refine ⟨fun h u v ↦ h ▸ liePoisson_constr_constr .., fun h ↦ ext_mvPolynomial fun s t ↦ ?_⟩
  simpa only [Basis.constr_basis, liePoisson_X_X] using h (b s) (b t)

end TauCeti.PoissonBracket
