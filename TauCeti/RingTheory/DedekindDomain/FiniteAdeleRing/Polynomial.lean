/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup

/-!
# Polynomials over the finite adeles, place by place

Let `R` be a Dedekind domain with fraction field `K`. A polynomial over the finite adeles
`𝔸ᶠ[R, K]` has a component at every finite place `v`, its image under the projection to `K_v`.
This file records that polynomials are determined by their components, how the components see
multiplication by the indicator `1_S` of a set `S` of places, and the components of the value of
a polynomial at a matrix.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.polynomial_ext`: polynomials over `𝔸ᶠ` are determined by
  their components.
* `IsDedekindDomain.FiniteAdeleRing.map_proj_indicatorOne_smul`,
  `IsDedekindDomain.FiniteAdeleRing.map_proj_one_add_indicatorOne_smul_X_sub_one`: the
  components of `1_S • p` and of `1 + 1_S • (X - 1)`.
* `IsDedekindDomain.FiniteAdeleRing.polynomial_indicatorOne_smul_eq_iff`: two polynomials agree
  after multiplication by `1_S` exactly when their components agree on `S`.
* `IsDedekindDomain.FiniteAdeleRing.mapMatrix_proj_aeval`: the component of `q(B)` at `v` is the
  value of the component of `q` at the component of `B`.
-/

public section

noncomputable section

open Polynomial

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Polynomials over the finite adeles are determined by their components**: two polynomials
whose images under the projection to `K_v` agree at every finite place `v` are equal. -/
theorem polynomial_ext {p q : 𝔸ᶠ[R, K][X]}
    (h : ∀ v, p.map (proj K v).toRingHom = q.map (proj K v).toRingHom) : p = q :=
  AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ext K fun v ↦ by
    simpa using congrArg (fun p ↦ p.coeff k) (h v))

open Classical in
/-- At a place `v`, multiplying a polynomial by the indicator of `S` keeps it when `v ∈ S` and
kills it otherwise. -/
theorem map_proj_indicatorOne_smul (S : Set (HeightOneSpectrum R)) (p : 𝔸ᶠ[R, K][X])
    (v : HeightOneSpectrum R) :
    (indicatorOne (K := K) S • p).map (proj K v).toRingHom =
      if v ∈ S then p.map (proj K v).toRingHom else 0 := by
  rw [Polynomial.map_smul]
  by_cases hv : v ∈ S <;> simp [hv]

open Classical in
/-- At a place `v`, `1 + 1_S • (X - 1)` is `X` when `v ∈ S` and `1` otherwise. -/
theorem map_proj_one_add_indicatorOne_smul_X_sub_one (S : Set (HeightOneSpectrum R))
    (v : HeightOneSpectrum R) :
    (1 + indicatorOne (K := K) S • (X - 1 : 𝔸ᶠ[R, K][X])).map (proj K v).toRingHom =
      if v ∈ S then X else 1 := by
  rw [Polynomial.map_add, Polynomial.map_one, map_proj_indicatorOne_smul]
  split_ifs <;> simp

/-- Two polynomials over the finite adeles satisfy `indicatorOne S • p = indicatorOne S • q`
exactly when they have the same image at every place of `S`. -/
theorem polynomial_indicatorOne_smul_eq_iff {S : Set (HeightOneSpectrum R)}
    {p q : 𝔸ᶠ[R, K][X]} :
    indicatorOne (K := K) S • p = indicatorOne (K := K) S • q ↔
      ∀ v ∈ S, p.map (proj K v).toRingHom = q.map (proj K v).toRingHom := by
  classical
  refine ⟨fun h v hv ↦ ?_, fun h ↦ polynomial_ext fun v ↦ ?_⟩
  · simpa only [map_proj_indicatorOne_smul, hv, ↓reduceIte] using
      congrArg (Polynomial.map (proj K v).toRingHom) h
  · simp only [map_proj_indicatorOne_smul]
    split_ifs with hv
    exacts [h v hv, rfl]

/-- The component at `v` of the value `q(B)` of a polynomial at a matrix over the finite adeles is
the value of the component of `q` at the component of `B`. -/
theorem mapMatrix_proj_aeval {ι : Type*} [Fintype ι] [DecidableEq ι] (v : HeightOneSpectrum R)
    (B : Matrix ι ι 𝔸ᶠ[R, K]) (q : 𝔸ᶠ[R, K][X]) :
    (proj K v).toRingHom.mapMatrix (aeval B q) =
      aeval ((proj K v).toRingHom.mapMatrix B) (q.map (proj K v).toRingHom) :=
  map_aeval_eq_aeval_map (algebraMap_comp_proj_eq v) q B

end IsDedekindDomain.FiniteAdeleRing
