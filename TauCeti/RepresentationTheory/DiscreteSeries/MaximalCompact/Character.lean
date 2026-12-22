/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
public import TauCeti.RepresentationTheory.Continuous.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.Irreducible

/-!
# The class function `kTypeChar` is an irreducible character

Let `K = K_ε` be the maximal compact subgroup of `U(ε)`, and `m_w` the product of principal minors
of weight `w`. The class function `TauCeti.Fock.kTypeChar ε w` is the conjugation mean of `m_w`
divided by the squared norm `TauCeti.Fock.kTypeNormSq ε w`. It is defined without any
representation. This file identifies it: if `m_w` is a matrix coefficient `k ↦ φ (π k v)` of a
finite-dimensional irreducible continuous representation `π` of `K`, then

* the squared norm of `m_w` is `1 / dim π`, and
* `kTypeChar ε w` is the character of `π`.

For a weight `w` that is dominant on both sign blocks, `m_w` is the coefficient of the highest
weight vector, so `kTypeChar ε w` is the character of highest weight `w` (not proved here).

Both statements are Schur orthogonality. Since `m_w(1) = 1`, the vectors satisfy `φ v = 1`. On `K`
the complex conjugate of `m_w(k)` is `m_w(k⁻¹)`, so `|m_w|²` is a product of two coefficients of `π`
without any choice of an invariant inner product.

## Main results

* `TauCeti.Fock.principalMinorProd_inv_maxCompact`: `m_w(k⁻¹)` is the conjugate of `m_w(k)`.
* `TauCeti.Fock.kTypeNormSq_eq_inv_finrank`: the squared norm of `m_w` is `1 / dim π`.
* `TauCeti.Fock.kTypeChar_eq_trace`: `kTypeChar ε w` is the character of `π`.

## Provenance

Adapted from `New.Orbital.kTypeChar_eq_trace_of_coeff` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There `π` is a
matrix representation whose commutant is scalar, and the dimension is not computed.
-/

public section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- On `K_ε`, inversion conjugates the product of principal minors: `m_w(k⁻¹) = conj (m_w(k))`. -/
@[simp]
theorem principalMinorProd_inv_maxCompact (w : ι → ℤ) (k : maxCompact ε) :
    (((k⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w =
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) := by
  have hk := mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 ((mem_maxCompact_iff ε).1 k.property).2
  have hinv : (((k⁻¹ : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      (((k : GL ι ℂ) : Matrix ι ι ℂ).map (starRingEnd ℂ))ᵀ := by
    rw [Subgroup.coe_inv, coe_units_inv, inv_eq_left_inv (mem_unitaryGroup_iff'.1 hk)]
    rfl
  rw [hinv, principalMinorProd_transpose, principalMinorProd_map]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {w : ι → ℤ} (π : ContRepresentation ℂ (maxCompact ε) V) (hπ : ∀ v, Continuous fun k ↦ π k v)
  (hirr : Representation.IsIrreducible π.toRepresentation) {φ : V →ₗ[ℂ] ℂ} {v : V}
  (hφ : ∀ k : maxCompact ε, φ (π k v) = ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w)

omit [FiniteDimensional ℂ V] in
include hφ in
private theorem apply_eq_one_of_coeff : φ v = 1 := by
  simpa using hφ 1

include hπ hirr hφ

/-- If `m_w` is a matrix coefficient of an irreducible representation of `K_ε`, then its squared
`L²` norm is the reciprocal of the dimension. -/
theorem kTypeNormSq_eq_inv_finrank : kTypeNormSq ε w = (Module.finrank ℂ V : ℝ)⁻¹ := by
  have h := π.integral_mul_eq_finrank_inv_mul hπ hirr φ φ v v
  simp only [hφ, principalMinorProd_inv_maxCompact, Complex.mul_conj',
    apply_eq_one_of_coeff π hφ, mul_one] at h
  rw [kTypeNormSq_def, ← Complex.ofReal_inj, ← integral_complex_ofReal]
  push_cast
  exact h

/-- If `m_w` is a matrix coefficient of an irreducible representation `π` of `K_ε`, then
`TauCeti.Fock.kTypeChar ε w` is the character of `π`. -/
theorem kTypeChar_eq_trace (g : maxCompact ε) :
    kTypeChar ε w g = LinearMap.trace ℂ V (π g : V →ₗ[ℂ] V) := by
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  have h := π.integral_apply_conj_eq_finrank_inv_mul_trace hπ hirr φ v g
  simp only [hφ, apply_eq_one_of_coeff π hφ, mul_one] at h
  rw [kTypeChar_apply, h, kTypeNormSq_eq_inv_finrank π hπ hirr hφ]
  push_cast
  field_simp

end TauCeti.Fock
