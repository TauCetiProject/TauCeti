/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Relations
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Map
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Homogeneous relations of formal power series

The homogeneous relations of a tuple of formal power series commute
with projective scalar extension, including any extension of fields.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), Lemma 3.2.
-/

public section

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

attribute [local instance] _root_.MvPolynomial.gradedAlgebra

variable {σ τ : Type*}

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  (B : σ → MvPowerSeries τ R)

private noncomputable def _root_.MvPolynomial.relationCoeffs :
    MvPolynomial σ R →ₗ[R] (ℕ × (τ →₀ ℕ) → R) :=
  LinearMap.pi fun i ↦
    (MvPowerSeries.coeff i.2).comp ((aeval B).toLinearMap.comp (homogeneousComponent i.1))

@[simp]
private theorem _root_.MvPolynomial.relationCoeffs_apply (p : MvPolynomial σ R) (i : ℕ × (τ →₀ ℕ)) :
    relationCoeffs B p i = MvPowerSeries.coeff i.2 (aeval B (homogeneousComponent i.1 p)) := by
  rw [relationCoeffs, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]

private theorem _root_.MvPolynomial.mem_iff_relationCoeffs (p : MvPolynomial σ R) :
    p ∈ (homogeneousRelations R B).toIdeal ↔ relationCoeffs B p = 0 := by
  rw [mem_homogeneousRelations_iff]
  constructor
  · intro h
    funext ⟨n, d⟩
    simp only [relationCoeffs_apply, h, map_zero, Pi.zero_apply]
  · intro h n
    apply MvPowerSeries.ext
    intro d
    rw [map_zero]
    simpa only [relationCoeffs_apply, Pi.zero_apply] using congrFun h (n, d)

private theorem _root_.MvPolynomial.relationCoeffs_map (p : MvPolynomial σ R) (i : ℕ × (τ →₀ ℕ)) :
    relationCoeffs (fun j ↦ MvPowerSeries.map (algebraMap R S) (B j))
      (map (algebraMap R S) p) i = algebraMap R S (relationCoeffs B p i) := by
  have ha : (algebraMap S (MvPowerSeries τ S)).comp (algebraMap R S) =
      (MvPowerSeries.map (algebraMap R S)).comp (algebraMap R (MvPowerSeries τ R)) := by
    ext r
    simp [MvPowerSeries.algebraMap_apply]
  simp only [relationCoeffs_apply, ← map_homogeneousComponent,
    ← map_aeval_eq_aeval_map _ _ ha, MvPowerSeries.coeff_map]

/-- Homogeneous relations of formal power series commute with projective
scalar extension, in particular with every extension of fields. -/
theorem map_homogeneousRelations_mvPowerSeries [Module.Projective R S] :
    (homogeneousRelations R B).toIdeal.map (map (algebraMap R S)) =
      (homogeneousRelations S (fun j ↦ MvPowerSeries.map (algebraMap R S) (B j))).toIdeal :=
  map_ideal_of_linear_equations _ _ (relationCoeffs_map S B)
    (mem_iff_relationCoeffs B) (mem_iff_relationCoeffs _)

end TauCeti.MvPolynomial
