/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Function.Basic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.OpenSubgroup
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The integral equation of a spherical function

Let `G` be a group with a topology for which all left and right translations are continuous, for
instance a topological group. Let `K` be an open subgroup such that every double coset of `K` is a
finite union of left cosets. Let `K` have a measurable structure for which open sets and
translations are measurable, for instance the Borel structure, and let `ν` be a left invariant
probability measure on `K`. The spherical function `φ` of a real or complex character of the algebra
of Hecke functions of `(G, K)` is a spherical function in the sense of harmonic analysis: it is
continuous, bi-invariant under `K`, takes the value `1` at `1`, and satisfies
`∫ φ (x k y) dν(k) = φ x * φ y`.

The integrand depends only on the coset of `k` modulo `K ∩ y K y⁻¹`, a subgroup of measure
`[K : K ∩ y K y⁻¹]⁻¹`, so the integral is the average of `φ (x r)` over representatives `r` of the
left cosets of `K` in `K y K`.

## Main results

* `AlgHom.isSphericalFunction_sphericalFunction`: the statement above.

## References

* I. G. Macdonald, *Spherical functions on a group of p-adic type*, Publ. Ramanujan Inst. 2 (1971),
  Chapter I.
-/

public section

open MeasureTheory TauCeti
open scoped Pointwise

namespace AlgHom

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [MeasurableSpace G] [RCLike 𝕜] {K : Subgroup G} [OpensMeasurableSpace K] [MeasurableMul K]
  [FiniteStabilizerOrbits G (G ⧸ K)]

/-- **The spherical function of a character of the Hecke algebra is a spherical function in the
sense of harmonic analysis**, for an open subgroup `K` in which open sets and translations are
measurable, and a left invariant probability measure on `K`. -/
theorem isSphericalFunction_sphericalFunction (hK : IsOpen (K : Set G)) (ν : Measure K)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (χ : K.HeckeFunctionAlgebra 𝕜 →ₐ[𝕜] 𝕜) :
    K.IsSphericalFunction ν χ.sphericalFunction where
  continuous := (isLocallyConstant_of_le_rightTranslationStabilizer hK fun _ hk ↦
    mem_rightTranslationStabilizer.2 fun x ↦
      (biInvariant_sphericalFunction χ).mul_right x hk).continuous
  biInvariant := biInvariant_sphericalFunction χ
  map_one := sphericalFunction_one χ
  integral_eq_mul x y := by
    let J : Subgroup K := (ConjAct.toConjAct y • K).subgroupOf K
    have hindex (g : G) : ((ConjAct.toConjAct g • K).relIndex K : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.2 Subgroup.IsFiniteRelIndex.relIndex_ne_zero
    have : J.FiniteIndex := Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
    have hJ : IsOpen (J : Set K) := by
      rw [Subgroup.coe_subgroupOf, Subgroup.coe_pointwise_smul, Subgroup.coe_subtype]
      exact (hK.smul (ConjAct.toConjAct y)).preimage continuous_subtypeVal
    have hinv (k : K) (j : K) (hj : j ∈ J) :
        χ.sphericalFunction (x * (k * j : K) * y) = χ.sphericalFunction (x * k * y) := by
      obtain ⟨l, hl, hlj⟩ :=
        (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 (Subgroup.mem_subgroupOf.1 hj)
      have hj' : x * (k * j : K) * y = x * k * y * l := by
        rw [Subgroup.coe_mul, ← hlj]
        simp [ConjAct.smul_def, mul_assoc]
      rw [hj', (biInvariant_sphericalFunction χ).mul_right _ hl]
    have := Fintype.ofFinite (K ⧸ J)
    have hsum := sum_sphericalFunction_mul_of_isCosetSystem (χ := χ) hindex x
      (Subgroup.isCosetSystem_out_mul K K y)
    simp only [← mul_assoc] at hsum
    rw [OpenSubgroup.integral_eq_measureReal_smul_sum ν ⟨J, hJ⟩ hinv (T := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
    have hν : ν.real ((⟨J, hJ⟩ : OpenSubgroup K) : Set K) =
        ((ConjAct.toConjAct y • K).relIndex K : ℝ)⁻¹ := by
      rw [← OpenSubgroup.coe_toSubgroup, measureReal_def,
        J.measure_eq_inv_index hJ.measurableSet, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Subgroup.relIndex]
    rw [hν, hsum, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv,
      RCLike.ofReal_natCast, mul_assoc, inv_mul_cancel_left₀ (hindex y)]

end AlgHom
