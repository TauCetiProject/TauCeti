/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.LinearAlgebra.Dimension.LinearMap
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Continuous endomorphisms of a finite-dimensional topological vector space

A continuous linear map on a finite-dimensional topological vector space is invertible once it is
invertible as a linear map. Neither a norm nor completeness of the scalars is needed. Hence the
spectrum of such a map over the scalar field `𝕜` is the spectrum of its underlying linear map,
which is the finite set of its eigenvalues. Consequently its spectrum over any field `S` of scalars
acting compatibly, for instance over `ℝ` for a map on a complex space, is finite.

Mathlib's `ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap` and
`ContinuousLinearMap.spectrum_eq` are the corresponding statements on a Banach space.

## Main results

* `ContinuousLinearMap.isUnit_of_isUnit_toLinearMap_of_finiteDimensional`: a continuous linear
  map invertible as a linear map is invertible as a continuous linear map.
* `ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap_of_finiteDimensional` and
  `ContinuousLinearMap.spectrum_eq_of_finiteDimensional`: the corresponding equivalence and the
  equality of the spectra of `T` and of its underlying linear map.
* `ContinuousLinearMap.toLinearMap_inverse`: forgetting continuity commutes with the total inverse,
  which is zero at a map that is not invertible.
* `ContinuousLinearMap.rank_lt_finrank_iff_not_isUnit`: a continuous linear map has rank less than
  the dimension exactly when it is not invertible.
* `ContinuousLinearMap.finite_spectrum`: a continuous linear map has finite spectrum, also over
  subfields of the scalars such as `ℝ ⊆ ℂ`.
* `ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly`: the spectrum of a continuous linear
  map is the set of roots of the characteristic polynomial of its underlying linear map.
* `ContinuousLinearMap.isUnit_smul_one_sub`: `c • 1 - T` is invertible when `T` has no
  eigenvector of eigenvalue `c`.
* `LinearMap.toContinuousLinearMap_restrict_pow_apply`: over a complete field, the powers of the
  continuous linear map induced by the restriction of `T` to an invariant subspace act as the
  powers of `T`.
* `ContinuousLinearMap.exists_rightInverse_mem_of_surjOn`: a continuous linear map that maps a
  subspace onto a finite-dimensional target has a continuous right inverse with values in the
  subspace.
* `Submodule.exists_continuousLinearMap_ker_eq`: a closed subspace of finite codimension at most
  the dimension of `F` is the kernel of a continuous linear map to `F`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousConstSMul 𝕜 V] [FiniteDimensional 𝕜 V]

/-- On a finite-dimensional topological vector space, a continuous linear map that is invertible
as a linear map is invertible as a continuous linear map. The scalar field need not be complete,
or even topologized. -/
theorem isUnit_of_isUnit_toLinearMap_of_finiteDimensional {u : V →L[𝕜] V}
    (hu : IsUnit (u : Module.End 𝕜 V)) : IsUnit u := by
  -- The continuous linear maps form a finite-dimensional algebra, hence an Artinian ring, in
  -- which an element that is not a zero divisor is a unit.
  have := IsArtinianRing.of_finite 𝕜 (V →L[𝕜] V)
  exact IsArtinianRing.isUnit_of_mem_nonZeroDivisors <| mem_nonZeroDivisors_of_injective
    (f := toLinearMapRingHom) (fun _ _ h ↦ coe_injective h) hu.mem_nonZeroDivisors

/-- On a finite-dimensional topological vector space, a continuous linear map is invertible if and
only if it is invertible as a linear map. -/
theorem isUnit_iff_isUnit_toLinearMap_of_finiteDimensional {u : V →L[𝕜] V} :
    IsUnit u ↔ IsUnit (u : Module.End 𝕜 V) :=
  ⟨IsUnit.map toLinearMapRingHom, isUnit_of_isUnit_toLinearMap_of_finiteDimensional⟩

/-- Forgetting continuity commutes with the total inverse of an endomorphism of a finite-dimensional
topological vector space, including its zero value at a nonunit. The scalar field need not be
topologized. -/
@[simp]
theorem toLinearMap_inverse (T : V →L[𝕜] V) :
    T.inverse.toLinearMap = Ring.inverse T.toLinearMap := by
  have : IsLocalHom (toLinearMapRingHom : (V →L[𝕜] V) →+* V →ₗ[𝕜] V) :=
    ⟨fun _ ↦ isUnit_of_isUnit_toLinearMap_of_finiteDimensional⟩
  simpa [ringInverse_eq_inverse] using
    map_ringInverse (toLinearMapRingHom : (V →L[𝕜] V) →+* V →ₗ[𝕜] V) T

/-- On a finite-dimensional topological vector space, a continuous linear map has rank less than
the dimension exactly when it is not invertible. -/
theorem rank_lt_finrank_iff_not_isUnit {u : V →L[𝕜] V} :
    u.rank < Module.finrank 𝕜 V ↔ ¬IsUnit u := by
  rw [isUnit_iff_isUnit_toLinearMap_of_finiteDimensional]
  exact LinearMap.rank_lt_finrank_iff_not_isUnit

/-- On a finite-dimensional topological vector space, the spectrum of a continuous linear map is
the spectrum of its underlying linear map. -/
theorem spectrum_eq_of_finiteDimensional {T : V →L[𝕜] V} :
    spectrum 𝕜 T = spectrum 𝕜 (T : Module.End 𝕜 V) := by
  ext μ
  rw [spectrum.mem_iff, spectrum.mem_iff, isUnit_iff_isUnit_toLinearMap_of_finiteDimensional]
  rfl

/-- A continuous linear map on a finite-dimensional topological vector space has finite spectrum
over any field `S` of scalars acting compatibly, for instance over `ℝ` for a map on a complex
space. -/
theorem finite_spectrum (S : Type*) [Field S] [Algebra S 𝕜] [Algebra S (V →L[𝕜] V)]
    [IsScalarTower S 𝕜 (V →L[𝕜] V)] (T : V →L[𝕜] V) : (spectrum S T).Finite := by
  rw [← spectrum.preimage_algebraMap 𝕜, spectrum_eq_of_finiteDimensional]
  exact (Module.End.finite_spectrum _).preimage (algebraMap S 𝕜).injective.injOn

/-- On a finite-dimensional topological vector space, the spectrum of a continuous linear map is
the set of roots of the characteristic polynomial of its underlying linear map. -/
theorem mem_spectrum_iff_mem_roots_charpoly (T : V →L[𝕜] V) {z : 𝕜} :
    z ∈ spectrum 𝕜 T ↔ z ∈ (T : V →ₗ[𝕜] V).charpoly.roots := by
  rw [spectrum_eq_of_finiteDimensional, Module.End.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero]

/-- On a finite-dimensional topological vector space, `c • 1 - T` is invertible as soon as `T` has
no eigenvector of eigenvalue `c`. -/
theorem isUnit_smul_one_sub {T : V →L[𝕜] V} {c : 𝕜} (h : ∀ v, T v = c • v → v = 0) :
    IsUnit (c • 1 - T) := by
  refine isUnit_of_isUnit_toLinearMap_of_finiteDimensional
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun v hv ↦ h v ?_))
  have hv' : c • v - T v = 0 := by simpa using hv
  exact (sub_eq_zero.1 hv').symm

/-- A continuous linear map that maps a subspace onto its finite-dimensional target has a continuous
linear right inverse with values in the subspace. -/
theorem exists_rightInverse_mem_of_surjOn {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]
    {D : E →L[𝕜] F} {T : Submodule 𝕜 E} (hD : Set.SurjOn D T Set.univ) :
    ∃ P : F →L[𝕜] E, Function.RightInverse P D ∧ ∀ w, P w ∈ T := by
  have hsurj : Function.Surjective (D.comp T.subtypeL) := fun w ↦ by
    obtain ⟨v, hv, rfl⟩ := hD (Set.mem_univ w)
    exact ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨g, hg⟩ :=
    (D.comp T.subtypeL).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  exact ⟨T.subtypeL.comp g, fun w ↦ congr($hg w), fun w ↦ (g w).property⟩

end ContinuousLinearMap

namespace LinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
  [FiniteDimensional 𝕜 E]

/-- The powers of the continuous linear map induced by the restriction of `T` to an invariant
subspace act as the powers of `T`. -/
@[simp]
theorem toContinuousLinearMap_restrict_pow_apply (T : E →ₗ[𝕜] E) {W : Submodule 𝕜 E}
    (hW : ∀ x ∈ W, T x ∈ W) (m : ℕ) (y : W) :
    ((toContinuousLinearMap (T.restrict hW) ^ m) y : E) = (T ^ m) y := by
  rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_pow,
    coe_toContinuousLinearMap, Module.End.pow_restrict, coe_restrict_apply]

end LinearMap

/-- A closed subspace `W` of finite codimension at most the dimension of `F` is the kernel of a
continuous linear map to `F`. -/
theorem Submodule.exists_continuousLinearMap_ker_eq.{u, v} {𝕜 : Type*} {E : Type u} {F : Type v}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [AddCommGroup F]
    [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    (W : Submodule 𝕜 E) [IsClosed (W : Set E)] [FiniteDimensional 𝕜 (E ⧸ W)]
    (h : Module.finrank 𝕜 (E ⧸ W) ≤ Module.finrank 𝕜 F) : ∃ S : E →L[𝕜] F, S.ker = W := by
  obtain ⟨f, hf⟩ := W.exists_linearMap_ker_eq_of_lift_rank_quotient_le (N := F) <| by
    rw [← Module.finrank_eq_rank, Cardinal.lift_natCast]
    exact (Nat.cast_le.2 h).trans ((Cardinal.lift_natCast.{u, v} _).symm.le.trans
      (Cardinal.lift_le.2 (Cardinal.natCast_toNat_le _)))
  refine ⟨(LinearMap.toContinuousLinearMap (W.liftQ f hf.ge)).comp W.mkQL, ?_⟩
  ext v
  simp [← hf]
