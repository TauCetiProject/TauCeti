/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.Basic
public import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Topology.Algebra.Ring.Subring

/-!
# Scalar extension of the integral Monsky–Washnitzer algebra

Inverting a nonzero scalar of norm less than one in `K°⟨X⟩†` gives `K⟨X⟩†`.
Consequently the natural map `K ⊗[K°] K°⟨X⟩† → K⟨X⟩†` is an isomorphism of
`K`-algebras; when the norm is trivial there is no such scalar, but then `K° = K`
and `K°⟨X⟩† = K⟨X⟩†`. This is the basic generic-fibre comparison for integral overconvergent
power series. Neither completeness, nor discreteness of the valuation, nor nontriviality of
the norm is needed, and the variable type may be infinite.

`isLocalizationAway` gives access to Mathlib's localization API for extending maps
out of the integral algebra after inverting the chosen scalar. The comparison
`scalarExtensionEquiv` sends `c ⊗ f` to `c • f` by `scalarExtensionEquiv_tmul`;
`scalarExtensionEquiv_symm_toWashnitzerAlgebra` sends an included integral series
back to `1 ⊗ f`.

## References

* M. van der Put, *The cohomology of Monsky and Washnitzer*,
  Mém. Soc. Math. France 23 (1986), §2.
* Formal constructions: the denominator-clearing criterion
  `TauCeti.Dagger.mem_washnitzerAlgebra_iff_exists_C_pow_mul_mem` and Mathlib's
  `Algebra.isPushout_of_isLocalization`.
-/

public section

namespace TauCeti.Dagger.intWashnitzerAlgebra

open _root_.MvPowerSeries
open scoped TensorProduct

variable {σ K : Type*}

local notation "K°" => Subring.unitClosedBall K
local notation "W°" => intWashnitzerAlgebra σ K
local notation "W" => washnitzerAlgebra σ K

variable [NormedField K] [IsUltrametricDist K]

/-- Inverting any nonzero scalar of norm less than one in the integral
Monsky–Washnitzer algebra recovers all overconvergent series. -/
theorem isLocalizationAway (π : K°) (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    IsLocalization.Away (algebraMap K° W° π) W := by
  refine IsLocalization.Away.mk _ ?_ (fun f ↦ ?_) (fun a b hab ↦ ?_)
  · have h : algebraMap W° W (algebraMap K° W° π) = algebraMap K W (π : K) := by
      apply Subtype.ext
      simp [MvPowerSeries.algebraMap_apply]
    rw [h]
    exact (isUnit_iff_ne_zero.mpr hπ0).map _
  · obtain ⟨n, hn⟩ :=
      (mem_washnitzerAlgebra_iff_exists_C_pow_mul_mem hπ0 hπ1).mp f.property
    refine ⟨n, ⟨_, hn⟩, Subtype.ext ?_⟩
    simp [mul_comm, MvPowerSeries.algebraMap_apply]
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    simpa using congrArg (fun f : W ↦ (f : MvPowerSeries σ K)) hab

/-- The square from integral scalars and integral overconvergent series to
`K` and `K⟨X⟩†` is a pushout of commutative algebras. -/
instance isPushout : Algebra.IsPushout K° K W° W := by
  suffices ∃ p : K°, IsLocalization.Away p K ∧ IsLocalization.Away (algebraMap K° W° p) W by
    obtain ⟨p, _, _⟩ := this
    exact (Algebra.isPushout_of_isLocalization (Submonoid.powers p) K W° W).symm
  by_cases h : ∃ π : K, 0 < ‖π‖ ∧ ‖π‖ < 1
  · obtain ⟨π, hπ0, hπ1⟩ := h
    let p : K° := ⟨π, Subring.mem_unitClosedBall.mpr hπ1.le⟩
    exact ⟨p, (Subring.unitClosedBall K).isLocalizationAway_of_isOpen
      (Subring.isOpen_unitClosedBall K) p (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ1)
      (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hπ0)),
      isLocalizationAway p (norm_pos_iff.mp hπ0) hπ1⟩
  -- Otherwise the norm is trivial, so `K° = K` and `K°⟨X⟩† = K⟨X⟩†`; invert `1`.
  have hK (x : K) : ‖x‖ ≤ 1 := by
    by_contra! hx
    refine h ⟨x⁻¹, ?_, ?_⟩ <;> rw [norm_inv]
    exacts [inv_pos.mpr (one_pos.trans hx), inv_lt_one_of_one_lt₀ hx]
  refine ⟨1, IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, Subring.mem_unitClosedBall.mpr (hK x)⟩, rfl⟩⟩,
    IsLocalization.away_of_isUnit_of_bijective _ (isUnit_one.map _)
    ⟨toWashnitzerAlgebra_injective, fun f ↦ ⟨⟨f, ?_⟩, toWashnitzerAlgebra_mk _ _⟩⟩⟩
  exact mem_intWashnitzerAlgebra_iff.mpr ⟨f.property, fun _ ↦ hK _⟩

variable (σ K) in
/-- Extending scalars from `K°` to `K` turns integral overconvergent series
into the Monsky–Washnitzer algebra. -/
noncomputable def scalarExtensionEquiv : K ⊗[K°] W° ≃ₐ[K] W :=
  Algebra.IsPushout.equiv K° K W° W

/-- The comparison sends a pure tensor to scalar multiplication of the included series. -/
@[simp]
theorem scalarExtensionEquiv_tmul (c : K) (f : W°) :
    scalarExtensionEquiv σ K (c ⊗ₜ[K°] f) = c • toWashnitzerAlgebra σ K f := by
  simp [scalarExtensionEquiv, Algebra.IsPushout.equiv_tmul, Algebra.smul_def]

/-- The inverse comparison sends an integral series to its scalar-extension class. -/
@[simp]
theorem scalarExtensionEquiv_symm_toWashnitzerAlgebra (f : W°) :
    (scalarExtensionEquiv σ K).symm (toWashnitzerAlgebra σ K f) = 1 ⊗ₜ[K°] f := by
  apply (scalarExtensionEquiv σ K).injective
  simp

end TauCeti.Dagger.intWashnitzerAlgebra
