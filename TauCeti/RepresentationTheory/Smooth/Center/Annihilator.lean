/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Center.Distribution
public import TauCeti.LinearAlgebra.End.Preserving
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Annihilators of test functions in the smooth centre

For a submodule `U` of test functions there are two conditions on a central element.
Its distribution can vanish on `U` (`TauCeti.SmoothCenter.distributionAnnihilator`),
or its convolution can preserve `U` (the subalgebra `(U.endPreserving A).comap convolution`,
acting on `U` by `convolution.restrictEndComap U`). For the common kernel of stable
orbital integrals these are the stable and very stable conditions, respectively.

When inversion preserves `U`, the second subalgebra acts by multiplication on the first
submodule. It lies in that submodule exactly when every test in `U` vanishes at the
identity. This last condition alone suffices for a family of linear forms with common
kernel `U` to detect the smooth centre by precomposition with convolution on a locally
profinite group.

See D. Hansen, *Excursion operators and the stable Bernstein center*, Forum of Mathematics,
Pi 14 (2026), e10, §1.1 and Lemma 2.3, for the stable centre and the detection argument.
-/

public section

noncomputable section

open LocallyConstant

universe u v

namespace TauCeti.SmoothCenter

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

section Pairing

variable [IsTopologicalGroup G] (U : Submodule A (compactlySupported A G A))

/-- The submodule of the smooth centre whose distributions vanish on `U`. -/
def distributionAnnihilator : Submodule A (SmoothCenter.{max u v} A G) :=
  U.dualAnnihilator.comap
    ((LocallyConstantDistribution.equivLinearMap A G A).toLinearMap.comp toDistribution)

variable {U} {y z : SmoothCenter.{max u v} A G}

@[simp]
theorem mem_distributionAnnihilator :
    z ∈ distributionAnnihilator U ↔ ∀ f ∈ U, toDistribution z f = 0 := by
  simp [distributionAnnihilator, Submodule.mem_dualAnnihilator]

/-- The convolution unit annihilates `U` precisely when all its tests vanish at the identity. -/
@[simp↓]
theorem one_mem_distributionAnnihilator_iff :
    1 ∈ distributionAnnihilator U ↔ ∀ f ∈ U, (f : LocallyConstant G A) 1 = 0 := by
  rw [mem_distributionAnnihilator, toDistribution_one]
  simp only [LocallyConstantDistribution.dirac_apply]

/-- Multiplication by a central element preserving `U` preserves its distribution annihilator
when `U` is closed under inversion of test functions. -/
theorem mul_mem_distributionAnnihilator
    (hinv : ∀ f ∈ U, compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f ∈ U)
    (hz : convolution z ∈ U.endPreserving A) (hy : y ∈ distributionAnnihilator U) :
    z * y ∈ distributionAnnihilator U := by
  refine mem_distributionAnnihilator.mpr fun f hf ↦ ?_
  rw [mul_comm, toDistribution_mul]
  have hpres := (Submodule.mem_endPreserving A).mp hz
  exact mem_distributionAnnihilator.mp hy _ (hinv _ (hpres _ (hinv f hf)))

/-- For an inversion-invariant submodule, the convolution stabilizer is contained in the
distribution annihilator exactly when evaluation at the identity vanishes on the submodule. -/
theorem comap_convolution_le_distributionAnnihilator_iff
    (hinv : ∀ f ∈ U, compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f ∈ U) :
    ((U.endPreserving A).comap convolution).toSubmodule ≤ distributionAnnihilator U ↔
      ∀ f ∈ U, (f : LocallyConstant G A) 1 = 0 := by
  rw [← one_mem_distributionAnnihilator_iff]
  refine ⟨fun h ↦ h (Subalgebra.one_mem _), fun h z hz ↦ ?_⟩
  simpa only [mul_one] using mul_mem_distributionAnnihilator hinv
    (z := z) ((Subalgebra.mem_comap _ _ _).mp hz) h

/-- The convolution stabilizer acts on the distribution annihilator by multiplication.
This action requires no condition on evaluation at the identity. -/
def distributionAnnihilatorAction
    (hinv : ∀ f ∈ U, compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f ∈ U) :
    (U.endPreserving A).comap convolution →ₐ[A] Module.End A (distributionAnnihilator U) :=
  ((Algebra.lmul A (SmoothCenter.{max u v} A G)).comp
    ((U.endPreserving A).comap convolution).val).restrictEnd _ <| by
      intro z y hy
      simp only [AlgHom.comp_apply, Subalgebra.val_apply, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply']
      exact mul_mem_distributionAnnihilator hinv ((Subalgebra.mem_comap _ _ _).mp z.prop) hy

@[simp]
theorem coe_distributionAnnihilatorAction_apply
    (hinv : ∀ f ∈ U, compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f ∈ U)
    (z : (U.endPreserving A).comap convolution) (y : distributionAnnihilator U) :
    (distributionAnnihilatorAction hinv z y : SmoothCenter.{max u v} A G) = z.val * y.val := by
  simp only [distributionAnnihilatorAction, AlgHom.coe_restrictEnd_apply, AlgHom.comp_apply,
    Subalgebra.val_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']

end Pairing

section Detection

variable {y z : SmoothCenter.{max u v} A G}

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- A central element whose entire convolution image vanishes at the identity is zero. -/
theorem eq_zero_of_convolution_apply_one_eq_zero
    (h : ∀ f, (convolution z f : LocallyConstant G A) 1 = 0) : z = 0 := by
  apply toDistribution_injective
  rw [map_zero]
  exact LocallyConstantDistribution.ext fun f ↦ by
    rw [toDistribution_apply, LocallyConstantDistribution.zero_apply, h]

/-- A submodule of linear forms detects central elements by their dual actions if every
test killed by all the forms vanishes at the identity. The forms need not themselves
be invariant under the dual action. -/
theorem eq_of_dualMap_convolution_eq
    {D : Submodule A (Module.Dual A (compactlySupported A G A))}
    (hD : ∀ f ∈ D.dualCoannihilator, (f : LocallyConstant G A) 1 = 0)
    (h : ∀ χ ∈ D, (convolution y).dualMap χ = (convolution z).dualMap χ) : y = z := by
  apply sub_eq_zero.mp
  apply eq_zero_of_convolution_apply_one_eq_zero
  intro f
  apply hD
  refine (Submodule.mem_dualCoannihilator _).mpr fun χ hχ ↦ ?_
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero]
  simpa only [LinearMap.dualMap_apply] using LinearMap.congr_fun (h χ hχ) f

end Detection

end TauCeti.SmoothCenter
