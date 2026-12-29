/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.Integral
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character.OrbitSpace
public import TauCeti.Topology.VectorBundle.Associated.Circle.OrbitSpace.Rational
import TauCeti.Topology.FiberBundle.Principal.OrbitExtension.Compact

/-!
# Comparison of the first Chern classes of a character on an orbit space

Let `χ : G → U(1)` be a continuous character of a compact group acting continuously on a normal
Hausdorff space `X`. Its first Chern class on the orbit space `X ⧸ G` is constructed twice.

* `TauCeti.OrbitCircle.firstChernClass` and `TauCeti.OrbitCircle.rationalFirstChernClass` are
  defined under conditions on the stabilizers, and the rational class lies in cohomology over `ℚ`.
* `TauCeti.orbitFirstChernClass` and `TauCeti.orbitRationalFirstChernClass` are defined for the
  action of any group, under the condition `TauCeti.HasLocalEquivariantMaps`, and the rational class
  lies in the cohomology of integral chains with values in `ℚ`.

This file shows that the integral classes agree, and that the rational classes have the same values
on `H₂(X ⧸ G; ℤ)`.

## Main results

* `TauCeti.OrbitCircle.firstChernClass_eq_orbitFirstChernClass`: the integral classes agree.
* `TauCeti.OrbitCircle.integralKronecker_rationalFirstChernClass_eq_singularKronecker`: the rational
  classes have the same values on integral homology classes.
-/

public section

open Bundle MulAction MulOpposite

namespace TauCeti.OrbitCircle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type} [TopologicalSpace X] [NormalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {χ : G →ₜ* Circle}

/-- **The two integral first Chern classes agree.** For a character `χ` of a compact group trivial
on the stabilizers of `X`, the classes in `H²(X ⧸ G; ℤ)` of the principal circle bundles
`TauCeti.OrbitCircle X χ` and `TauCeti.OrbitExtension χ X` are equal. -/
theorem firstChernClass_eq_orbitFirstChernClass (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1)
    (h : HasLocalEquivariantMaps X (χ : G →* Circle)) :
    firstChernClass hχ = orbitFirstChernClass h := by
  let _ := OrbitExtension.fiberBundle h
  have := OrbitExtension.principalBundle h
  let ρ : G →* Circle := χ
  have hc : Continuous fun x : X ↦ OrbitExtension.mk ρ x 1 :=
    OrbitExtension.continuous_mk.comp (continuous_id.prodMk continuous_const)
  rw [orbitFirstChernClass_def, PrincipalBundle.characterFirstChernClass_id]
  refine firstChernClass_eq_of_equivariant hχ (OrbitExtension.Fiber ρ X)
    (φ := fun x ↦ (MapFiber.totalSpaceHomeomorph Circle (OrbitExtension.proj ρ X)).symm
      (OrbitExtension.mk ρ x 1)) ((Homeomorph.continuous _).comp hc) (fun x ↦ ?_) fun g x ↦ ?_
  · exact (MapFiber.proj_totalSpaceHomeomorph_symm _).trans (OrbitExtension.proj_mk x 1)
  · refine (MapFiber.totalSpaceHomeomorph Circle (OrbitExtension.proj ρ X)).injective ?_
    rw [Homeomorph.apply_symm_apply, MapFiber.totalSpaceHomeomorph_symm_apply, TotalSpace.smul_mk,
      MapFiber.totalSpaceHomeomorph_apply, MapFiber.coe_smul OrbitExtension.proj_smul,
      OrbitExtension.op_smul_mk, OrbitExtension.mk_smul_left, one_mul, mul_one]
    rfl

/-- **The two rational first Chern classes have the same values.** For a character `χ` of a compact
group which is torsion on the stabilizers of `X`, the rational first Chern classes
`TauCeti.OrbitCircle.rationalFirstChernClass` and `TauCeti.orbitRationalFirstChernClass` take the
same value on every class of `H₂(X ⧸ G; ℤ)`. -/
theorem integralKronecker_rationalFirstChernClass_eq_singularKronecker
    (hχ : IsTorsionOnStabilizers X χ)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (orbitRel.Quotient G X))) :
    (TopCat.of (orbitRel.Quotient G X)).integralKronecker ℚ 2 (rationalFirstChernClass hχ) z =
      ((TopCat.of (orbitRel.Quotient G X)).singularKronecker ℤ 2
        (orbitRationalFirstChernClass X (χ : G →* Circle))).hom z := by
  obtain ⟨n, hn, h⟩ := hχ.exists_pow
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpow : ((χ ^ n : G →ₜ* Circle) : G →* Circle) = (χ : G →* Circle) ^ n :=
    MonoidHom.ext fun _ ↦ by simp
  have h' : HasLocalEquivariantMaps X ((χ ^ n : G →ₜ* Circle) : G →* Circle) :=
    (hasLocalEquivariantMaps_iff_stabilizer_le_ker (map_continuous (χ ^ n))).2 h
  -- Both sides, multiplied by `n`, are the value of the integral class of `χⁿ`.
  refine mul_left_cancel₀ hn' ?_
  have h₁ := congrArg (fun c ↦ (TopCat.of (orbitRel.Quotient G X)).integralKronecker ℚ 2 c z)
    (natCast_smul_rationalFirstChernClass hχ h)
  have h₂ := nsmul_singularKronecker_orbitRationalFirstChernClass (hpow ▸ h') z
  simp only [map_smul, AddMonoidHom.smul_apply, smul_eq_mul,
    TopCat.integralKronecker_singularCohomologyRingCoefficientMap] at h₁
  rw [nsmul_eq_mul] at h₂
  rw [h₁, firstChernClass_eq_orbitFirstChernClass h h', orbitFirstChernClass_congr h' hpow]
  exact h₂.symm

end TauCeti.OrbitCircle
