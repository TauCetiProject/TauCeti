/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CompletedGroupAlgebraModule

/-!
# Equivariant maps of completed group algebra modules

Continuous coefficient-linear maps that intertwine the group elements intertwine the full
completed actions. This also applies when the two groups differ, using the homomorphism of
completed group algebras induced by a continuous group homomorphism. For abelian pro-p groups
the necessary coefficient linearity follows from preservation of p-adic powers.
-/

public section

namespace TauCeti.completedGroupAlgebra

variable {R Γ Δ M N : Type*} [CommRing R] [TopologicalSpace R] [ContinuousAdd R]
  [Group Γ] [TopologicalSpace Γ] [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)]
  [Group Δ] [TopologicalSpace Δ]
  [AddCommMonoid M] [Module R M] [Module (completedGroupAlgebra R Γ) M]
  [IsScalarTower R (completedGroupAlgebra R Γ) M] [TopologicalSpace M]
  [ContinuousSMul (completedGroupAlgebra R Γ) M]
  [AddCommMonoid N] [Module R N] [Module (completedGroupAlgebra R Δ) N]
  [IsScalarTower R (completedGroupAlgebra R Δ) N] [TopologicalSpace N] [T2Space N]
  [ContinuousSMul (completedGroupAlgebra R Δ) N]

/-- A continuous coefficient-linear map intertwining the group elements is semilinear for
the induced homomorphism of completed group algebras. -/
theorem map_smul_of_forall_of_smul (φ : Γ →* Δ) (hφ : Continuous φ)
    (f : M →L[R] N) (hf : ∀ γ m, f (of R Γ γ • m) = of R Δ (φ γ) • f m)
    (a : completedGroupAlgebra R Γ) (m : M) :
    f (a • m) = map R φ hφ a • f m := by
  let l : completedGroupAlgebra R Γ →ₗ[R] N :=
    f.toLinearMap.comp ((LinearMap.id (R := R)).smulRight m)
  let r : completedGroupAlgebra R Γ →ₗ[R] N :=
    ((LinearMap.id (R := R)).smulRight (f m)).comp (map R φ hφ).toLinearMap
  have hl : Continuous l := f.continuous.comp (continuous_id.smul continuous_const)
  have hr : Continuous r := (continuous_map R φ hφ).smul continuous_const
  have h := linearMap_ext_of_continuous hl hr fun γ ↦ by
    simpa only [l, r, LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, map_of, ContinuousLinearMap.coe_coe] using hf γ m
  exact LinearMap.congr_fun h a

end TauCeti.completedGroupAlgebra

namespace TauCeti.IsProP

variable {p : ℕ} [Fact p.Prime] {X Y : Type*} [CommGroup X] [CommGroup Y]
  [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [TotallyDisconnectedSpace X]
  [TopologicalSpace Y] [IsTopologicalGroup Y] [CompactSpace Y] [TotallyDisconnectedSpace Y]
  (hX : IsProP p X) (hY : IsProP p Y)

/-- A continuous homomorphism of abelian pro-p groups, regarded as a p-adic linear map. -/
noncomputable def toContinuousLinearMap (f : X →* Y) (hf : Continuous f) :
    letI := hX.module
    letI := hY.module
    Additive X →L[ℤ_[p]] Additive Y :=
  letI := hX.module
  letI := hY.module
  { toFun x := Additive.ofMul (f x.toMul)
    map_add' x y := map_mul f x.toMul y.toMul
    map_smul' r x := by
      simp only [RingHom.id_apply, module_smul]
      exact congrArg Additive.ofMul (hX.map_padicPow hY f hf x.toMul r)
    cont := hf }

@[simp]
theorem toContinuousLinearMap_apply (f : X →* Y) (hf : Continuous f) (x : Additive X) :
    hX.toContinuousLinearMap hY f hf x = Additive.ofMul (f x.toMul) := (rfl)

variable {Γ Δ : Type*} [Group Γ] [Group Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]
  [CompactSpace Γ] [CompactSpace Δ] [SeparatelyContinuousMul Γ] [SeparatelyContinuousMul Δ]
  [MulDistribMulAction Γ X] [MulDistribMulAction Δ Y]
  [ContinuousSMul Γ X] [ContinuousSMul Δ Y]

/-- A continuous equivariant homomorphism of abelian pro-p groups intertwines completed
scalars, including when the acting groups change along a continuous homomorphism. -/
theorem map_completedGroupAlgebraModule_smul (φ : Γ →* Δ) (hφ : Continuous φ)
    (f : X →* Y) (hf : Continuous f) (he : ∀ γ x, f (γ • x) = φ γ • f x)
    (a : completedGroupAlgebra ℤ_[p] Γ) (x : Additive X) :
    letI := hX.completedGroupAlgebraModule Γ
    letI := hY.completedGroupAlgebraModule Δ
    Additive.ofMul (f (a • x).toMul) =
      completedGroupAlgebra.map ℤ_[p] φ hφ a • Additive.ofMul (f x.toMul) := by
  let := hX.module
  let := hY.module
  let := hX.completedGroupAlgebraModule Γ
  let := hY.completedGroupAlgebraModule Δ
  have := hX.isScalarTower_completedGroupAlgebraModule Γ
  have := hY.isScalarTower_completedGroupAlgebraModule Δ
  have := hX.continuousSMul_completedGroupAlgebraModule Γ
  have := hY.continuousSMul_completedGroupAlgebraModule Δ
  have := hY.isCompactModule.t2Space
  exact completedGroupAlgebra.map_smul_of_forall_of_smul φ hφ (hX.toContinuousLinearMap hY f hf)
    (fun γ m ↦ by simp only [hX.completedGroupAlgebraModule_of_smul,
      hY.completedGroupAlgebraModule_of_smul, toContinuousLinearMap_apply,
      Additive.toMul_smul, he, Additive.ofMul_smul]) a x

/-- For a fixed acting group, a continuous equivariant homomorphism of abelian pro-p groups
is a continuous linear map over the completed group algebra. -/
noncomputable def toCompletedContinuousLinearMap [MulDistribMulAction Γ Y] [ContinuousSMul Γ Y]
    (f : X →* Y) (hf : Continuous f) (he : ∀ (γ : Γ) x, f (γ • x) = γ • f x) :
    letI := hX.completedGroupAlgebraModule Γ
    letI := hY.completedGroupAlgebraModule Γ
    Additive X →L[completedGroupAlgebra ℤ_[p] Γ] Additive Y :=
  letI := hX.completedGroupAlgebraModule Γ
  letI := hY.completedGroupAlgebraModule Γ
  { toFun x := Additive.ofMul (f x.toMul)
    map_add' x y := map_mul f x.toMul y.toMul
    map_smul' a x := by
      have h := hX.map_completedGroupAlgebraModule_smul hY (MonoidHom.id Γ)
        continuous_id f hf he a x
      simpa only [completedGroupAlgebra.map_id, AlgHom.id_apply, RingHom.id_apply] using h
    cont := hf }

@[simp]
theorem toCompletedContinuousLinearMap_apply [MulDistribMulAction Γ Y] [ContinuousSMul Γ Y]
    (f : X →* Y) (hf : Continuous f) (he : ∀ (γ : Γ) x, f (γ • x) = γ • f x)
    (x : Additive X) :
    hX.toCompletedContinuousLinearMap hY f hf he x = Additive.ofMul (f x.toMul) := (rfl)

end TauCeti.IsProP
